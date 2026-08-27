From coqutil Require Import Z.bitblast.
Require Export New.generatedproof.go_etcd_io.etcd.pkg.v3.idutil.
Require Export New.proof.proof_prelude.
From New.proof Require Import time math sync.atomic.

Section wps.
Context `{hG: heapGS Σ, !ffi_semantics _ _}.
Context {sem : go.Semantics} {package_sem : idutil.Assumptions}.
Collection W := sem + package_sem.
Set Default Proof Using "W".

#[global] Instance : IsPkgInit (iProp Σ) idutil := define_is_pkg_init True%I.
#[global] Instance : GetIsPkgInitWf (iProp Σ) idutil := build_get_is_pkg_init_wf.

(* FIXME: id.go says that the overflowing of cnt into timestamp is intentional
   "to extend the event window to 2^56". However, there are only 48 bits in the
   suffix, and the documentation is a typo from an older version of the code. *)
Definition is_Generator (g : loc) (R : w64 → iProp Σ) : iProp Σ :=
  ∃ (prefix : Z),
    "#prefix" ∷ g.[idutil.Generator.t, "prefix"] ↦□ (W64 (prefix * 2^48)) ∗
    "#Hinv" ∷
      inv nroot (∃ (init num_used : Z),
          "suffix" ∷ g.[idutil.Generator.t, "suffix"] ↦ W64 (init + num_used) ∗
          "HR" ∷ ([∗ list] i ∈ seqZ (init + num_used + 1) (2^48 - num_used),
                    R (W64 (prefix * 2^48 + i `mod` 2^48)))
      ) ∗
    "_" ∷ True.
#[global] Opaque is_Generator.
#[local] Transparent is_Generator.
#[global] Instance : ∀ s R, Persistent (is_Generator s R).
Proof. apply _. Qed.

(* Specialized to 48 low bits. *)
#[local]
Lemma wp_lowbit (x n : w64) :
  (* NOTE: need `0 < uint.Z n` because there's no guarantees about [word.sru]
     when the shift amount is the width. *)
  {{{ is_pkg_init idutil ∗ ⌜ 0 < uint.Z n < 64 ⌝ }}}
    @! idutil.lowbit #x #n
  {{{ RET #(W64 ((uint.Z x) `mod` 2^(uint.Z n))); True }}}.
Proof.
  wp_start as "%H". wp_auto.
  iSpecialize ("HΦ" with "[//]").
  iExactEq "HΦ". f_equal. f_equal.
  rewrite Automation.word.word_eq_iff_Z_eq.
  rewrite word.unsigned_and Automation.word.unsigned_sru'. 2:{ word. }
  repeat ereplace (uint.Z (W64 ?[a])) with (?a) by word.
  replace (uint.Z (word.sub (W64 _) _)) with (64 - uint.Z n)%Z by word.
  replace (_ `div` _) with (Z.ones (uint.Z n)).
  2:{
    change (uint.Z (W64 18446744073709551615)) with (Z.ones 64).
    Z.bitblast.
  }
  rewrite Z.land_ones //. word.
Qed.

Lemma wp_Generator__Next g R :
  {{{ is_pkg_init idutil ∗ is_Generator g R }}}
    g @! (go.PointerType idutil.Generator) @! "Next" #()
  {{{ (i : w64), RET #i; R i }}}.
Proof.
  wp_start as "H". iNamed "H". wp_auto_lc 1. wp_bind.
  wp_apply wp_AddUint64.
  iInv "Hinv" as "Hi" "Hclose".
  iMod (lc_fupd_elim_later with "[$] Hi") as "Hi". iNamedSuffix "Hi" "_inv".
  iApply fupd_mask_intro. { solve_ndisj. } iIntros "Hmask".
  iFrame. iIntros "!> suffix_inv".
  ereplace (word.add ?[a] ?[b]) with (W64 (init + (num_used + 1))) by word.
  rewrite seqZ_cons.
  2:{ admit. } (* TODO: requires knowing that there are fewer than 2^56 calls to [Next]. *)
  iDestruct "HR_inv" as "[HR HR_inv]".
  iMod "Hmask". iMod ("Hclose" with "[suffix_inv HR_inv]") as "_".
  {
    ereplace (Z.succ (?[a] + ?[b] + 1)) with (?a + (?b + 1) + 1) by word.
    ereplace (Z.pred (?[a] - ?[b])) with (?a - (?b + 1)) by word.
    iFrame.
  }
  iModIntro.
  wp_auto.
  unfold idutil.suffixLen.
  wp_apply wp_lowbit; first word.
  iApply "HΦ".
  iExactEq "HR". f_equal.
  rewrite Automation.word.word_eq_iff_Z_eq.
  rewrite word.unsigned_or.
  rewrite -Z.add_nocarry_lor.
  2:{
    Z.bitblast.
    destruct (decide (i < 48)).
    - apply andb_false_intro1.
      rewrite Z.testbit_mod_pow2 // Z.mul_pow2_bits_low //. lia.
    - apply andb_false_intro2.
      unfold idutil.suffixLen.
      ereplace (uint.Z (W64 ?[a])) with ?a by word.
      rewrite Z.testbit_mod_pow2 //.
      apply andb_false_intro1. word.
  }
  word.
Admitted. (* overflow *)

(* Carving out an arbitrary window of [2^48] consecutive ids (taken modulo
   [2^48] and placed under an arbitrary prefix) from the [R]s for all of
   [w64]. The map [i ↦ W64 (p * 2^48 + i `mod` 2^48)] is injective on any run
   of at most [2^48] consecutive integers, so the resulting list is duplicate
   free and hence a sub-multiset of the (duplicate free) list of all [w64]s. *)
#[local]
Lemma big_sepL_seqZ_carve (R : w64 → iProp Σ) (p a n : Z) :
  0 ≤ n ≤ 2^48 →
  ([∗ list] i ∈ seqZ 0 (2^64), R (W64 i)) -∗
  ([∗ list] i ∈ seqZ a n, R (W64 (p * 2^48 + i `mod` 2^48))).
Proof.
  intros Hn.
  rewrite -(big_sepL_fmap (λ i : Z, W64 i) (λ _ y, R y)).
  rewrite -(big_sepL_fmap (λ i : Z, W64 (p * 2^48 + i `mod` 2^48)) (λ _ y, R y)).
  iApply big_sepL_submseteq.
  apply NoDup_submseteq.
  - apply NoDup_fmap_2_strong; last apply NoDup_seqZ.
    intros x y Hx Hy Heq.
    apply elem_of_seqZ in Hx, Hy.
    assert (uint.Z (W64 (p * 2^48 + x `mod` 2^48)) =
            uint.Z (W64 (p * 2^48 + y `mod` 2^48))) as Heq'.
    { by rewrite Heq. }
    rewrite !word.unsigned_of_Z /word.wrap in Heq'.
    assert ((x `mod` 2^48 - y `mod` 2^48) `mod` 2^64 = 0) as Hd.
    { replace (x `mod` 2^48 - y `mod` 2^48)
        with ((p * 2^48 + x `mod` 2^48) - (p * 2^48 + y `mod` 2^48)) by lia.
      rewrite Zminus_mod Heq' Z.sub_diag //. }
    apply Z.mod_divide in Hd; last lia.
    destruct Hd as [k Hk].
    pose proof (Z.mod_pos_bound x (2^48) ltac:(lia)).
    pose proof (Z.mod_pos_bound y (2^48) ltac:(lia)).
    assert (x `mod` 2^48 = y `mod` 2^48) as Hxy by lia.
    assert ((x - y) `mod` 2^48 = 0) as Hd2.
    { rewrite Zminus_mod Hxy Z.sub_diag //. }
    apply Z.mod_divide in Hd2; last lia.
    destruct Hd2 as [k2 Hk2]. lia.
  - intros z Hz.
    apply list_elem_of_fmap in Hz as [i [-> Hi]].
    apply list_elem_of_fmap.
    exists ((p * 2^48 + i `mod` 2^48) `mod` 2^64).
    split.
    + word.
    + apply elem_of_seqZ.
      pose proof (Z.mod_pos_bound (p * 2^48 + i `mod` 2^48) (2^64) ltac:(lia)).
      lia.
Qed.

(* TODO: this is overly conservative. Really should only demand [R] for the
   range of IDs with future timestamps, since the old ones might've been used
   before a crash+restart. *)
Lemma wp_NewGenerator R (memberID : w16) (now : time.Time.t) :
  {{{
      is_pkg_init idutil ∗
      ([∗ list] i ∈ seqZ 0 (2^64), R (W64 i))
  }}}
    @! idutil.NewGenerator #memberID #now
  {{{ g, RET #g; is_Generator g R }}}.
Proof.
  wp_start as "HR". wp_auto.
  wp_apply (wp_Time__UnixNano with "[$now]") as "%nowNano _".
  rewrite /idutil.tsLen /idutil.cntLen /idutil.suffixLen.
  wp_apply wp_lowbit; first word. wp_alloc g as "Hg".
  iApply wp_fupd. wp_auto. iApply "HΦ". iFrame "∗#".
  iStructNamedPrefix "Hg" "H". iPersist "Hprefix".
  iMod (inv_alloc with "[Hsuffix HR]") as "$".
  { iEval (simpl) in "Hsuffix". iExists _, 0. iNext.
    iSplitL "Hsuffix".
    { iApply to_named. iExactEq "Hsuffix". ereplace (?[a] + 0) with ?a by word.
      f_equal.
      instantiate (1:=(uint.Z ?[x])).
      setoid_rewrite (word.of_Z_unsigned ?x).
      done.
    }
    iApply (big_sepL_seqZ_carve with "HR"). lia.
  }
  iModIntro. iApply to_named.
  iExactEq "Hprefix".
  f_equal. simpl. instantiate (1:=uint.Z memberID).
  word.
Qed.

End wps.
