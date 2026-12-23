import Canon.FoamCategories.Webster.Proofs.CupFirst.RedDots
import Canon.FoamCategories.Webster.Proofs.CupSlide.BlockValues
import Canon.FoamCategories.Webster.Proofs.RedKLR.EdgeMiddle
import Canon.FoamCategories.Webster.Proofs.RedKLR.MiddleSpans
import Canon.FoamCategories.Webster.Proofs.RedKLR.OrderedColours

/-!
# A red strand slides past a part, in the block

In the colours of the block take a part and, next to it, a red strand that precedes the red
strands of the part in the order of the bottom. Modulo what is killed in the part, putting the
word of the strand over the diagrams to that order is bijective from those with the strand on the
left of the part onto those with it on the right, if the diagrams of the part from sequences that
begin with a black strand are killed.

## Main definitions

* `FloerLinks.Webster.RedStrip.slideTop`, `FloerLinks.Webster.RedStrip.slideBottom`: the
  diagrams of the part with the strand on either side.
* `FloerLinks.Webster.RedStrip.slideWord`: the word of the strand.

## Main statements

* `FloerLinks.Webster.RedStrip.exists_slideWord_mul`: the slide is onto.
* `FloerLinks.Webster.RedStrip.slideBottom_mul_mem`: only what is killed goes to what is killed.
* `FloerLinks.Webster.RedStrip.slideWord_mul_mem`: what is killed goes to what is killed.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedStrip

universe u v

open Canon.Stendhal (Triple RedAlgebra redIdeal redQuotientMap redDot extParams redContent
  blackFirst)
open Canon.KLR (weightCast juxtapose crossingWord passLetters)
open RedKLR
open scoped Classical TensorProduct

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  (P : Canon.KLRParameters D k) {L : ℕ} (lam : Fin L → I → ℕ) {μ : I →₀ ℕ}
  {ν₁ β ν₃ : I ⊕ ℕ →₀ ℕ} (rc : Fin L)
  (hN : ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃) = redContent μ L)

/-- The map of a part and the strand, with other strands on both sides, to the block. -/
def slideMap :
    Canon.KLR.KLRAlgebra (extParams P lam)
        (ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃)) →ₐ[k] CutBlock P lam μ :=
  (colourValue P lam μ).comp (weightCast (extParams P lam) hN).toAlgHom

/-- A diagram of the part with the strand on its right. -/
def slideTop (u : Canon.KLR.KLRAlgebra (extParams P lam) β) : CutBlock P lam μ :=
  slideMap P lam rc hN (inMiddle ν₁ ν₃ (juxtapose _ β _ (u ⊗ₜ 1)))

/-- A diagram of the part with the strand on its left. -/
def slideBottom (u : Canon.KLR.KLRAlgebra (extParams P lam) β) : CutBlock P lam μ :=
  slideMap P lam rc hN (inMiddle ν₁ ν₃ (besideStrand _ u))

/-- The word that brings the strand past the part. -/
def slideWord : CutBlock P lam μ :=
  slideMap P lam rc hN (inMiddle ν₁ ν₃ (passWord (extParams P lam) β _))

variable {P lam}

/-- The map to the block is onto. -/
theorem slideMap_surjective : Function.Surjective (slideMap P lam rc hN) := fun q => by
  obtain ⟨y, rfl⟩ := blockMap_surjective q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal P lam μ) y
  exact ⟨(weightCast _ hN).symm r, congrArg (colourValue P lam μ)
    (AlgEquiv.apply_symm_apply _ r)⟩

variable (P lam μ) in
/-- The ideal of the dots on a strand of a colour of its own. -/
def strandDots (c : I ⊕ ℕ) :
    Submodule k (Canon.KLR.KLRAlgebra (extParams P lam) (Finsupp.single c 1)) :=
  Submodule.span k {y | ∃ r r', y = r * Canon.KLR.x _ _ 0 * r'}

/-- It is stable on the right. -/
theorem mul_mem_strandDots {c : I ⊕ ℕ} {y : Canon.KLR.KLRAlgebra (extParams P lam) _}
    (hy : y ∈ strandDots P lam c) (r) : y * r ∈ strandDots P lam c := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, b, rfl⟩ := hy
    exact Submodule.subset_span ⟨a, b * r, mul_assoc _ _ _⟩
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul a y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hy

/-- Modulo the dots the diagrams of one strand are scalars. -/
theorem exists_sub_mem_strandDots (c : I ⊕ ℕ)
    (d : Canon.KLR.KLRAlgebra (extParams P lam) (Finsupp.single c 1)) :
    ∃ a : k, d - a • 1 ∈ strandDots P lam c := by
  have hsize : Canon.KLR.size (Finsupp.single c 1) = 1 := by simp [Canon.KLR.size]
  induction d using Canon.KLR.induction with
  | algebraMap r => exact ⟨r, by rw [Algebra.algebraMap_eq_smul_one, sub_self]; exact zero_mem _⟩
  | e s =>
    refine ⟨1, ?_⟩
    rw [one_smul, ← Canon.KLR.sum_e (extParams P lam),
      Finset.sum_eq_single s (fun t _ ht => absurd ((Canon.KLR.Seq.eq_const t).trans
        (Canon.KLR.Seq.eq_const s).symm) ht) (by simp), sub_self]
    exact zero_mem _
  | x a =>
    refine ⟨0, ?_⟩
    rw [zero_smul, sub_zero]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact Submodule.subset_span ⟨1, 1, by simp⟩
    · rw [Canon.KLR.x_out (P := extParams P lam) (by omega)]
      exact zero_mem _
  | tau a =>
    refine ⟨0, ?_⟩
    rw [Canon.KLR.tau_out (P := extParams P lam) (by omega), zero_smul, sub_zero]
    exact zero_mem _
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [add_smul, add_sub_add_comm]; exact add_mem ha hb⟩
  | mul p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a * b, ?_⟩
    rw [show p * q - (a * b) • 1 = (p - a • 1) * q + a • (q - b • 1) by
      rw [sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul]; abel]
    exact add_mem (mul_mem_strandDots ha q) (Submodule.smul_mem _ a hb)

variable (X : Submodule k (Canon.KLR.KLRAlgebra (extParams P lam) β))

/-- What is killed in the part, with the strand on its right. -/
def topKilled : Submodule k (CutBlock P lam μ) :=
  Submodule.span k {y | ∃ x ∈ X, ∃ q, y = slideTop P lam rc hN x * q}

/-- What is killed in the part, with the strand on its left. -/
def bottomKilled : Submodule k (CutBlock P lam μ) :=
  Submodule.span k {y | ∃ x ∈ X, ∃ q, y = slideBottom P lam rc hN x * q}

/-- What is killed is stable on the right. -/
theorem mul_mem_topKilled {y : CutBlock P lam μ} (hy : y ∈ topKilled rc hN X)
    (q : CutBlock P lam μ) :
    y * q ∈ topKilled rc hN X := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, p, rfl⟩ := hy
    exact Submodule.subset_span ⟨x, hx, p * q, mul_assoc _ _ _⟩
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul a y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hy

/-- What is killed is stable on the right. -/
theorem mul_mem_bottomKilled {y : CutBlock P lam μ} (hy : y ∈ bottomKilled rc hN X)
    (q : CutBlock P lam μ) : y * q ∈ bottomKilled rc hN X := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, p, rfl⟩ := hy
    exact Submodule.subset_span ⟨x, hx, p * q, mul_assoc _ _ _⟩
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul a y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hy

variable {X}

/-- The colour of the strand is none of the part. -/
theorem apply_eq_zero_of_content (hN : ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃) =
    redContent μ L) : β (Sum.inr (rc : ℕ)) = 0 := by
  have h := congrArg (fun f => f (Sum.inr (rc : ℕ))) hN
  have : redContent μ L (Sum.inr (rc : ℕ)) ≤ 1 := by
    rw [← Finsupp.count_toMultiset, Canon.Stendhal.toMultiset_redContent, Multiset.count_add,
      Multiset.count_eq_zero.2 (by simp), zero_add]
    exact Multiset.nodup_iff_count_le_one.1 ((Multiset.nodup_range L).map Sum.inr_injective) _
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h
  omega

/-- A red dot has the value zero. -/
theorem colourValue_eq_zero_of_mem_redIdeal {r : RedAlgebra P lam μ} (h : r ∈ redIdeal P lam μ) :
    colourValue P lam μ r = 0 := by
  rw [colourValue, AlgHom.comp_apply, show redQuotientMap P lam μ r = 0 from
    Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]


/-- The dot of a red strand at a sequence is a red dot. -/
theorem x_mul_e_mem_redIdeal {S : Canon.KLR.Seq (redContent μ L)} {p : ℕ}
    (hS : S.1[p]? = some (Sum.inr (rc : ℕ))) :
    Canon.KLR.x (extParams P lam) _ p * Canon.KLR.e (extParams P lam) S ∈ redIdeal P lam μ := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hS
  have hidx : S.1.idxOf (Sum.inr (rc : ℕ)) = p := by
    have hi := List.idxOf_lt_length_iff.2 (hget ▸ List.getElem_mem hlt)
    by_contra hne
    have h2 : 2 ≤ S.1.count (Sum.inr (rc : ℕ) : I ⊕ ℕ) := by
      refine List.duplicate_iff_two_le_count.1 (List.duplicate_iff_exists_distinct_get.2 ?_)
      rcases Nat.lt_or_gt_of_ne hne with hcon | hcon
      · exact ⟨⟨_, hi⟩, ⟨_, hlt⟩, hcon, (List.getElem_idxOf _).symm, hget.symm⟩
      · exact ⟨⟨_, hlt⟩, ⟨_, hi⟩, hcon, hget.symm, (List.getElem_idxOf _).symm⟩
    have := Canon.Stendhal.count_inr_redContent S (rc : ℕ)
    omega
  rw [← hidx, ← CupFirst.redDot_mul_e]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨rc, rfl⟩)

/-- The idempotent of an order absorbs those of its sequences on the right. -/
theorem colourValue_e_mul_blockUnit (π : Equiv.Perm (Fin L)) (z : Triple μ L) :
    colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π z)) * blockUnit P lam μ π =
      colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π z)) := by
  rw [blockUnit_eq_sum, Finset.mul_sum, Finset.sum_eq_single z, ← map_mul, Canon.KLR.e_mul_self]
  · exact fun z' _ h => by
      rw [← map_mul, Canon.KLR.e_mul_of_ne _ fun e => h (orderSeq_injective μ π e).symm, map_zero]
  · simp

variable {π' : Equiv.Perm (Fin L)}
  (hord : ∀ m : Fin L, β (Sum.inr (m : ℕ)) ≠ 0 → π' rc < π' m)

/-- The strand comes before the reds of the part in the sequences of the order. -/
theorem not_sublist_orderSeq {m : Fin L} (hlt : π' rc < π' m) (z : Triple μ L) :
    ¬ [Sum.inr (m : ℕ), Sum.inr (rc : ℕ)].Sublist (orderSeq μ π' z).1 := fun h => by
  have hcol : ∀ a : Fin L,
      orderColour I π' (Sum.inr ((π' a : Fin L) : ℕ)) = Sum.inr (a : ℕ) := fun a => by
    show Sum.inr (labelPerm π' _) = _
    simp [labelPerm_val]
  obtain ⟨L', hL', he⟩ := List.sublist_map_iff.1 h
  rw [← hcol m, ← hcol rc, show [orderColour I π' (Sum.inr ((π' m : Fin L) : ℕ)),
      orderColour I π' (Sum.inr ((π' rc : Fin L) : ℕ))] =
    [Sum.inr ((π' m : Fin L) : ℕ), Sum.inr ((π' rc : Fin L) : ℕ)].map (orderColour I π') from rfl]
    at he
  have hp := pairwise_getRight_of_sublist z
    (List.map_injective_iff.2 (orderColour I π').injective he ▸ hL')
  simp at hp
  exact absurd (Fin.lt_def.2 hp) (not_lt.2 hlt.le)

/-- The sequences that have the strand before the reds of the part. -/
def IsOrdered (β : I ⊕ ℕ →₀ ℕ) (rc : Fin L) (s : List (I ⊕ ℕ)) : Prop :=
  ∀ r ∈ Set.range (Sum.inr : ℕ → I ⊕ ℕ), β r ≠ 0 → ¬ [r, Sum.inr (rc : ℕ)].Sublist s

include hN hord in
/-- Sequences of the order have the strand first. -/
theorem isOrdered_orderSeq (z : Triple μ L) : IsOrdered β rc (orderSeq μ π' z).1 := by
  rintro _ ⟨m, rfl⟩ hβ
  have hm : m < L := by
    by_contra hm
    have h := congrArg (fun f => f (Sum.inr m : I ⊕ ℕ)) hN
    have h0 : redContent μ L (Sum.inr m : I ⊕ ℕ) = 0 := by
      rw [← Finsupp.count_toMultiset, Canon.Stendhal.toMultiset_redContent]
      exact Multiset.count_eq_zero.2 (by simp [hm])
    simp only [Finsupp.add_apply, h0] at h
    omega
  exact not_sublist_orderSeq rc (hord ⟨m, hm⟩ hβ) z

/-- A red dot of the strand has the value zero beside the part. -/
theorem slideMap_inMiddle_strandDots {y : Canon.KLR.KLRAlgebra (extParams P lam) _}
    (hy : y ∈ strandDots P lam (Sum.inr (rc : ℕ))) :
    slideMap P lam rc hN (inMiddle ν₁ ν₃ (juxtapose _ β _ (1 ⊗ₜ y))) = 0 := by
  induction hy using Submodule.span_induction with
  | zero => simp [← inMiddleMap_apply]
  | add a b _ _ ha hb =>
    rw [TensorProduct.tmul_add, map_add, ← inMiddleMap_apply, map_add, map_add,
      inMiddleMap_apply, inMiddleMap_apply, ha, hb, add_zero]
  | smul a y _ hy =>
    rw [TensorProduct.tmul_smul, map_smul, ← inMiddleMap_apply, map_smul, map_smul,
      inMiddleMap_apply, hy, smul_zero]
  | mem y hy =>
    obtain ⟨r, r', rfl⟩ := hy
    rw [← one_mul (1 : Canon.KLR.KLRAlgebra (extParams P lam) β), Canon.KLR.juxtapose_mul_mul,
      ← one_mul (1 : Canon.KLR.KLRAlgebra (extParams P lam) β), Canon.KLR.juxtapose_mul_mul,
      inMiddle_mul, inMiddle_mul, map_mul, map_mul]
    refine mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
    set p := Canon.KLR.size ν₁ + Canon.KLR.size β with hp
    set c : I ⊕ ℕ := Sum.inr (rc : ℕ)
    have hsz : Canon.KLR.size β < Canon.KLR.size (β + Finsupp.single c 1) := by
      simp [Canon.KLR.size]
    rw [← mul_one (Canon.KLR.x (extParams P lam) _ 0), Canon.KLR.juxtapose_mul_x,
      Canon.KLR.juxtapose_one, add_zero, Canon.KLR.concatUnit, Finset.mul_sum, ← inMiddleMap_apply,
      map_sum, map_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [inMiddleMap_apply, inMiddle, Canon.KLR.juxtapose_x_mul _ hsz, Canon.KLR.juxtapose_mul_x,
      ← hp, ← inMiddle, inMiddle_e, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [slideMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul, Canon.KLR.weightCast_x,
      Canon.KLR.weightCast_e]
    refine colourValue_eq_zero_of_mem_redIdeal (x_mul_e_mem_redIdeal rc ?_)
    simp only [Canon.KLR.Seq.append_val]
    rw [hp, ← s.length_eq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.append_assoc, ← t.length_eq, List.getElem?_append_right le_rfl, Nat.sub_self,
      Canon.KLR.Seq.eq_const u, Canon.KLR.Seq.const_val]
    rfl

/-- A red dot of the strand has the value zero on the left of the part, too. -/
theorem slideMap_inMiddle_strandDots_left {y : Canon.KLR.KLRAlgebra (extParams P lam) _}
    (hy : y ∈ strandDots P lam (Sum.inr (rc : ℕ))) :
    slideMap P lam rc hN (inMiddle ν₁ ν₃ (weightCast (extParams P lam)
      (single_add_comm (Sum.inr (rc : ℕ)) β) (juxtapose _ _ β (y ⊗ₜ 1)))) = 0 := by
  induction hy using Submodule.span_induction with
  | zero => simp [← inMiddleMap_apply]
  | add a b _ _ ha hb =>
    rw [TensorProduct.add_tmul, map_add, map_add, ← inMiddleMap_apply, map_add, map_add,
      inMiddleMap_apply, inMiddleMap_apply, ha, hb, add_zero]
  | smul a y _ hy =>
    rw [← TensorProduct.smul_tmul', map_smul, map_smul, ← inMiddleMap_apply, map_smul, map_smul,
      inMiddleMap_apply, hy, smul_zero]
  | mem y hy =>
    obtain ⟨r, r', rfl⟩ := hy
    rw [← one_mul (1 : Canon.KLR.KLRAlgebra (extParams P lam) β), Canon.KLR.juxtapose_mul_mul,
      ← one_mul (1 : Canon.KLR.KLRAlgebra (extParams P lam) β), Canon.KLR.juxtapose_mul_mul,
      map_mul, map_mul, inMiddle_mul, inMiddle_mul, map_mul, map_mul]
    refine mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
    set c : I ⊕ ℕ := Sum.inr (rc : ℕ)
    have hsz : (0 : ℕ) < Canon.KLR.size (Finsupp.single c 1) := by simp [Canon.KLR.size]
    have hsz' : (0 : ℕ) < Canon.KLR.size (β + Finsupp.single c 1) := by simp [Canon.KLR.size]
    rw [← mul_one (Canon.KLR.x (extParams P lam) _ 0), Canon.KLR.juxtapose_x_mul _ hsz,
      Canon.KLR.juxtapose_one, map_mul, Canon.KLR.weightCast_x, Canon.KLR.concatUnit,
      map_sum, Finset.mul_sum, ← inMiddleMap_apply, map_sum, map_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [map_sum, Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [inMiddleMap_apply, Canon.KLR.weightCast_e, inMiddle, Canon.KLR.juxtapose_x_mul _ hsz',
      Canon.KLR.juxtapose_mul_x, add_zero, ← inMiddle, inMiddle_e, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [slideMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul, Canon.KLR.weightCast_x,
      Canon.KLR.weightCast_e]
    refine colourValue_eq_zero_of_mem_redIdeal (x_mul_e_mem_redIdeal rc ?_)
    simp only [Canon.KLR.Seq.append_val]
    rw [← s.length_eq, List.getElem?_append_right le_rfl, Nat.sub_self,
      Canon.KLR.Seq.eq_const u, Canon.KLR.Seq.const_val]
    rfl

section Slide

variable (hXmul : ∀ x ∈ X, ∀ r, x * r ∈ X)
  (hXR : ∀ (t : Canon.KLR.Seq β) (i : I) (l : List (I ⊕ ℕ)), t.1 = Sum.inl i :: l →
    ∀ u, u * Canon.KLR.e (extParams P lam) t ∈ X)

include hXmul hXR in
/-- The slide above one sequence with the strand first. -/
theorem isMove_ordered
    {s : Canon.KLR.Seq (ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃))}
    (hs : IsOrdered β rc s.1) (hN : ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃) =
      redContent μ L) :
    IsMove (inMiddle ν₁ ν₃ (juxtapose _ β (Finsupp.single (Sum.inr (rc : ℕ)) 1) (1 ⊗ₜ 1)))
      (inMiddle ν₁ ν₃ (besideStrand _ 1)) (inMiddle ν₁ ν₃ (passWord (extParams P lam) β _))
      (middleKilled ν₁ ν₃ (juxtaposeKilled X (strandDots P lam (Sum.inr (rc : ℕ)))))
      (middleKilled ν₁ ν₃ (besideKilled (Sum.inr (rc : ℕ)) X (strandDots P lam _))) s := by
  refine isMove_slide (apply_eq_zero_of_content rc hN) hXmul
    (fun y hy r => mul_mem_strandDots hy r) (exists_sub_mem_strandDots _)
    (R := Set.range Sum.inr) (fun t a l ht ha u => ?_) hs
  rcases a with i | m
  · rw [one_mul]
    exact hXR t i l ht u
  · exact absurd ⟨m, rfl⟩ ha

variable (X) in
/-- What is killed on the right of the part has its value there. -/
theorem slideMap_mem_topKilled
    {y : Canon.KLR.KLRAlgebra (extParams P lam)
      (ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃))}
    (hy : y ∈ middleKilled ν₁ ν₃ (juxtaposeKilled X (strandDots P lam (Sum.inr (rc : ℕ))))) :
    slideMap P lam rc hN y ∈ topKilled rc hN X := by
  refine (show middleKilled ν₁ ν₃ _ ≤ (topKilled rc hN X).comap
      (slideMap P lam rc hN).toLinearMap from middleKilled_le fun w hw r => ?_) hy
  simp only [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
  refine mul_mem_topKilled rc hN X ?_ _
  refine (show juxtaposeKilled X _ ≤ ((topKilled rc hN X).comap
    (slideMap P lam rc hN).toLinearMap).comap (inMiddleMap ν₁ ν₃) from
    juxtaposeKilled_le (fun x hx b r => ?_) fun a y hy r => ?_) hw
  · rw [← one_mul b, ← mul_one x, Canon.KLR.juxtapose_mul_mul, mul_assoc]
    simp only [Submodule.mem_comap, inMiddleMap_apply, AlgHom.toLinearMap_apply, inMiddle_mul,
      map_mul]
    exact Submodule.subset_span ⟨x, hx, _, rfl⟩
  · rw [← one_mul a, ← mul_one y, Canon.KLR.juxtapose_mul_mul, mul_assoc]
    simp only [Submodule.mem_comap, inMiddleMap_apply, AlgHom.toLinearMap_apply, inMiddle_mul,
      map_mul, slideMap_inMiddle_strandDots rc hN hy, zero_mul]
    exact zero_mem _

variable (X) in
/-- What is killed on the left of the part has its value there. -/
theorem slideMap_mem_bottomKilled
    {y : Canon.KLR.KLRAlgebra (extParams P lam)
      (ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃))}
    (hy : y ∈ middleKilled ν₁ ν₃
      (besideKilled (Sum.inr (rc : ℕ)) X (strandDots P lam (Sum.inr (rc : ℕ))))) :
    slideMap P lam rc hN y ∈ bottomKilled rc hN X := by
  refine (show middleKilled ν₁ ν₃ _ ≤ (bottomKilled rc hN X).comap
      (slideMap P lam rc hN).toLinearMap from middleKilled_le ?_) hy
  rintro _ ⟨w, hw, rfl⟩ r
  simp only [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
  refine mul_mem_bottomKilled rc hN X ?_ _
  refine (show juxtaposeKilled _ X ≤ (((bottomKilled rc hN X).comap
    (slideMap P lam rc hN).toLinearMap).comap (inMiddleMap ν₁ ν₃)).comap
      (weightCast (extParams P lam) (single_add_comm (Sum.inr (rc : ℕ)) β)).toLinearMap from
    juxtaposeKilled_le (fun y hy b r => ?_) fun a x hx r => ?_) hw
  · rw [← one_mul b, ← mul_one y, Canon.KLR.juxtapose_mul_mul, mul_assoc]
    simp only [Submodule.mem_comap, inMiddleMap_apply, AlgHom.toLinearMap_apply,
      AlgEquiv.toLinearMap_apply, inMiddle_mul, map_mul,
      slideMap_inMiddle_strandDots_left rc hN hy, zero_mul]
    exact zero_mem _
  · rw [← one_mul a, ← mul_one x, Canon.KLR.juxtapose_mul_mul, mul_assoc]
    simp only [Submodule.mem_comap, inMiddleMap_apply, AlgHom.toLinearMap_apply,
      AlgEquiv.toLinearMap_apply, inMiddle_mul, map_mul]
    exact Submodule.subset_span ⟨x, hx, _, rfl⟩

/-- The word moves a diagram of the part past the strand. -/
theorem slideWord_mul_slideBottom (u : Canon.KLR.KLRAlgebra (extParams P lam) β) :
    slideWord P lam rc hN * slideBottom P lam rc hN u =
      slideTop P lam rc hN u * slideWord P lam rc hN := by
  rw [slideWord, slideBottom, slideTop, ← map_mul, ← map_mul, ← inMiddle_mul, ← inMiddle_mul,
    juxtapose_mul_passWord (apply_eq_zero_of_content rc hN)]

/-- The word of the strand is that of the pass at its positions. -/
theorem slideWord_eq :
    slideWord P lam rc hN = colourValue P lam μ (crossingWord (extParams P lam) _
      (passLetters (Canon.KLR.size ν₁) (Canon.KLR.size β))) * slideBottom P lam rc hN 1 := by
  have hsz : Canon.KLR.size (β + Finsupp.single (Sum.inr (rc : ℕ)) 1) = Canon.KLR.size β + 1 := by
    simp [Canon.KLR.size]
  have hcast : ∀ w, weightCast (extParams P lam) hN (crossingWord (extParams P lam) _ w) =
      crossingWord (extParams P lam) (redContent μ L) w := fun w => by
    rw [crossingWord, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun a _ => Canon.KLR.weightCast_tau _ hN a)
  rw [slideWord, slideBottom, passWord,
    inMiddle_crossingWord_mul _ (fun a ha => by have := Canon.KLR.mem_passLetters ha; omega),
    map_mul,
    map_passLetters, Nat.add_zero]
  refine congrArg (· * slideMap P lam rc hN (inMiddle ν₁ ν₃ (besideStrand _ 1))) ?_
  exact congrArg (colourValue P lam μ) (hcast _)

/-- **What is killed goes to what is killed.** -/
theorem slideWord_mul_mem {y : CutBlock P lam μ} (hy : y ∈ bottomKilled rc hN X) :
    slideWord P lam rc hN * y ∈ topKilled rc hN X := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, q, rfl⟩ := hy
    rw [← mul_assoc, slideWord_mul_slideBottom, mul_assoc]
    exact Submodule.subset_span ⟨x, hx, _, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul a y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hy

include hord hXmul hXR

/-- **The slide is onto**: a diagram to the order with the strand on the right of the part is,
modulo what is killed, the word over one with the strand on the left. -/
theorem exists_slideWord_mul (q : CutBlock P lam μ) :
    ∃ q', slideTop P lam rc hN 1 * q * blockUnit P lam μ π' -
      slideWord P lam rc hN * (slideBottom P lam rc hN 1 * q' * blockUnit P lam μ π') ∈
        topKilled rc hN X := by
  obtain ⟨r, rfl⟩ := slideMap_surjective rc hN q
  have key : ∀ z : Triple μ L, ∃ r', slideTop P lam rc hN 1 * slideMap P lam rc hN r *
      colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π' z)) -
      slideWord P lam rc hN * (slideBottom P lam rc hN 1 * slideMap P lam rc hN r' *
        colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π' z))) ∈ topKilled rc hN X := fun z => by
    obtain ⟨r', hr'⟩ := (isMove_ordered rc hXmul hXR
      (s := ⟨(orderSeq μ π' z).1, hN.symm ▸ (orderSeq μ π' z).2⟩)
      (isOrdered_orderSeq rc hN hord z) hN).exists_pre r
    refine ⟨r', ?_⟩
    have h := slideMap_mem_topKilled rc hN X hr'
    simp only [map_sub, map_mul] at h
    have he : ∀ s, slideMap P lam rc hN (Canon.KLR.e _ s) = colourValue P lam μ
        (Canon.KLR.e _ ⟨s.1, hN ▸ s.2⟩) := fun s => by
      rw [slideMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Canon.KLR.weightCast_e]
    rw [he] at h
    exact h
  choose r' hr' using key
  refine ⟨∑ z, slideMap P lam rc hN (r' z) *
    colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π' z)), ?_⟩
  have e : slideBottom P lam rc hN 1 * (∑ z, slideMap P lam rc hN (r' z) *
      colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π' z))) * blockUnit P lam μ π' =
      ∑ z, slideBottom P lam rc hN 1 * slideMap P lam rc hN (r' z) *
        colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π' z)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_assoc _ _ (blockUnit P lam μ π'), mul_assoc (slideMap P lam rc hN (r' z)),
      colourValue_e_mul_blockUnit, ← mul_assoc]
  rw [e, blockUnit_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun z _ => hr' z

/-- The diagrams with a top at which the strand slides that have the value zero. -/
def slideZeros : Set (Canon.KLR.KLRAlgebra (extParams P lam)
    (ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃))) :=
  {g | slideMap P lam rc hN g = 0 ∧
    ∃ t : Canon.KLR.Seq _, IsOrdered β rc t.1 ∧ Canon.KLR.e _ t * g = g}

omit hord hXmul hXR in
/-- Below a top, what has the value zero factors through tops at which the strand slides. -/
theorem mem_span_slideZeros
    {s : Canon.KLR.Seq (ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃))}
    (hs : IsOrdered β rc s.1) (A : Canon.KLR.KLRAlgebra (extParams P lam)
      (ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃))) {k' : Canon.KLR.KLRAlgebra _ _}
    (hk' : slideMap P lam rc hN k' = 0) :
    A * k' * Canon.KLR.e _ s ∈ Submodule.span k
      {y | ∃ r, ∃ g ∈ slideZeros (P := P) (lam := lam) rc hN, ∃ r',
        y = A * r * g * r' * Canon.KLR.e _ s} := by
  set φ := weightCast (extParams P lam) hN with hφ
  set M := Submodule.span k {y | ∃ r, ∃ g ∈ slideZeros (P := P) (lam := lam) rc hN, ∃ r',
    y = A * r * g * r' * Canon.KLR.e _ s} with hM
  obtain ⟨p, hp, hpe⟩ := blockMap_eq_zero.1 (show blockMap P lam μ
    (redQuotientMap P lam μ (φ k')) = 0 from hk')
  have hq : φ k' - p ∈ redIdeal P lam μ := Ideal.Quotient.eq.1 hpe.symm
  rw [show k' = φ.symm p + φ.symm (φ k' - p) by rw [← map_add]; simp, mul_add, add_mul]
  refine add_mem ?_ ?_
  · clear hq hpe
    induction hp using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, mul_add, add_mul]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [map_smul, mul_smul_comm, smul_mul_assoc]
      exact Submodule.smul_mem _ a hx
    | mem p hp =>
      obtain ⟨a, b, f, i, l, hf, rfl⟩ := hp
      let v : Canon.KLR.Seq (ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃)) :=
        ⟨f.1, hN.symm ▸ f.2⟩
      have hv : φ.symm (Canon.KLR.e _ f) = Canon.KLR.e _ v :=
        φ.injective (by rw [AlgEquiv.apply_symm_apply, Canon.KLR.weightCast_e])
      rw [show A * φ.symm (a * Canon.KLR.e _ f * b) * Canon.KLR.e _ s =
          A * φ.symm a * (Canon.KLR.e _ v * φ.symm b * Canon.KLR.e _ s) by
        rw [map_mul, map_mul, hv]; simp only [mul_assoc]]
      refine (show Submodule.span k _ ≤ M.comap
          (LinearMap.mulLeft k (A * φ.symm a)) from Submodule.span_le.2 ?_)
        (e_mul_mul_e_mem_span (v := v) hf (φ.symm b))
      rintro _ ⟨r, r', v', ⟨l₁, l₂, hl, hl'⟩, rfl⟩
      refine Submodule.subset_span ⟨φ.symm a * r, Canon.KLR.e _ v', ⟨?_, v', ?_, ?_⟩, r', ?_⟩
      · rw [slideMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Canon.KLR.weightCast_e,
          colourValue, AlgHom.comp_apply, blockMap_eq_zero]
        exact ⟨_, Submodule.subset_span ⟨1, 1, ⟨v'.1, hN ▸ v'.2⟩, i, l₁ ++ l₂, hl',
          by simp⟩, rfl⟩
      · intro r hr hβ hsub
        refine hs r hr hβ ?_
        rw [hl'] at hsub
        rw [hl]
        rcases List.sublist_cons_iff.1 hsub with h | ⟨_, he, -⟩
        · exact h.trans ((List.Sublist.refl l₁).append (List.sublist_cons_self _ _))
        · obtain ⟨m, rfl⟩ := hr
          simp at he
      · exact Canon.KLR.e_mul_self _ _
      · simp only [LinearMap.mulLeft_apply, mul_assoc]
  · clear hp hpe
    suffices h : ∀ x ∈ redIdeal P lam μ, ∀ a, A * φ.symm (a * x) * Canon.KLR.e _ s ∈ M by
      simpa using h _ hq 1
    clear hq
    intro x hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy =>
      intro a
      rw [mul_add, map_add, mul_add, add_mul]
      exact add_mem (hx a) (hy a)
    | smul b x _ hx =>
      intro a
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (a * b)
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      intro a
      have hd : Commute (φ.symm (redDot P lam μ m)) (Canon.KLR.e _ s) := by
        refine φ.injective ?_
        rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
        exact Canon.Stendhal.commute_redDot _ _
      refine Submodule.subset_span ⟨φ.symm a, φ.symm (redDot P lam μ m) * Canon.KLR.e _ s,
        ⟨?_, s, hs, ?_⟩, 1, ?_⟩
      · rw [map_mul]
        refine mul_eq_zero_of_left ?_ _
        rw [slideMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
        exact colourValue_eq_zero_of_mem_redIdeal (Ideal.subset_span ⟨m, rfl⟩)
      · rw [← mul_assoc, ← hd.eq, mul_assoc, Canon.KLR.e_mul_self]
      · simp only [map_mul, mul_one, mul_assoc, Canon.KLR.e_mul_self]

omit hord in
/-- The slide is one to one above one sequence of the order, in the block. -/
theorem slideMap_mem_bottomKilled_of_mem
    {s : Canon.KLR.Seq (ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃))}
    (hs : IsOrdered β rc s.1) {z : Canon.KLR.KLRAlgebra (extParams P lam)
      (ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃))}
    (h : slideWord P lam rc hN *
        slideMap P lam rc hN (inMiddle ν₁ ν₃ (besideStrand _ 1) * z * Canon.KLR.e _ s) ∈
      topKilled rc hN X) :
    slideMap P lam rc hN (inMiddle ν₁ ν₃ (besideStrand _ 1) * z * Canon.KLR.e _ s) ∈
      bottomKilled rc hN X := by
  have hc := apply_eq_zero_of_content rc hN
  have hTmul : ∀ x ∈ middleKilled ν₁ ν₃ (juxtaposeKilled X
      (strandDots P lam (Sum.inr (rc : ℕ)))), ∀ r, x * r ∈ middleKilled ν₁ ν₃ (juxtaposeKilled X
      (strandDots P lam (Sum.inr (rc : ℕ)))) := fun x hx r => mul_mem_middleKilled hx r
  have hsup := (isMove_ordered rc hXmul hXR hs hN).sup hTmul (slideZeros rc hN) fun g hg =>
    ⟨_, isMove_ordered rc hXmul hXR hg.2.choose_spec.1 hN, hg.2.choose_spec.2⟩
  have hle : topKilled rc hN X ≤ (middleKilled ν₁ ν₃ (juxtaposeKilled X
      (strandDots P lam (Sum.inr (rc : ℕ))))).map (slideMap P lam rc hN).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, q, rfl⟩
    obtain ⟨r, rfl⟩ := slideMap_surjective rc hN q
    refine ⟨inMiddle ν₁ ν₃ (juxtapose _ β _ (x ⊗ₜ 1)) * r, hTmul _ (inMiddle_mem_middleKilled
      (Submodule.subset_span ⟨x ⊗ₜ 1, 1, ?_, (mul_one _).symm⟩)) _,
        map_mul (slideMap P lam rc hN) _ _⟩
    rw [TensorProduct.map_tmul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero X).2 hx,
      TensorProduct.zero_tmul]
  obtain ⟨m, hm, hme⟩ := hle h
  set S := inMiddle ν₁ ν₃ (juxtapose (extParams P lam) β
    (Finsupp.single (Sum.inr (rc : ℕ)) 1) (1 ⊗ₜ 1)) with hS
  set v := inMiddle ν₁ ν₃ (passWord (extParams P lam) β (Sum.inr (rc : ℕ))) *
    (inMiddle ν₁ ν₃ (besideStrand _ 1) * z * Canon.KLR.e _ s) with hv
  have hfix : S * v * Canon.KLR.e _ s = v := by
    have h1 : S * inMiddle ν₁ ν₃ (passWord (extParams P lam) β (Sum.inr (rc : ℕ))) =
        inMiddle ν₁ ν₃ (passWord (extParams P lam) β (Sum.inr (rc : ℕ))) *
          inMiddle ν₁ ν₃ (besideStrand _ 1) := by
      rw [hS, ← inMiddle_mul, juxtapose_mul_passWord hc, inMiddle_mul]
    have h2 : inMiddle ν₁ ν₃ (besideStrand (P := extParams P lam) (Sum.inr (rc : ℕ)) (1 :
        Canon.KLR.KLRAlgebra (extParams P lam) β)) * inMiddle ν₁ ν₃ (besideStrand _ 1) =
        inMiddle ν₁ ν₃ (besideStrand _ 1) := by
      rw [← inMiddle_mul, ← besideStrand_mul, one_mul]
    rw [hv]
    simp only [← mul_assoc]
    rw [h1, mul_assoc (inMiddle ν₁ ν₃ (passWord _ _ _)), h2, mul_assoc _ (Canon.KLR.e _ s),
      Canon.KLR.e_mul_self]
  have hmv : slideMap P lam rc hN (v - m) = 0 := by
    rw [map_sub, hv, map_mul, sub_eq_zero]
    exact hme.symm
  have hv' : v ∈ middleKilled ν₁ ν₃ (juxtaposeKilled X (strandDots P lam (Sum.inr (rc : ℕ)))) ⊔
      Submodule.span k {y | ∃ r, ∃ g ∈ slideZeros (P := P) (lam := lam) rc hN, ∃ r',
        y = S * r * g * r' * Canon.KLR.e _ s} := by
    rw [← hfix, show S * v * Canon.KLR.e _ s = S * m * Canon.KLR.e _ s +
      S * (v - m) * Canon.KLR.e _ s by rw [mul_sub, sub_mul, add_sub_cancel]]
    refine Submodule.add_mem_sup (hTmul _ ?_ _) (mem_span_slideZeros rc hN hs S hmv)
    refine (show middleKilled ν₁ ν₃ (juxtaposeKilled X (strandDots P lam (Sum.inr (rc : ℕ)))) ≤
      (middleKilled ν₁ ν₃ (juxtaposeKilled X (strandDots P lam (Sum.inr (rc : ℕ))))).comap
        (LinearMap.mulLeft k S) from middleKilled_le fun w hw r => ?_) hm
    simp only [Submodule.mem_comap, LinearMap.mulLeft_apply, hS, ← mul_assoc, ← inMiddle_mul]
    refine hTmul _ (inMiddle_mem_middleKilled ?_) r
    rw [Canon.KLR.juxtapose_one]
    exact concatUnit_mul_mem_juxtaposeKilled hw
  obtain ⟨x₁, hx₁, x₂, hx₂, he⟩ := Submodule.mem_sup.1 (hsup.mem_of_mem z hv')
  rw [← he, map_add]
  refine add_mem (slideMap_mem_bottomKilled rc hN X hx₁) ?_
  clear he
  induction hx₂ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r, g, hg, r', rfl⟩ := hy
    simp [map_mul, hg.1]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- **Only what is killed goes to what is killed**, below diagrams to the order. -/
theorem slideBottom_mul_mem (q : CutBlock P lam μ)
    (h : slideWord P lam rc hN * (slideBottom P lam rc hN 1 * q * blockUnit P lam μ π') ∈
      topKilled rc hN X) :
    slideBottom P lam rc hN 1 * q * blockUnit P lam μ π' ∈ bottomKilled rc hN X := by
  obtain ⟨r, rfl⟩ := slideMap_surjective rc hN q
  rw [blockUnit_eq_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun z _ => ?_
  let s : Canon.KLR.Seq (ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃)) :=
    ⟨(orderSeq μ π' z).1, hN.symm ▸ (orderSeq μ π' z).2⟩
  have e : slideBottom P lam rc hN 1 * slideMap P lam rc hN r *
      colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π' z)) =
      slideMap P lam rc hN (inMiddle ν₁ ν₃ (besideStrand _ 1) * r * Canon.KLR.e _ s) := by
    rw [map_mul, map_mul, slideBottom]
    refine congrArg (slideMap P lam rc hN (inMiddle ν₁ ν₃ (besideStrand _ 1)) *
      slideMap P lam rc hN r * ·) ?_
    rw [slideMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Canon.KLR.weightCast_e]
  rw [e]
  refine slideMap_mem_bottomKilled_of_mem rc hN hXmul hXR (isOrdered_orderSeq rc hN hord z) ?_
  rw [← e]
  have := mul_mem_topKilled rc hN X h (colourValue P lam μ (Canon.KLR.e _ (orderSeq μ π' z)))
  rw [mul_assoc, mul_assoc (slideBottom P lam rc hN 1 * _), blockUnit_mul_colourValue_e] at this
  exact this

end Slide

end FloerLinks.Webster.RedStrip

end
