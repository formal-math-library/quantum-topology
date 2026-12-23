import Canon.RepresentationTheory.Hecke.QAnalog
import Mathlib.Data.ZMod.Basic

/-!
# The sign of an element of the Weyl group

An element of the Weyl group permutes the positive roots up to sign.  So the sign that the number of
inversions gives is multiplicative, and twice the shift in the dot action is the difference of the
sum of the positive roots and its image.
-/

open RootPairing

namespace ComplementaryLemmas

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)

open scoped Classical in
/-- An element of the Weyl group permutes the positive roots up to sign. -/
theorem sum_isPos_perm [Fintype ι] {A : Type*} [AddCommMonoid A] (f : ι → A) (w : P.weylGroup) :
    letI := P.indexNeg
    ∑ i with b.IsPos i, (if b.IsPos (P.weylGroupToPerm w i) then f (P.weylGroupToPerm w i) else
      f (-P.weylGroupToPerm w i)) = ∑ i with b.IsPos i, f i := by
  let := P.indexNeg
  let τ (i : ι) : ι := if b.IsPos (P.weylGroupToPerm w i) then P.weylGroupToPerm w i else
    -P.weylGroupToPerm w i
  have hneg (i : ι) : P.root (-i) = -P.root i := P.root_eq_neg_iff.2 rfl
  have hτ (i : ι) : P.root (τ i) = w • P.root i ∨ P.root (τ i) = -(w • P.root i) := by
    rw [P.weylGroup_apply_root]
    by_cases h : b.IsPos (P.weylGroupToPerm w i)
    · exact Or.inl (by simp only [τ, if_pos h])
    · exact Or.inr (by simp only [τ, if_neg h, hneg])
  have hmaps : ∀ i ∈ Finset.univ.filter b.IsPos, τ i ∈ Finset.univ.filter b.IsPos := by
    intro i _
    by_cases h : b.IsPos (P.weylGroupToPerm w i)
    · simpa only [τ, if_pos h, Finset.mem_filter_univ] using h
    · simpa only [τ, if_neg h, Finset.mem_filter_univ] using (Base.IsPos.neg_iff_not b _).2 h
  have hinj : ∀ i ∈ Finset.univ.filter b.IsPos, ∀ j ∈ Finset.univ.filter b.IsPos,
      τ i = τ j → i = j := by
    intro i hi j hj hij
    rw [Finset.mem_filter_univ] at hi hj
    have h : P.root i = P.root j ∨ P.root i = -P.root j := by
      have h₁ := congrArg P.root hij
      rcases hτ i with h₂ | h₂ <;> rcases hτ j with h₃ | h₃ <;> rw [h₂, h₃] at h₁
      · exact Or.inl (smul_left_cancel w h₁)
      · exact Or.inr (smul_left_cancel w (h₁.trans (smul_neg w _).symm))
      · exact Or.inr (smul_left_cancel w ((neg_eq_iff_eq_neg.1 h₁).trans (smul_neg w _).symm))
      · exact Or.inl (smul_left_cancel w (neg_injective h₁))
    rcases h with h | h
    · exact P.root.injective h
    · have h₁ : i = -j := P.root_eq_neg_iff.1 h
      exact absurd hj ((Base.IsPos.neg_iff_not b j).1 (h₁ ▸ hi))
  refine Finset.sum_nbij τ hmaps hinj (Finset.surjOn_of_injOn_of_card_le τ hmaps hinj le_rfl)
    fun i _ => ?_
  by_cases h : b.IsPos (P.weylGroupToPerm w i)
  · simp only [τ, if_pos h]
  · simp only [τ, if_neg h]

variable [Fintype ι]

/-- The number of inversions modulo two is additive. -/
theorem ncard_inversionSet_mul (v w : P.weylGroup) : ((b.inversionSet (v * w)).ncard : ZMod 2) =
    (b.inversionSet v).ncard + (b.inversionSet w).ncard := by
  classical
  let := P.indexNeg
  have hcard (u : P.weylGroup) : ((b.inversionSet u).ncard : ZMod 2) =
      ∑ i with b.IsPos i, if b.IsPos (P.weylGroupToPerm u⁻¹ i) then 0 else 1 := by
    have h : b.inversionSet u = ((Finset.univ.filter b.IsPos).filter
        fun i => ¬ b.IsPos (P.weylGroupToPerm u⁻¹ i) : Finset ι) := by
      ext i
      simp [Base.inversionSet]
    rw [h, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Finset.sum_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all
  have hneg (u : P.weylGroup) (i : ι) : P.weylGroupToPerm u (-i) = -P.weylGroupToPerm u i :=
    P.root_eq_neg_iff.1 (by
      rw [← P.weylGroup_apply_root, ← P.weylGroup_apply_root, ← smul_neg]
      exact congrArg _ (P.root_eq_neg_iff.2 rfl))
  have h := sum_isPos_perm b (fun i => if b.IsPos (P.weylGroupToPerm w⁻¹ i) then (0 : ZMod 2)
    else 1) v⁻¹
  rw [hcard (v * w), hcard v, hcard w, ← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, hneg, Base.IsPos.neg_iff_not]
  split_ifs <;> rfl

/-- The sign that the number of inversions gives is multiplicative. -/
theorem neg_one_pow_inversionSet_mul {A : Type*} [Monoid A] [HasDistribNeg A]
    (v w : P.weylGroup) : (-1 : A) ^ (b.inversionSet (v * w)).ncard =
      (-1) ^ (b.inversionSet v).ncard * (-1) ^ (b.inversionSet w).ncard := by
  rw [← pow_add]
  refine neg_one_pow_congr ?_
  rw [← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even, ncard_inversionSet_mul,
    Nat.cast_add]

/-- A simple reflection has one inversion, its simple root. -/
theorem inversionSet_ofIdx [P.IsReduced] {j : ι} (hj : j ∈ b.support) :
    b.inversionSet (weylGroup.ofIdx P j) = {j} := by
  let := P.indexNeg
  have h (i : ι) : P.weylGroupToPerm (weylGroup.ofIdx P j)⁻¹ i = P.reflectionPerm j i := by
    rw [map_inv]
    change (Equiv.indexHom P (Equiv.reflection P j))⁻¹ i = _
    rw [← map_inv, Equiv.reflection_inv, Equiv.indexHom_apply, Equiv.reflection_indexEquiv]
  ext i
  rw [Base.inversionSet, Set.mem_ofPred_eq, h, Set.mem_singleton_iff]
  refine ⟨fun hi => not_not.1 fun hij => hi.2 (hi.1.reflectionPerm hj hij), ?_⟩
  rintro rfl
  have hi := Base.isPos_of_mem_support hj
  exact ⟨hi, fun h => (Base.IsPos.neg_iff_not b i).1 h hi⟩

open scoped Classical in
/-- Twice the shift in the dot action of `w` is the difference of the images of the sum of the
positive roots under `w` and the identity. -/
theorem two_nsmul_weylDot_zero (w : P.weylGroup) : 2 • b.weylDot w 0 =
    w • (∑ i with b.IsPos i, P.root i) - ∑ i with b.IsPos i, P.root i := by
  let := P.indexNeg
  have hneg (i : ι) : P.root (-i) = -P.root i := P.root_eq_neg_iff.2 rfl
  have h : b.weylDot w 0 = ∑ i with b.IsPos i, if b.IsPos (P.weylGroupToPerm w i) then 0 else
      P.root (P.weylGroupToPerm w i) := by
    rw [Base.weylDot, zero_add, ← Finset.filter_filter, Finset.sum_filter, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_ite, smul_zero, ite_not]
    exact if_congr Iff.rfl rfl (P.weylGroup_apply_root w i)
  rw [eq_sub_iff_add_eq, h]
  refine (congrArg _ (sum_isPos_perm b P.root w).symm).trans ?_
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.weylGroup_apply_root]
  split_ifs
  · rw [smul_zero, zero_add]
  · rw [hneg, two_nsmul, add_neg_cancel_right]

/-- The dot action is affine. -/
theorem weylDot_eq (w : P.weylGroup) (l : M) : b.weylDot w l = w • l + b.weylDot w 0 := by
  rw [Base.weylDot, Base.weylDot, zero_add, smul_add]
  rfl

end ComplementaryLemmas
