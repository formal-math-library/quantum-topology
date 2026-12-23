/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.SweepShapes
import Canon.DefectTQFT.HQFT.Comparison.Proofs.CollarKernel.Turn
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowsSetting

/-!
# A flip from the first side to the last side undone

A tetrahedron whose lower faces are the two at its side between its first two corners removes
that side and adds the one between its last two corners.  Its weight and the weight with the
other sign, summed over the new side and the states of the two upper faces, give the identity at
the removed side and the states of the lower faces, divided by the dimension of the removed label.

## Main results

* `StateSum.Graded.IsLabelFamily.sum_mul_swap_firstSide`: the flip undone at labels of given
  degrees, for either sign, over the states of the faces.
* `StateSum.Graded.IsLabelFamily.isFlipUndone`, `hasTriangles`: the hypotheses of a sweep for
  covered degrees.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork

universe u u₁ v₁ w

noncomputable section

namespace StateSum

namespace Graded.IsLabelFamily

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w} [Group G] [DecidableEq G]
  {γ : Grading G C} {J : Type*} [Fintype J] [DecidableEq J] {S S' : J → C} {deg : J → G}
  (hS : Graded.IsLabelFamily k γ deg S) (D : ∀ j, TraceDual tr (S j) (S' j))
  {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  {B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)}
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0) {st : J → J → J → Finset I₀}
  (hδ : ∀ a b c i i', i ∈ st a b c → i' ∈ st a b c →
    tr (S b) (B a b c i ≫ B' a b c i') = (if i = i' then 1 else 0) ∧
      tr (S b) (B a b c i' ≫ B' a b c i) = if i = i' then 1 else 0)
  (hst : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)
  (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹)

include hS D hcyc hB hsep hdim hδ hst hinv

/-- **Either sign and the other undo each other at the first side**: summed over the labels of
the last side of its degree and the states of the two faces at it. -/
theorem sum_mul_swap_firstSide (P : Bool) (e02 e12 e13 e03 x x' : J)
    (hcov : Covers γ deg S (deg e03 * (deg e02)⁻¹)) (s t s' t' : I₀) (hs : s ∈ st e12 e02 x)
    (ht : t ∈ st e13 e03 x) (hs' : s' ∈ st e12 e02 x') (ht' : t' ∈ st e13 e03 x') :
    ∑ j ∈ Finset.univ.filter (fun j => deg j = deg e03 * (deg e02)⁻¹), tr (S j) (𝟙 _) *
      ∑ i ∈ st j e13 e12, ∑ l ∈ st j e03 e02,
        (if P then (categoryLabelModel tr S B B' hB).gp
          else (categoryLabelModel tr S B B' hB).gn) x e02 e12 j e13 e03 i l t s *
          (if P then (categoryLabelModel tr S B B' hB).gn
            else (categoryLabelModel tr S B B' hB).gp) x' e02 e12 j e13 e03 i l t' s' =
      if x = x' ∧ s = s' ∧ t = t' then (tr (S x) (𝟙 _))⁻¹ else 0 := by
  have hzero : ∀ y j i l u v, i ∉ st j e13 e12 ∨ l ∉ st j e03 e02 →
      (categoryLabelModel tr S B B' hB).gp y e02 e12 j e13 e03 i l v u = 0 := by
    intro y j i l u v h
    show posWeight tr (S y) (S e02) (S e12) (S j) (S e13) (S e03) (B j e03 e02 l) (B e12 e02 y u)
      (B' j e13 e12 i) (B' e13 e03 y v) = 0
    rcases h with h | h
    · simp [posWeight, (hst _ _ _ i h).2]
    · simp [posWeight, (hst _ _ _ l h).1]
  have main : ∀ y y' u v u' v', u ∈ st e12 e02 y → v ∈ st e13 e03 y → u' ∈ st e12 e02 y' →
      v' ∈ st e13 e03 y' →
      ∑ j ∈ Finset.univ.filter (fun j => deg j = deg e03 * (deg e02)⁻¹), tr (S j) (𝟙 _) *
          ∑ i ∈ st j e13 e12, ∑ l ∈ st j e03 e02,
            (categoryLabelModel tr S B B' hB).gp y e02 e12 j e13 e03 i l v u *
              (categoryLabelModel tr S B B' hB).gn y' e02 e12 j e13 e03 i l v' u' =
        if y = y' ∧ u = u' ∧ v = v' then (tr (S y) (𝟙 _))⁻¹ else 0 := by
    intro y y' u v u' v' hu hv hu' hv'
    refine Eq.trans ?_ ((FurtherProofs.HQFTComparison.sum_gp_mul_gn_2031 hcyc S S' D B B'
      hS.exists_smul_id_eq hS.eq_zero hB hsep hdim st hδ e02 e12 e13 e03 y y' _
      (hS.sum_covec102_comp_vec102 D hcyc hB hinv e03 e02 hcov) v u v' u' hv hu hv' hu').trans
        (by simp only [and_comm]))
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finset.sum_eq_zero fun l _ => by
      rw [hzero y j i l u v (Or.inl hi), zero_mul]]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_subset (Finset.subset_univ _) fun l _ hl => by
      rw [hzero y j i l u v (Or.inr hl), zero_mul]
  cases P
  · refine Eq.trans ?_ ((main x' x s' t' s t hs' ht' hs ht).trans ?_)
    · exact Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun l _ => mul_comm _ _)
    · by_cases h : x = x' ∧ s = s' ∧ t = t'
      · obtain ⟨rfl, rfl, rfl⟩ := h
        rfl
      · rw [if_neg h, if_neg fun h' => h ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩]
  · exact main x x' s t s' t' hs ht hs' ht'

/-- **A flip of a sweep is undone** at covered degrees. -/
theorem isFlipUndone (degs : Set G) (hcov : ∀ g ∈ degs, Covers γ deg S g) :
    FieldTheoryResults.RimSystem.IsFlipUndone (categoryLabelModel tr S B B' hB).gp
      (categoryLabelModel tr S B B' hB).gn (fun g => Finset.univ.filter fun j => deg j = g) st
      (fun j => tr (S j) (𝟙 (S j))) degs := by
  intro P M hM hmem e02 he02 e12 he12 e13 he13 e03 he03 x hx x' hx' s hs t ht s' hs' t' ht'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he02 he03
  have h02 : (M 2 0)⁻¹ = M 0 2 := by
    have h₁ : M 2 2 = 1 := mul_eq_left.1 (hM 2 2 2).symm
    exact inv_eq_of_mul_eq_one_right ((hM 2 0 2).symm.trans h₁)
  have h32 : deg e03 * (deg e02)⁻¹ = M 3 2 := by rw [he03, he02, h02, ← hM]
  have := hS.sum_mul_swap_firstSide D hcyc hB hsep hdim hδ hst hinv P e02 e12 e13 e03 x x'
    (h32 ▸ hcov _ (hmem 3 2)) s t s' t' hs ht hs' ht'
  rw [h32] at this
  convert this

end Graded.IsLabelFamily

namespace Graded.IsLabelFamily

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {G : Type w} [Group G] [DecidableEq G]
  {γ : Grading G C} (hγ : γ.IsGFusion k) {J : Type*} [Fintype J] {S : J → C} {deg : J → G}
  (hS : Graded.IsLabelFamily k γ deg S) {I₀ : Type*} [Fintype I₀]
  {B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)}
  (hB : ∀ a b c : J,
    IsDualPair (tracePairing (scalarTraceForm k) (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  {st : J → J → J → Finset I₀}
  (hst : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)

include hγ hS hB hst

/-- **An admissible triangle stands on every label**, with a side of any covered degree: the
product of two labels has non-zero dimension. -/
theorem hasTriangles (degs : Set G) (hcov : ∀ g ∈ degs, Covers γ deg S g) :
    FieldTheoryResults.RimSystem.HasTriangles (fun g => Finset.univ.filter fun j => deg j = g) st degs := by
  intro g h hg hgh x hx
  obtain ⟨z, hz⟩ := hS.exists_deg_eq hγ (hcov g hg)
  obtain rfl : deg x = h := (Finset.mem_filter.1 hx).2
  refine ⟨z, by simp [hz], ?_⟩
  by_contra hne
  push Not at hne
  have hsum := sum_fibre_smul_sum_comp hS (scalarTraceForm k) (hcov _ hgh)
    (hz ▸ γ.tensor_mem (hS.mem z) (hS.mem x)) (fun y i => B z y x i) (fun y i => B' z y x i)
    fun y _ => hB z y x
  refine mul_ne_zero (tr_id_ne_zero hS hγ z) (tr_id_ne_zero hS hγ x) ?_
  rw [scalarTraceForm_id k hγ.unit_end, scalarTraceForm_id k hγ.unit_end,
    ← PivotalCategoryB.scalarDim_tensor k hγ.unit_end, ← scalarTraceForm_id k hγ.unit_end, ← hsum]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun y hy => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  have hyS := hne y (Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_fibre.1 hy⟩)
  rw [(hst z y x i (by rw [hyS]; simp)).1, Limits.comp_zero, map_zero]

end Graded.IsLabelFamily

end StateSum

end
