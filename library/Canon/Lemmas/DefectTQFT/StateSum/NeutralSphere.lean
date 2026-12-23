/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic
import Canon.Lemmas.StateSum.Graded.Moves
import Canon.Lemmas.StateSum.SphereValue
import Canon.Lemmas.StateSum.Swap

/-!
# The neutral component on the boundary of the 4-simplex

The representatives of the neutral component of a fusion graded category label the boundary of
the 4-simplex with trivial degrees.  Whatever the dimensions of the objects, the state sum of
either orientation is the fourth power of the dimension of the component, and the sum over the
labels and states of one positive and one negative tetrahedron with common faces is its third
power.

* `StateSum.Neutral.sum_gp_mul_gn`, `StateSum.Neutral.combSum_sphere`,
  `StateSum.Neutral.combSum_sphere_opposite`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorNetwork
open PreAbstractSimplicialComplex

universe w w' v u z

noncomputable section

namespace StateSum.Neutral

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {n : ℕ} {S : Fin n → C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] in
/-- Representatives of a degree are a family of labels of that degree that covers it. -/
theorem isLabelFamily_covers {g : G} (hS : γ.IsRepresentativeSimples k g S) :
    Graded.IsLabelFamily k γ (fun _ => g) S ∧ Graded.Covers γ (fun _ => g) S g := by
  refine ⟨⟨hS.mem, hS.end_scalar, hS.eq_zero⟩, fun Y hY => ?_⟩
  obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ := hS.exists_decomposition Y hY
  refine ⟨m, fun l => ⟨⟨s l, rfl⟩, e.hom ≫ b.π l, b.ι l ≫ e.inv⟩, ?_⟩
  calc ∑ l, (e.hom ≫ b.π l) ≫ b.ι l ≫ e.inv = e.hom ≫ (∑ l, b.π l ≫ b.ι l) ≫ e.inv := by
        simp [Preadditive.comp_sum, Preadditive.sum_comp]
    _ = 𝟙 Y := by rw [IsBilimit.total hb]; simp

variable (hγ : γ.IsGFusion k) (hS : γ.IsRepresentativeSimples k 1 S) {I₀ : Type z} [Fintype I₀]
  (B : ∀ a b c : Fin n, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : Fin n, I₀ → (S a ⊗ S c ⟶ S b))
  (hB : ∀ a b c : Fin n,
    IsDualPair (tracePairing (scalarTraceForm k) (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

include hγ hS

/-- The bubble identity inside the neutral component. -/
theorem bubble (b c : Fin n) :
    ∑ a, scalarTraceForm k (S a) (𝟙 (S a)) * (Module.finrank k (S b ⟶ S c ⊗ S a) : k) =
      scalarTraceForm k (S c) (𝟙 (S c)) * scalarTraceForm k (S b) (𝟙 (S b)) := by
  classical
  obtain ⟨hF, hC⟩ := isLabelFamily_covers hS
  simpa [Graded.fibre] using
    Graded.sum_fibre_bubble hF hγ (b := b) (c := c) (g := (1 : G)) (by simp) hC

omit [IsAdditiveSpherical k C] hγ in
include hB in
/-- The completeness relation inside the neutral component. -/
theorem completeness (p r : Fin n) :
    ∑ q, scalarTraceForm k (S q) (𝟙 (S q)) • ∑ i, B' p q r i ≫ B p q r i = 𝟙 (S p ⊗ S r) := by
  classical
  obtain ⟨hF, hC⟩ := isLabelFamily_covers hS
  have hm : γ.component 1 (S p ⊗ S r) := by
    have h := γ.tensor_mem (hS.mem p) (hS.mem r)
    rwa [mul_one] at h
  simpa [Graded.fibre] using Graded.sum_fibre_smul_sum_comp hF (scalarTraceForm k) hC hm
    (fun q => B p q r) (fun q => B' p q r) fun q _ => hB p q r

omit [IsAdditiveSpherical k C] hS in
/-- The dimension of the component is the sum of the squares of the weights of its labels. -/
theorem categoryDim_eq :
    PivotalCategoryB.categoryDim k S =
      ∑ j, (categoryLabelModel (scalarTraceForm k) S B B' hB).d j ^ 2 := by
  unfold PivotalCategoryB.categoryDim
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (· ^ 2) (scalarTraceForm_id k hγ.unit_end (S j)).symm

/-- **Two tetrahedra with common faces.**  The weights of a positive and of a negative
tetrahedron with the same labels and states sum to the third power of the dimension. -/
theorem sum_gp_mul_gn :
    let M := categoryLabelModel (scalarTraceForm k) S B B' hB
    ∑ e02, ∑ e04, ∑ e24, ∑ e01, ∑ e12, ∑ e14,
      M.d e02 * M.d e04 * M.d e24 * M.d e01 * M.d e12 * M.d e14 *
        ∑ s024, ∑ s012, ∑ s014, ∑ s124,
          M.gp e01 e02 e12 e24 e14 e04 s124 s024 s014 s012 *
            M.gn e01 e02 e12 e24 e14 e04 s124 s024 s014 s012 =
      PivotalCategoryB.categoryDim k S ^ 3 := by
  intro M
  rw [categoryDim_eq hγ B B' hB]
  exact categoryLabelModel_sum_gp_mul_gn (scalarTraceForm k) S B B'
    (isLabelFamily_covers hS).1.exists_smul_id_eq hB
    (Graded.tr_id_ne_zero (isLabelFamily_covers hS).1 hγ) (bubble hγ hS)
    (completeness hS B B' hB)

/-- **The boundary of the 4-simplex.**  Its state sum is the fourth power of the dimension. -/
theorem combSum_sphere :
    (categoryLabelModel (scalarTraceForm k) S B B' hB).combSum (skeleton (Fin 5) 3)
        (simplexBoundaryOrientation 4) = PivotalCategoryB.categoryDim k S ^ 4 := by
  rw [categoryDim_eq hγ B B' hB]
  exact combSum_sphere_of_isOneFour
    (categoryLabelModel_isOneFour (scalarTraceForm k) S B B'
      (isLabelFamily_covers hS).1.exists_smul_id_eq hB
      (Graded.tr_id_ne_zero (isLabelFamily_covers hS).1 hγ) (bubble hγ hS)
      (completeness hS B B' hB))
    (by rw [← categoryDim_eq hγ B B' hB]; exact sum_gp_mul_gn hγ hS B B' hB)

/-- **The other orientation.**  Exchanging the vertices `0` and `1` reverses the boundary of the
4-simplex, so that orientation has the same state sum. -/
theorem combSum_sphere_opposite :
    (categoryLabelModel (scalarTraceForm k) S B B' hB).combSum (skeleton (Fin 5) 3)
        {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} =
      PivotalCategoryB.categoryDim k S ^ 4 := by
  classical
  have key : ∀ x y : Fin 5, x < y → y ≠ 1 →
      Equiv.swap (0 : Fin 5) 1 x < Equiv.swap (0 : Fin 5) 1 y := by decide
  obtain ⟨hF, hC⟩ := isLabelFamily_covers hS
  obtain ⟨D, -⟩ := Graded.exists_swapData hF B B' hB fun _ => by rw [inv_one]; exact hC
  have h := LabelModel.combSum_map_of_forall_lt (f := Equiv.swap (0 : Fin 5) 1) (v := 1)
    (M := categoryLabelModel (scalarTraceForm k) S B B' hB) D
    (isSingularManifold_skeleton (V := Fin 5) (by simp)) isOrientation_skeleton
    (Equiv.injective _).injOn fun _ _ x _ y _ => key x y
  simp only [skeleton_map_equiv,
    image_simplexBoundaryOrientation_of_sign_eq_neg_one
      (Equiv.Perm.sign_swap (show (0 : Fin 5) ≠ 1 by decide))] at h
  rw [h]
  exact combSum_sphere hγ hS B B' hB

end StateSum.Neutral

end
