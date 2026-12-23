/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.Theory

/-!
# Closed values of a state sum theory

The space of an empty surface is the ground field, identified with the functions on its single
colouring, so on a cobordism between empty surfaces any state sum theory takes the value of any
filling.

## Main results

* `DefectTQFT.IsStateSumTheory.closed_value_eq_filling`: the value.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum Matrix
open scoped Manifold

universe u w w' v' v₁ u₁

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **The closed value of a state sum theory is the value of every filling.** -/
theorem IsStateSumTheory.closed_value_eq_filling (hγ : γ.IsGFusion k) {n : G → ℕ}
    {S : ∀ a, Fin (n a) → C} (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    {H : HQFT.{u} X x 2 k} (hH : IsStateSumTheory (gradedSimples hS) γ φ H)
    {W : XCobordism.{u} X x 2} (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M)
    {a : Mark x W.xBase₀} {b : Mark x W.xBase₁} (F : Filling W a b)
    (c₁ : b.Col φ (Reps.ofFamily hγ n S hS)) (c₀ : a.Col φ (Reps.ofFamily hγ n S hS)) :
    H.unitIso _ h₁ (H.τ W ((H.unitIso _ h₀).symm 1)) =
      F.value φ (Reps.ofFamily hγ n S hS) c₁ c₀ := by
  classical
  obtain ⟨-, -, hD, -, e, -, -, hunit, hτ⟩ := hH
  obtain ⟨u₀⟩ := a.nonempty_unique_col φ (Reps.ofFamily hγ n S hS) h₀
  have key := congrFun (hτ W a.T b.T a.isOfClass b.isOfClass a.path b.path
    F.toCobordismTriangulation F.path F.isOfClass F.path₀ F.path₁ ((H.unitIso _ h₀).symm 1))
    (b.colGraded hγ hS c₁)
  have huniq : ∀ c, c = a.colGraded hγ hS c₀ := fun c => by
    obtain ⟨d, rfl⟩ := (a.colGraded hγ hS).surjective c
    rw [u₀.uniq d, u₀.uniq c₀]
  rw [hunit _ _ _ _ h₁, Matrix.mulVec, dotProduct, Finset.sum_eq_single (a.colGraded hγ hS c₀)
      (fun c _ hc => absurd (huniq c) hc) (fun h => absurd (Finset.mem_univ _) h),
    hunit _ _ _ _ h₀, LinearEquiv.apply_symm_apply, mul_one] at key
  refine key.trans ((F.gradedStateSum_eq_value hD (edgeDegree_eq_inv_edgeLabel _ _ _)
    (edgeDegree_eq_inv_edgeLabel _ _ _) c₁ c₀).trans ?_)
  rw [gradedWeight_of_isEmpty, gradedWeight_of_isEmpty, inv_one, one_mul, mul_one]

end DefectTQFT

end
