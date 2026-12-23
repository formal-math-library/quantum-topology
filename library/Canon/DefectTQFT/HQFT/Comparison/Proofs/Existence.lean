/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.Theory
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.FillingValue

/-!
# The state sum theory of a graded category exists

The theory of the marks and fillings of X-surfaces, which has the closed state sum invariants, is
the state sum theory of the category on all surfaces and cobordisms.

## Main results

* `DefectTQFT.exists_isStateSumTheory`
-/

open CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum

universe w w' v' v₁ u₁

namespace DefectTQFT

/-- **The state sum HQFT of a spherical fusion graded category with `dim C₁ ≠ 0` exists**, with
any representatives of the simple objects of each degree. -/
theorem exists_isStateSumTheory {k : Type w} [Field k] {G : Type w'} [Group G] {X : Type v'}
    [TopologicalSpace X] (x : X) (T : PointedEilenbergMacLaneOne G X x) {C : Type u₁}
    [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
    (γ : Grading G C) (hγ : γ.IsGFusion k) (n : G → ℕ) (S : ∀ a, Fin (n a) → C)
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hdim : ∑ i, _root_.StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ≠ 0) :
    ∃ H : HQFT.{0} X x 2 k,
      IsStateSumTheory (fun a i => ⟨S a i, (hS a).end_scalar i⟩) γ T.fundamentalGroupEquiv H := by
  have hX := T.isEilenbergMacLaneOne
  have := hX.1
  replace hdim : ∀ (m : ℕ) (I : Fin m → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, _root_.StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 ≠ 0 := fun m I hI =>
    sum_sphericalTrace_sq_eq (hS 1) hI ▸ hdim
  let φ := T.fundamentalGroupEquiv
  have L : TransportLaws.{0} φ (Reps.ofFamily hγ n S hS) :=
    transportLaws_ofFamily φ hγ n S hS hdim
  have hD := (Reps.ofFamily hγ n S hS).categoryDim_ne_zero hdim
  exact ⟨_, L.isStateSumTheory_kernel hD (Filling.value_eq φ hγ hS hD) (unionLaws φ _) hX⟩

end DefectTQFT
