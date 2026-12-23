/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.Stack
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.Filling
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Uniqueness.AddCollar

/-!
# The laws of collars hold

Both bases of an X-cobordism have embedded collars, along which collars are added to fillings and
fillings of cylinders are stacked.  As fillings with a piecewise-linear homeomorphism relative to
the boundary agree between collars, so do any two fillings between squares of collars.

## Main statements

* `HQFT.StateSum.collarLaws`: the laws of collars, from that invariance.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ)

open Classical in
/-- The laws of collars hold, as soon as fillings with a piecewise-linear homeomorphism relative
to the boundary agree between collars. -/
theorem collarLaws [PathConnectedSpace X]
    (hrel : ∀ {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
      (F F' : Filling W a b) (h : Canon.PLHomeomorph F.T.complex F'.T.complex)
      (c : C(F.T.complex.stdRealization, F'.T.complex.stdRealization)),
      (∀ y, (c y : Fin F'.T.numVertices → ℝ) = h.toFun y) →
      ContinuousMap.HomotopicRel (F.T.toHomeomorph : C(F.T.complex.stdRealization, W.W))
        ((F'.T.toHomeomorph : C(F'.T.complex.stdRealization, W.W)).comp c)
        (F.T.toHomeomorph ⁻¹' (𝓡∂ 3).boundary W.W) →
      b.collarValue φ R * F.value φ R * a.collarValue φ R =
        b.collarValue φ R * F'.value φ R * a.collarValue φ R) :
    CollarLaws.{u} φ R where
  nonempty := nonempty_filling
  collared_eq := @fun _ _ _ F F' =>
    Filling.collared_eq_of_agree (Filling.exists_agree φ R) hrel F F'
  collar := @fun _ m => (m.exists_collarFilling φ R).imp fun _ h => h.1
  addCollar₀ := @fun _ _ _ F => (F.exists_addCollar₀ φ R).imp fun _ h => h.1
  addCollar₁ := @fun _ _ _ F => (F.exists_addCollar₁ φ R).imp fun _ h => h.1
  stack₀ := @fun _ _ _ _ F A => exists_value_eq_stack₀
    (@fun _ _ _ F => (F.exists_addCollar₀ φ R).imp fun _ h => ⟨h.1, h.2.1⟩)
    (@fun _ _ _ F => F.exists_addCollar₁ φ R) F A
  stack₁ := @fun _ _ _ _ F B => exists_value_eq_stack₁
    (@fun _ _ _ F => (F.exists_addCollar₀ φ R).imp fun _ h => ⟨h.1, h.2.1⟩)
    (@fun _ _ _ F => F.exists_addCollar₁ φ R) F B

end HQFT.StateSum

end
