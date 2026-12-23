/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.CommonMember
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedBundle
import Canon.Lemmas.FurtherProofs.LoopAtlas.Generation

/-!
# Root elements in the transition of a bundle

A bundle that is glued by a point of the group over the overlap of two charts stays in its component
if the point is multiplied by a product of root elements: a root element is joined to the unit by
a line.

## Main results

* `ClassicalLanglands.isLinked_gluedBundle_mul`
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry MonoidalCategory Polynomial
open HopfAlgebra ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

universe u

namespace ClassicalLanglands

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {ι Λ Y : Type*} [AddCommGroup Λ]
  [AddCommGroup Y]

/-- The bundles of one family of transitions over the affine line are linked. -/
theorem isLinked_gluedBundle_eval
    (G : Points k H (k[X] ⊗[k] C.toTwoChartCurve.A)) (a b : k) :
    IsLinked Bun.toBase (gluedBundle C (paramMap H C.toTwoChartCurve.A (aeval a) G))
      (gluedBundle C (paramMap H C.toTwoChartCurve.A (aeval b) G)) := by
  have h (c : k) : Nonempty
      (gluedBundle C (paramMap H C.toTwoChartCurve.A (aeval c) G) ⟶ gluedBundle C G) := by
    obtain ⟨m, -⟩ := (exists_gluedBundle_hom_iff (aeval c) G
      (paramMap H C.toTwoChartCurve.A (aeval c) G)).2 ⟨1, 1, by simp⟩
    exact ⟨m⟩
  exact .single ⟨inferInstanceAs (Nonempty (PrimeSpectrum k)), _,
    inferInstanceAs (PreirreducibleSpace (PrimeSpectrum k[X])), h a, h b⟩

/-- **Root elements in a transition do not change the component**: a bundle is linked to the one
whose transition is multiplied by a product of root elements. -/
theorem isLinked_gluedBundle_mul (D : CellDatum k H ι Λ Y)
    {e : Points k H (k ⊗[k] C.toTwoChartCurve.A)} (he : e ∈ D.elementary _)
    (g : Points k H (k ⊗[k] C.toTwoChartCurve.A)) :
    IsLinked Bun.toBase (gluedBundle C (e * g)) (gluedBundle C g) ∧
      IsLinked Bun.toBase (gluedBundle C g) (gluedBundle C (e * g)) := by
  induction he using Subgroup.closure_induction generalizing g with
  | mem e he =>
    obtain ⟨i, r, rfl⟩ := he
    let j := Algebra.TensorProduct.map (Algebra.ofId k k[X]) (AlgHom.id k C.toTwoChartCurve.A)
    let G := D.x i ((Polynomial.X : k[X]) ⊗ₜ[k] (1 : C.toTwoChartCurve.A) * j r) *
      paramMap H C.toTwoChartCurve.A (Algebra.ofId k k[X]) g
    have h (a : k) : paramMap H C.toTwoChartCurve.A (aeval a) G = D.x i (a • r) * g := by
      have hj (z : k ⊗[k] C.toTwoChartCurve.A) :
          Algebra.TensorProduct.map (aeval a) (AlgHom.id k C.toTwoChartCurve.A) (j z) = z := by
        rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
          Subsingleton.elim ((aeval a).comp (Algebra.ofId k k[X])) (AlgHom.id k k), AlgHom.comp_id,
          Algebra.TensorProduct.map_id]
        rfl
      rw [map_mul, paramMap_paramMap,
        Subsingleton.elim ((aeval a).comp (Algebra.ofId k k[X])) (AlgHom.id k k), paramMap_id,
        paramMap, D.map_x, map_mul, hj, Algebra.TensorProduct.map_tmul, aeval_X, map_one]
      exact congrArg (fun x ↦ D.x i x * g) (Algebra.smul_def a r).symm
    have h₀ := isLinked_gluedBundle_eval G 1 0
    have h₁ := isLinked_gluedBundle_eval G 0 1
    rw [h, h, one_smul, zero_smul, D.x_zero, one_mul] at h₀ h₁
    exact ⟨h₀, h₁⟩
  | one => simp [Relation.ReflTransGen.refl]
  | mul e e' _ _ h h' =>
    rw [mul_assoc]
    exact ⟨(h _).1.trans (h' g).1, (h' g).2.trans (h _).2⟩
  | inv e _ h =>
    have := h (e⁻¹ * g)
    rw [mul_inv_cancel_left] at this
    exact this.symm

end ClassicalLanglands
