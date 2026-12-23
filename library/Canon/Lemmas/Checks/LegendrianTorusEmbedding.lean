/-
Legendrian embeddings of the torus are smooth embeddings.
-/
import Canon.Knot.ConormalTorus
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Legendrian embeddings are embeddings

A Legendrian embedding of the two-torus in the unit cotangent bundle of the three-sphere is given as
an injective map with injective differentials.  The torus is compact, so such a map is a smooth
embedding in the sense of Mathlib: a homeomorphism onto its image and an immersion.

## Main results

* `Checks.LegendrianTorus.isLegendrianEmbedding_iff`: the Legendrian embeddings are the smooth
  embeddings of the torus with values in the unit cotangent bundle whose image is tangent to the
  contact structure.
-/

open Manifold Knot
open scoped ContDiff RealInnerProductSpace

namespace Checks.LegendrianTorus

/-- **Legendrian embeddings are smooth embeddings**: of the torus, with orthonormal pairs as values
and with tangent planes on which the form `p dq` vanishes. -/
theorem isLegendrianEmbedding_iff
    {φ : Circle × Circle → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} :
    IsLegendrianEmbedding φ ↔
      IsSmoothEmbedding ((𝓡 1).prod (𝓡 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ∞ φ ∧
      (∀ x, ‖(φ x).1‖ = 1 ∧ ‖(φ x).2‖ = 1 ∧ ⟪(φ x).1, (φ x).2⟫ = 0) ∧
      ∀ x v, ⟪(φ x).2,
        (show EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) from
          mfderiv ((𝓡 1).prod (𝓡 1))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) φ x v).1⟫ = 0 := by
  have h : IsSmoothEmbedding ((𝓡 1).prod (𝓡 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ∞ φ ↔
        ContMDiff ((𝓡 1).prod (𝓡 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ∞ φ ∧ Function.Injective φ ∧
        ∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) φ x) := by
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle) :=
      inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1))) (Circle × Circle))
    have e := modelWithCornersSelf_prod (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 1))
      (F := EuclideanSpace ℝ (Fin 1))
    have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ∞
        (Circle × Circle) := by
      rw [e]
      exact inferInstanceAs (IsManifold ((𝓡 1).prod (𝓡 1)) ∞ (Circle × Circle))
    have h := isSmoothEmbedding_iff_injective_mfderiv
      (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (E'' := EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (n := ∞) (by simp) (f := φ)
    rwa [e] at h
  rw [h]
  unfold IsLegendrianEmbedding
  tauto

end Checks.LegendrianTorus
