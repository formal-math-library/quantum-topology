import Canon.FurtherTheorems.HyperkahlerWeights

/-!
# The Rozansky–Witten weights of a hyper-Kähler manifold are Atiyah class weights

On a compact hyper-Kähler manifold the curvature of the metric represents the Atiyah class of the
tangent bundle, so the classes that Rozansky and Witten attach to trivalent diagrams are those
made from the Atiyah class and the holomorphic symplectic form alone.
-/

open Bundle Manifold RozanskyWitten
open scoped Manifold ContDiff DirectSum

namespace FurtherTheorems.HyperkahlerWeights

/-- **Agreement of the weights** (Kapranov). Let `X` be a compact complex manifold of dimension
`2n` with a hyper-Kähler metric `g`, and `σ` its holomorphic symplectic form. The part of type
`(1, 1)` of the curvature of `g`, with its vector index lowered by `σ`, is a totally symmetric
tensor `R` that represents the Atiyah class. For every closed trivalent diagram with cyclic orders
at its `2k` vertices the form made of the curvature and the form made of any representative `Φ` of
the Atiyah class, both contracted along the edges with `σ⁻¹`, have one class in `H^{0,2k}(X)`,
whatever orderings are used. So the weight system of Rozansky and Witten is the weight system of
the Atiyah class, of which there is exactly one.

Catalogue: qt-thm-w-part-rozansky-witten-invariants-1

See more: kapranov-rozansky-witten-invariants p.28 -/
theorem curvatureWeights_eq_atiyahWeights (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℂ (Fin (2 * n))) X]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin (2 * n))) ω X]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ (Fin (2 * n))) ∞
      (EuclideanSpace ℂ (Fin (2 * n)))
      fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin (2 * n))) x)
    (J : X → EuclideanSpace ℂ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℂ (Fin (2 * n)))
    (σ : (x : X) → TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin (2 * n))) x [⋀^Fin 2]→L[ℂ] ℂ)
    (h : IsHyperkahler g J σ) :
    IsHolomorphicSymplecticForm σ ∧
    (∃ R, IsCurvatureForm g σ R ∧ IsThetaRepresentative σ R ∧
      (∀ x u a, ∀ p : Equiv.Perm (Fin 3), R x u (a ∘ p) = R x u a) ∧
      ∀ (k : ℕ) (D : Jacobi.Diagram (Fin (2 * k)) Empty), Nonempty (Choices D) ∧
        ∃ a, ∀ c : Choices D, DolbeaultCohomology.IsClassOf (weightForm σ R D c) a ∧
          ∀ Φ, IsThetaRepresentative σ Φ → DolbeaultCohomology.IsClassOf (weightForm σ Φ D c) a) ∧
    (∃! W, IsWeightSystem σ W) ∧ ∀ W, IsWeightSystem σ W ↔ IsCurvatureWeightSystem g σ W :=
  sorry

end FurtherTheorems.HyperkahlerWeights
