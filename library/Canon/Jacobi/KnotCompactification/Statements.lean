/-
The compactification theorem for configurations on a knot: statement.
-/
import Canon.Jacobi.KnotCompactification
import Canon.Knot.Basic
import Canon.Manifold.DifferentialForm
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Compactified configuration spaces of knots: statement

* `Jacobi.exists_manifoldWithCorners_knotCompactification`: the compactification is a manifold
  with corners to which the Gauss maps and the form of a diagram extend, so that the integral
  converges absolutely.
-/

open MeasureTheory
open scoped Manifold ContDiff

namespace Jacobi

/-- **Convergence of configuration space integrals** (Bott–Taubes, after Poirier).  Let `K` be a
smooth knot and `D` a diagram with `t` internal and `s` external vertices and no edge from a
vertex to itself.  The compactification `C̄_D(K)` is compact, contains `C_D(K)`, and is a smooth
manifold with corners of dimension `3t + s`, smoothly immersed by its inclusion, whose interior is
`C_D(K)`.  Each Gauss map extends smoothly to it, so does the product `ω_D` of the pulled-back
area forms, and `ω_D` is absolutely integrable on `C_D(K)`.

Catalogue: qt-thm-w-botttaubes-convergence-of-configuration-space-in-2
Convention: a Gauss map is given by the half-edge it starts from; `ω_D` is read on the coordinate vectors, which stand for the half-edges, in any numbering, so up to one constant sign; integrability is for Lebesgue measure in the parameters.
First proved or stated (we believe): Bott–Taubes (1994), On the self-linking of knots. -/
theorem exists_manifoldWithCorners_knotCompactification
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {t s : ℕ}
    (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree) :
    IsCompact (knotCompactification t s (K 0)) ∧
    Set.InjOn (knotBlowupMap (K 0))
      (knotTupleDomain (K 0) : Set ((Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)))) ∧
    (∃ (_ : ChartedSpace (EuclideanQuadrant (t * 3 + s)) (knotCompactification t s (K 0)))
        (_ : IsManifold (modelWithCornersEuclideanQuadrant (t * 3 + s)) ∞
          (knotCompactification t s (K 0))),
      (ContMDiff (modelWithCornersEuclideanQuadrant (t * 3 + s))
          𝓘(ℝ, (Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)) ×
            (Finset (Option (Fin t ⊕ Fin s)) →
              Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)))
          ∞ (Subtype.val (p := (· ∈ knotCompactification t s (K 0)))) ∧
        ∀ z : knotCompactification t s (K 0), Function.Injective
          (mfderiv (modelWithCornersEuclideanQuadrant (t * 3 + s))
            𝓘(ℝ, (Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)) ×
              (Finset (Option (Fin t ⊕ Fin s)) →
                Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)))
            (Subtype.val (p := (· ∈ knotCompactification t s (K 0)))) z)) ∧
      (∀ z : knotCompactification t s (K 0),
        (modelWithCornersEuclideanQuadrant (t * 3 + s)).IsInteriorPoint z ↔
          (z : (Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)) ×
            (Finset (Option (Fin t ⊕ Fin s)) →
              Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4))) ∈
            knotBlowupMap (K 0) '' knotTupleDomain (K 0)) ∧
      (∀ h : (Fin t × Fin 3) ⊕ Fin s,
        ∃ F : knotCompactification t s (K 0) →
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ContMDiff (modelWithCornersEuclideanQuadrant (t * 3 + s)) (𝓡 2) ∞ F ∧
          ∀ c ∈ (knotTupleDomain (K 0) :
              Set ((Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)))),
            ∀ z : knotCompactification t s (K 0), z.1 = knotBlowupMap (K 0) c →
              (F z : EuclideanSpace ℝ (Fin 3)) = knotGaussMap D (K 0) h c) ∧
      ∀ T : Finset ((Fin t × Fin 3) ⊕ Fin s), D.IsEdgeDirection T →
        ∃ Ω : (z : knotCompactification t s (K 0)) →
            TangentSpace (modelWithCornersEuclideanQuadrant (t * 3 + s)) z
              [⋀^Fin (t * 3 + s)]→L[ℝ] ℝ,
          Manifold.IsSmoothForm (modelWithCornersEuclideanQuadrant (t * 3 + s)) Ω ∧
          ∀ (e : Fin (t * 3 + s) ≃ (Fin t × Fin 3) ⊕ Fin s),
          ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
          ∀ ι : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)) →
              knotCompactification t s (K 0),
            (∀ c, Function.Injective (Sum.elim c.2 fun l => K 0 (c.1 l)) →
              (ι c).1 = knotBlowupMap (K 0) c) →
            ∀ c, Function.Injective (Sum.elim c.2 fun l => K 0 (c.1 l)) →
              Ω (ι c) (fun j => mfderiv 𝓘(ℝ, (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)))
                  (modelWithCornersEuclideanQuadrant (t * 3 + s)) ι c
                  (Sum.elim (fun a : Fin t × Fin 3 =>
                      ((0, Pi.single a.1 (EuclideanSpace.single a.2 1)) :
                        (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))))
                    (fun l => (Pi.single l 1, 0)) (e j))) =
                ε * D.knotConfigurationDensity T (K 0) c) ∧
    ∀ T : Finset ((Fin t × Fin 3) ⊕ Fin s), D.IsEdgeDirection T →
      IntegrableOn (D.knotConfigurationDensity T (K 0)) (knotTupleDomain (K 0)) :=
  sorry

end Jacobi
