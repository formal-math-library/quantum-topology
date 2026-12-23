import Canon.Knot.Cable
import Canon.Manifold3.Incompressible
import Canon.Topology.ThreeManifold.EssentialSurface.SlopeRatio

/-!
# Essential surfaces of a cable over a non-trivial companion
-/

open scoped Manifold

namespace Export

/-- Let `C` be a `(p, q)`-cable, `q ≥ 2`, of a knot `K` whose boundary torus is π₁-injective in
the exterior.  The boundary torus of `C` is π₁-injective, the exterior of `C` has a π₁-injective
surface of slope `pq` with `χ/|∂| = 0`, and from one of `K` of integral slope `a` with
`χ/|∂| = x`, where `p ≠ q a`, one of `C` of slope `q² a` with
`χ/|∂| = q x - (q - 1) |p - q a|`.
Each slope is read on a zero-framed tube of the knot that preserves the orientation of the
sphere, so against the standard meridian and longitude.

Catalogue: qt-thm-w-export-ispi1injective-and-surfaces
Convention: a properly embedded π₁-injective surface is also essential, boundary-incompressible and without 2-sphere components (else a boundary-parallel annulus makes the slope arbitrary); slopes are read on the zero-framed orientation-preserving tube; coprimality of p, q is part of being a cable. -/
theorem isPi1Injective_and_surfaces_of_isCable {p q : ℤ}
    (K C : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hC : Knot.IsCable p q K C) (hq : 2 ≤ q) (T : Knot.Tube K)
    (hT : Manifold3.IsPi1Injective (TopManifold.boundary 3 ↥T.exterior)) :
    (∀ T' : Knot.Tube C, Manifold3.IsPi1Injective (TopManifold.boundary 3 ↥T'.exterior)) ∧
      (∃ (T' : Knot.Tube C) (S : Set ↥T'.exterior),
        T'.IsZeroFramed ∧ T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        IsEssentialSurfaceOfSlope T' S (p * q) 1 ∧ Manifold3.IsPi1Injective S ∧
          (∀ y : ↥S, IsEmpty (↥(connectedComponent y) ≃ₜ
            ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
          eulerSlopeRatio ↥S 1 = 0) ∧
      ∀ (a : ℤ) (x : ℚ), p - q * a ≠ 0 →
        (∃ (T₀ : Knot.Tube K) (S : Set ↥T₀.exterior),
          T₀.IsZeroFramed ∧ T₀.PreservesOrientation (Manifold.sphereOrientation 3) ∧
          IsEssentialSurfaceOfSlope T₀ S a 1 ∧ Manifold3.IsPi1Injective S ∧
            (∀ y : ↥S, IsEmpty (↥(connectedComponent y) ≃ₜ
              ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
            eulerSlopeRatio ↥S 1 = x) →
        ∃ (T' : Knot.Tube C) (S : Set ↥T'.exterior),
          T'.IsZeroFramed ∧ T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
          IsEssentialSurfaceOfSlope T' S (q ^ 2 * a) 1 ∧ Manifold3.IsPi1Injective S ∧
            (∀ y : ↥S, IsEmpty (↥(connectedComponent y) ≃ₜ
              ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
            eulerSlopeRatio ↥S 1 = (q : ℚ) * x - ((q : ℚ) - 1) * |(p : ℚ) - q * a| := sorry

end Export
