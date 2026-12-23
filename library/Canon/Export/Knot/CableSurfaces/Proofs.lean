/-
The proof of the theorem on the essential surfaces of a cable over a non-trivial companion.
-/
import Canon.Bridge.Proofs.Export.Knot.CableSurfaces
import Canon.Bridge.Proofs.Export.Knot.InjectiveJonesSurface
import Canon.Export.Knot.CableSurfaces.Statements

/-!
# Surfaces of cables: proof

## Main results

* `Export.isPi1Injective_and_surfaces_of_isCable_proved`
-/

open scoped Manifold

namespace Export

/-- The torus and the surfaces of a cable of a knot with injective boundary torus.

Route: `Canon.CableSurface.isPi1Injective_and_surfaces`, carried over by
`isPi1Injective_boundary_exterior_cable`, `hasJonesSurface_cable_annulus` and
`hasJonesSurface_cable_of_integral`; the surfaces so obtained are made injective on fundamental
groups by `exists_pi1Injective_of_hasJonesSurface`, where a one-sided surface is replaced by its
double, of the same slope and ratio. -/
theorem isPi1Injective_and_surfaces_of_isCable_proved {p q : ℤ}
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
            eulerSlopeRatio ↥S 1 = (q : ℚ) * x - ((q : ℚ) - 1) * |(p : ℚ) - q * a| := by
  have hq1 : 1 < |q| := by
    rw [abs_of_nonneg (by omega)]
    omega
  refine ⟨isPi1Injective_boundary_exterior_cable hC hq1
    (not_isotopicB_unknot_of_isPi1Injective T hT), ?_, fun a x ha => ?_⟩
  · have h := hasJonesSurface_cable_annulus hC hq1 hT
    rw [← Int.cast_mul] at h
    obtain ⟨T', S, hS, h'⟩ := exists_pi1Injective_of_hasJonesSurface h
    rw [Rat.num_intCast, Rat.den_intCast, Nat.cast_one] at hS
    rw [Rat.den_intCast, Nat.cast_one] at h'
    exact ⟨T', S, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS, h'⟩
  · rintro ⟨T₀, S, -, -, hS, -, hsph, hx⟩
    have hK : Knot.HasJonesSurface K a x :=
      ⟨T₀, S, hS.2.2.2.2.1, hS.2.2.2.2.2.1, by simpa using hS, hsph, by simpa using hx⟩
    have h := hasJonesSurface_cable_of_integral hC hq hT ha hK
    rw [← Int.cast_pow, ← Int.cast_mul] at h
    obtain ⟨T', S, hS, h'⟩ := exists_pi1Injective_of_hasJonesSurface h
    rw [Rat.num_intCast, Rat.den_intCast, Nat.cast_one] at hS
    rw [Rat.den_intCast, Nat.cast_one] at h'
    exact ⟨T', S, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS, h'⟩

end Export
