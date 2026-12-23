/-
The essential surfaces of a cable of a knot with injective boundary torus.
-/
import Canon.Bridge.Proofs.Export.Knot.CableTorus
import Canon.Bridge.Proofs.Slope.CableAnnulus

/-!
# Surfaces of cables

For a cable winding at least twice, the annulus and the surfaces glued from those of the companion,
as Jones surfaces.

## Main results

* `Export.hasJonesSurface_cable_annulus`
* `Export.hasJonesSurface_cable_of_integral`
-/

noncomputable section

open scoped Manifold

namespace Export

variable {K C : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p q : ℤ}

/-- If some tube of the companion has a π₁-injective boundary torus, the exterior of the cable has
an essential surface of slope `p q` and ratio `0`, the cabling annulus. -/
theorem hasJonesSurface_cable_annulus (hC : Knot.IsCable p q K C) (hq : 1 < |q|)
    {T : Knot.Tube K} (hT : Manifold3.IsPi1Injective (TopManifold.boundary 3 ↥T.exterior)) :
    Knot.HasJonesSurface C ((p : ℚ) * q) 0 :=
  hC.hasJonesSurface_annulus hq (not_isotopicB_unknot_of_isPi1Injective T hT)

/-- A surface of integral slope `a` with `p - q a ≠ 0` of the companion gives one of slope
`q² a` of a cable winding `q ≥ 2` times. -/
theorem hasJonesSurface_cable_of_integral (hC : Knot.IsCable p q K C) (hq : 2 ≤ q)
    {T : Knot.Tube K} (hT : Manifold3.IsPi1Injective (TopManifold.boundary 3 ↥T.exterior))
    {a : ℤ} (ha : p - q * a ≠ 0) {x : ℚ} (h : Knot.HasJonesSurface K a x) :
    Knot.HasJonesSurface C ((q : ℚ) ^ 2 * a)
      ((q : ℚ) * x - ((q : ℚ) - 1) * |(p : ℚ) - q * a|) := by
  have hq1 : 1 < |q| := by
    rw [abs_of_nonneg (by omega)]
    omega
  have hne : (p : ℚ) / q ≠ (a : ℚ) := fun e => ha <| by
    rw [div_eq_iff (by exact_mod_cast (show q ≠ 0 by omega))] at e
    have e' : p = a * q := by exact_mod_cast e
    linarith
  have h1 := hC.hasJonesSurface_of_ne hq1 (not_isotopicB_unknot_of_isPi1Injective T hT) hne h
  rwa [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ q by omega) : (0 : ℚ) ≤ q)] at h1

end Export
