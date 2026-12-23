import Canon.Bridge.Proofs.Export.Waldhausen.ZeroSurgeryNorm
import Canon.Export.Waldhausen.ThurstonComplexityBound.Statements

/-!
# A lower bound for the Thurston complexity in the zero surgery: proof
-/

open Metric
open scoped Manifold

namespace Export

/-- Proof of `Export.le_of_hasThurstonComplexity`.

Route: a surgery in any universe is homeomorphic to a zero surgery of the other part of the library by
`Manifold3.IsDehnSurgery.exists_homeomorph_isZeroSurgery`; classes and complexity carry over by
`AlgebraicTopology.IsSurfaceClass.representedBySurface`; the bound of the complexity by the genus
of a non-separating component is `Canon.IsZeroSurgery.le_of_hasThurstonComplexity`. Departure: the
genus bound on non-separating surfaces that the text assumes is Gabai's theorem, proved in the
other part of the library as `Canon.exists_seifertGenus_le_of_nonseparating_surface_proved`, and is used in
that proved form. -/
theorem le_of_hasThurstonComplexity_proved.{u}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (hT : T.IsZeroFramed) (N : Type u) [TopologicalSpace N]
    (hN : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) N)
    {S : Set N} (hS : TopManifold.IsProperSubmanifold 3 2 S)
    {α : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of N)}
    (hSα : AlgebraicTopology.IsSurfaceClass S α) (hα : α ≠ 0)
    {c : ℕ} (hc : Surface.HasChiMinus S c) :
    max 0 (2 * (Knot.seifertGenus K : ℤ) - 2) ≤ (c : ℤ) :=
  genus_bound_of_hasChiMinus_zeroSurgery hT hN hS hSα hα hc

end Export
