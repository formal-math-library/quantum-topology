import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Bridge.Proofs.Knot.SlopeCurve
import Canon.Bridge.Proofs.Manifold3.EssentialSurface
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold3.EssentialSurfaceImage
import Canon.Other.Proofs.Knot.BoundarySlope
import Canon.Slope.BoundarySlope

/-!
# Boundary slopes from those of the other part of the library

An essential surface of boundary slope `p / q` in the exterior of a preferred tame tube of a knot,
boundary π₁-injective, is carried onto an essential surface of the exterior of a zero-framed
orientation preserving `Knot.Tube` whose boundary circles have slope `p / q` there.

## Main results

* `Knot.isBoundarySlope_of_hasBoundarySlope`: the slope of the surface is a boundary slope.
* `Knot.isBoundarySlope_of_ofRat`: the same for a slope given by a rational number.
-/

noncomputable section

open Set Metric OnePoint
open scoped Manifold

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {τ : Canon.SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {hτ : Canon.IsTube τ}
  {S : Set (Canon.knotExterior τ)}

/-- A boundary π₁-injective surface of boundary slope `p / q` on a preferred tube makes every
ratio `a / b` equal to `p / q` a boundary slope of the knot. -/
theorem isBoundarySlope_of_hasBoundarySlope (ho : Canon.IsOrientationPreservingTube τ)
    (hF : Canon.IsSeifertFramed τ) (hK : Canon.tubeCore τ = K.carrier) {p q : ℤ}
    {hpq : IsCoprime p q} (h : Canon.HasBoundarySlope hτ S (Canon.Slope.ofCoprime p q hpq))
    (hb : Canon.IsBoundaryPi1Injective S) {a b : ℤ} (hab : a * q = b * p) (h0 : a ≠ 0 ∨ b ≠ 0) :
    IsBoundarySlope (Manifold.sphereOrientation 3) K a b := by
  obtain ⟨T, hT0, hT, s, e, hs, he⟩ := Tube.exists_exteriorHomeomorph_preferred hτ ho hF hK
  have hM : TopManifold.IsTopologicalManifold 3 ↥T.exterior := T.isTopologicalManifold_exterior
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact
  have : CompactSpace (Canon.knotExterior τ) := e.symm.compactSpace
  have hess : Manifold3.IsEssentialSurface S :=
    Manifold3.IsEssentialSurface.of_other (hM.of_homeomorph e.symm) h.isEssentialSurface hb
      h.isLocallyFlat
  refine ⟨h0, p, q, hpq, hab, T, e '' S, hess.image e, hT0, hT, (hess.image e).1, ?_⟩
  exact T.hasSlopeCurves_image hτ hs e he h.meets_torus h.isRepresentedBy

/-- A boundary π₁-injective surface whose slope on a preferred tube is the rational number `r`
makes every ratio `a / b` equal to `r` a boundary slope of the knot. -/
theorem isBoundarySlope_of_ofRat (ho : Canon.IsOrientationPreservingTube τ)
    (hF : Canon.IsSeifertFramed τ) (hK : Canon.tubeCore τ = K.carrier) {r : ℚ}
    (h : Canon.HasBoundarySlope hτ S (Canon.Slope.ofRat (r : OnePoint ℚ)))
    (hb : Canon.IsBoundaryPi1Injective S) {a b : ℤ} (hb0 : b ≠ 0) (hr : (a : ℚ) / b = r) :
    IsBoundarySlope (Manifold.sphereOrientation 3) K a b := by
  refine isBoundarySlope_of_hasBoundarySlope (hpq := Rat.isCoprime_num_den r) ho hF hK h hb ?_
    (Or.inr hb0)
  have : (a : ℚ) * r.den = b * r.num := by
    rw [← r.mul_den_eq_num, ← hr]
    field_simp
  exact_mod_cast this

end Knot
