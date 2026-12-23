/-
The closed unit disc and the disc with two holes as bordisms between circles.
-/
import Canon.Bordism.Circle
import Canon.Bordism.DisjointUnion
import Canon.Lemmas.Bordism.Planar
import Canon.Lemmas.PlanarDomain.Elementary

/-!
# The planar disc and the planar pair of pants

Two bordisms carried by round regions of the complex plane, with radial collars:

* `BordismB.planarDisc`: the closed unit disc, from the empty manifold to the circle;
* `BordismB.planarPants`: the closed unit disc with the open discs of radius `1 / 12` about
  `-1 / 4` and `1 / 4` removed, from two circles to one circle.

For each, the inclusion into the plane (`planarDiscVal`, `planarPantsVal`) is injective and
smooth, detects the smoothness of maps into the bordism and preserves orientation; its image and
the collars are computed.  These are the bordisms that prove the existence of `BordismB.disc`
and `BordismB.pants`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-! ### The disc -/

/-- The closed unit disc of the plane as a bordism from the empty manifold to the circle. -/
def planarDisc : BordismB (ClosedOrientedManifold.empty 1) circle :=
  ofPlanarCollar (PlanarDomain.discCollar (ClosedOrientedManifold.empty 1).carrier)
    PlanarDomain.isCompact_discRegion (PlanarDomain.isPlanarCollar_discCollar _)
    (PlanarDomain.cover_discCollar _) (PlanarDomain.preserves_discCollar_inl _ _)
    (PlanarDomain.reverses_discCollar_inr _)

/-- The inclusion of the planar disc into the plane. -/
def planarDiscVal : planarDisc.carrier → ℂ :=
  ofPlanarCollarVal _ _ _ _ _ _

theorem injective_planarDiscVal : Injective planarDiscVal :=
  injective_ofPlanarCollarVal _ _ _ _ _ _

theorem contMDiff_planarDiscVal : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ planarDiscVal :=
  contMDiff_ofPlanarCollarVal _ _ _ _ _ _

theorem contMDiffAt_of_planarDiscVal_comp {EZ HZ : Type} [NormedAddCommGroup EZ]
    [NormedSpace ℝ EZ] [TopologicalSpace HZ] (J : ModelWithCorners ℝ EZ HZ) {Z : Type}
    [TopologicalSpace Z] [ChartedSpace HZ Z] (f : Z → planarDisc.carrier) (z₀ : Z)
    (hf : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (planarDiscVal ∘ f) z₀) : ContMDiffAt J (𝓡∂ 2) ∞ f z₀ :=
  contMDiffAt_of_ofPlanarCollarVal_comp _ _ _ _ _ _ J f z₀ hf

theorem preserves_planarDiscVal :
    planarDisc.orientation.Preserves PlanarDomain.planeOrientation planarDiscVal :=
  preserves_ofPlanarCollarVal _ _ _ _ _ _

/-- The image of the planar disc is the closed unit disc. -/
theorem range_planarDiscVal : range planarDiscVal = Metric.closedBall 0 1 :=
  (range_ofPlanarCollarVal _ _ _ _ _ _).trans PlanarDomain.discRegion_eq

/-- The collar of the planar disc is radial. -/
theorem planarDiscVal_outCollar (p : EuclideanHalfSpace 1 × Circle) :
    planarDiscVal (planarDisc.outCollar p) =
      ((1 - Real.arctan (p.1.1 0) / Real.pi : ℝ) : ℂ) * (p.2 : ℂ) := by
  change PlanarDomain.polar 0 1 (-Manifold.halfLineCoord p.1, p.2) = _
  simp [PlanarDomain.polar, PlanarDomain.kappa, Manifold.halfLineCoord, Real.arctan_neg, neg_div,
    sub_eq_add_neg]

/-! ### The pair of pants -/

/-- The closed unit disc of the plane with the open discs of radius `1 / 12` about `-1 / 4` and
`1 / 4` removed, as a bordism from two circles to one circle. -/
def planarPants : BordismB (circle.sum circle) circle :=
  ofPlanarCollar PlanarDomain.pantsCollar PlanarDomain.isCompact_pantsRegion
    PlanarDomain.isPlanarCollar_pantsCollar PlanarDomain.cover_pantsCollar
    PlanarDomain.preserves_pantsCollar_inl PlanarDomain.reverses_pantsCollar_inr

/-- The inclusion of the planar pair of pants into the plane. -/
def planarPantsVal : planarPants.carrier → ℂ :=
  ofPlanarCollarVal _ _ _ _ _ _

theorem injective_planarPantsVal : Injective planarPantsVal :=
  injective_ofPlanarCollarVal _ _ _ _ _ _

theorem contMDiff_planarPantsVal : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ planarPantsVal :=
  contMDiff_ofPlanarCollarVal _ _ _ _ _ _

theorem contMDiffAt_of_planarPantsVal_comp {EZ HZ : Type} [NormedAddCommGroup EZ]
    [NormedSpace ℝ EZ] [TopologicalSpace HZ] (J : ModelWithCorners ℝ EZ HZ) {Z : Type}
    [TopologicalSpace Z] [ChartedSpace HZ Z] (f : Z → planarPants.carrier) (z₀ : Z)
    (hf : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (planarPantsVal ∘ f) z₀) : ContMDiffAt J (𝓡∂ 2) ∞ f z₀ :=
  contMDiffAt_of_ofPlanarCollarVal_comp _ _ _ _ _ _ J f z₀ hf

theorem preserves_planarPantsVal :
    planarPants.orientation.Preserves PlanarDomain.planeOrientation planarPantsVal :=
  preserves_ofPlanarCollarVal _ _ _ _ _ _

/-- The image of the planar pair of pants is the closed unit disc with two open discs removed. -/
theorem range_planarPantsVal :
    range planarPantsVal = {z | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} := by
  refine (range_ofPlanarCollarVal _ _ _ _ _ _).trans ?_
  ext z
  exact PlanarDomain.mem_pantsRegion

/-- The collar of the first incoming circle of the planar pair of pants is radial about
`-1 / 4`. -/
theorem planarPantsVal_inCollar_inl (p : EuclideanHalfSpace 1 × Circle) :
    planarPantsVal (planarPants.inCollar (p.1, Sum.inl p.2)) =
      -1 / 4 + (((1 + Real.arctan (p.1.1 0) / Real.pi) / 12 : ℝ) : ℂ) * (p.2 : ℂ) := by
  change PlanarDomain.polar (PlanarDomain.pantsCentre 0) (PlanarDomain.pantsRadius 0)
    (Manifold.halfLineCoord p.1, p.2) = _
  simp [PlanarDomain.polar, PlanarDomain.kappa, Manifold.halfLineCoord, PlanarDomain.pantsCentre,
    PlanarDomain.pantsRadius]
  ring

/-- The collar of the second incoming circle of the planar pair of pants is radial about
`1 / 4`. -/
theorem planarPantsVal_inCollar_inr (p : EuclideanHalfSpace 1 × Circle) :
    planarPantsVal (planarPants.inCollar (p.1, Sum.inr p.2)) =
      1 / 4 + (((1 + Real.arctan (p.1.1 0) / Real.pi) / 12 : ℝ) : ℂ) * (p.2 : ℂ) := by
  change PlanarDomain.polar (PlanarDomain.pantsCentre 1) (PlanarDomain.pantsRadius 1)
    (Manifold.halfLineCoord p.1, p.2) = _
  simp [PlanarDomain.polar, PlanarDomain.kappa, Manifold.halfLineCoord, PlanarDomain.pantsCentre,
    PlanarDomain.pantsRadius]
  ring

/-- The collar of the outgoing circle of the planar pair of pants is radial. -/
theorem planarPantsVal_outCollar (p : EuclideanHalfSpace 1 × Circle) :
    planarPantsVal (planarPants.outCollar p) =
      ((1 - Real.arctan (p.1.1 0) / Real.pi : ℝ) : ℂ) * (p.2 : ℂ) := by
  change PlanarDomain.polar 0 1 (-Manifold.halfLineCoord p.1, p.2) = _
  simp [PlanarDomain.polar, PlanarDomain.kappa, Manifold.halfLineCoord, Real.arctan_neg, neg_div,
    sub_eq_add_neg]

end BordismB
