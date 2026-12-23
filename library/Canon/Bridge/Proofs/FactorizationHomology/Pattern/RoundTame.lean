/-
Round discs of the surface of a gluing pattern as tame planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.PatternModel
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.CollarJoining

/-!
# Round discs as tame planes

The planes of round discs in the surface of a gluing pattern depend tamely on the discs, so round
discs map to tame planes, and the inclusion of round discs into all discs factors through them.

## Main definitions

* `FactorizationHomology.Bridge.roundTame`: the map of systems.

## Main results

* `FactorizationHomology.Bridge.roundTame_comp_smoothPatternMap`: the factorisation.
-/

open Set CategoryTheory Topology

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op DiscSystem

variable {n r : ℕ} (P : Surface.GluingPattern n)

instance : BoundarylessManifold (GluingPattern.markedInterval.surface.{u} P).corners
    (GluingPattern.markedInterval.surface.{u} P) :=
  haveI : (GluingPattern.markedInterval.surface.{u} P).corners.Boundaryless :=
    ModelDisk.boundaryless_orthantCorners_empty
  inferInstance

/-- The derivative of a drawing is invertible. -/
theorem isUnit_fderiv_drawing
    (f : Surface.plane.{u} false ⟶ GluingPattern.markedInterval.surface.{u} P) (v : ℂ) :
    IsUnit (fderiv ℝ (drawing P f) v) :=
  ContinuousLinearMap.isUnit_iff_bijective.2 <|
    (LinearMap.equivOfDetNeZero _ (det_fderiv_drawing_pos P f v).ne').bijective

/-- The round discs form a tame family. -/
theorem isTamePlanes_roundPlanes : IsTamePlanes P fun y => roundPlanes.{u} P (r := r) y := by
  refine ⟨continuous_roundPlanes P, fun i => ?_⟩
  have hs : ∀ q : RoundDiscs (ofPattern P).orientation (planeDevelop P) r × ℂ,
      fderiv ℝ (drawing P ((roundPlanes.{u} P q.1).1 i)) q.2 =
        q.1.factor i • fderiv ℝ (squeeze 1) q.2 := fun q => by
    rw [show drawing P ((roundPlanes.{u} P q.1).1 i) = fun v =>
        planeDevelop P (q.1.1.centres i) + q.1.factor i * squeeze 1 v from
          funext (drawing_roundPlanes P q.1 i), fderiv_const_add]
    exact fderiv_const_mul (isPlaneEmbedding_squeeze_one.differentiable q.2) _
  exact (((RoundDiscs.continuous_factor i).comp continuous_fst).smul
    ((isPlaneEmbedding_squeeze_one.contDiff.continuous_fderiv (by simp)).comp
      continuous_snd)).congr fun q => (hs q).symm

theorem discSystemMap_ext {S : DiscSystem} {T : DiscSystem} {φ ψ : Map S T}
    (h : ∀ r y, φ.toMap r y = ψ.toMap r y) : φ = ψ := by
  rcases φ with ⟨f, _⟩
  rcases ψ with ⟨g, _⟩
  obtain rfl : f = g := funext fun r => ContinuousMap.ext (h r)
  rfl

/-- Drawing is drawing in another embedded plane after reading there. -/
theorem drawing_eventuallyEq
    {χ f : Surface.plane.{u} false ⟶ GluingPattern.markedInterval.surface.{u} P}
    {v : ℂ} (hv : embeddedPlane f v ∈ range (embeddedPlane χ)) :
    drawing P f =ᶠ[𝓝 v] drawing P χ ∘ planeRead χ f := by
  filter_upwards [(isOpen_preimage_range χ f).mem_nhds hv] with y hy
  rw [Function.comp_apply, drawing_apply, drawing_apply]
  exact congrArg (fun m => planeDevelop P ((surfaceHomeomorph.{u} P).symm m))
    (embeddedPlane_planeRead hy).symm

/-- The derivative of reading in an embedded plane, from the two drawings. -/
theorem fderiv_planeRead_eq_inverse_mul
    {χ f : Surface.plane.{u} false ⟶ GluingPattern.markedInterval.surface.{u} P} {v : ℂ}
    (hv : embeddedPlane f v ∈ range (embeddedPlane χ)) :
    fderiv ℝ (planeRead χ f) v = Ring.inverse (fderiv ℝ (drawing P χ) (planeRead χ f v)) *
      fderiv ℝ (drawing P f) v := by
  have hd : DifferentiableAt ℝ (planeRead χ f) v :=
    (mdifferentiableAt_planeRead hv).differentiableAt
  rw [(drawing_eventuallyEq P hv).fderiv_eq,
    fderiv_comp v ((contDiff_drawing P χ).differentiable (by simp) _) hd,
    ← ContinuousLinearMap.mul_def, ← mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_fderiv_drawing P χ _), one_mul]

/-- A tame family of planes in the surface of a gluing pattern is continuous in the tame planes. -/
theorem continuous_tamePlanes_mk {T : Type*} [TopologicalSpace T]
    {g : T → PlanesInto (GluingPattern.markedInterval.surface.{u} P) r} (hg : IsTamePlanes P g) :
    Continuous fun t => (⟨g t⟩ : TamePlanes (GluingPattern.markedInterval.surface.{u} P) r) := by
  refine TamePlanes.continuous_iff.2 ⟨hg.continuous, fun χ i => ?_⟩
  have hread : ContinuousOn (fun q : T × ℂ => planeRead χ ((g q.1).1 i) q.2)
      {q | embeddedPlane ((g q.1).1 i) q.2 ∈ range (embeddedPlane χ)} :=
    TamePlanes.continuousOn_planeRead hg.continuous χ i
  have hχ : Continuous fun z => fderiv ℝ (drawing P χ) z :=
    (contDiff_drawing P χ).continuous_fderiv (by simp)
  refine ContinuousOn.congr ?_ fun q hq => fderiv_planeRead_eq_inverse_mul P hq
  refine ContinuousOn.mul (fun q hq => ?_) (hg.continuous_fderiv i).continuousOn
  obtain ⟨u, hu⟩ := isUnit_fderiv_drawing P χ (planeRead χ ((g q.1).1 i) q.2)
  exact (hu ▸ NormedRing.inverse_continuousAt u : ContinuousAt Ring.inverse
    (fderiv ℝ (drawing P χ) (planeRead χ ((g q.1).1 i) q.2))).comp_continuousWithinAt
      (f := fun q : T × ℂ => fderiv ℝ (drawing P χ) (planeRead χ ((g q.1).1 i) q.2))
      ((hχ.comp_continuousOn hread) q hq)

/-- Round discs as tame planes. -/
def roundTame : Map (round (ofPattern P).orientation (planeDevelop P))
    (smooth (GluingPattern.markedInterval.surface.{u} P)) where
  toMap _ := ⟨fun y => ⟨roundPlanes.{u} P y⟩,
    continuous_tamePlanes_mk P (isTamePlanes_roundPlanes P)⟩
  toMap_pre c y := TamePlanes.ext (precomp_roundPlanes P c y)

/-- Round discs taken as tame planes and then as discs are themselves. -/
theorem roundTame_comp_smoothPatternMap :
    (roundTame.{u} P).comp (smoothPatternMap.{u} P) =
      roundMap (ofPattern P).orientation (planeDevelop P) :=
  discSystemMap_ext fun _ y => planesDiscs_roundPlanes P y

end FactorizationHomology.Bridge

end
