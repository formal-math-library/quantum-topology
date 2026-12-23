/-
The legs of a turned crossing on the screen, moved near its centre.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingLegs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingStagger
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.ViewedTwist

/-!
# A moved leg of a crossing

A leg of a turned crossing is read on the screen and moved by a map of space.  Its place across is
counted from the centre and its level is the time less the stagger.  Where the map makes the screen
affine these are the coordinates of the pole; on a straight part of the leg they change with the
differential of the moved screen.

## Main definitions

* `FurtherProofs.Orbifold.crossingPath`: the moved leg.
* `FurtherProofs.Orbifold.crossingAcross`, `crossingLevel`: its place and level.

## Main results

* `FurtherProofs.Orbifold.crossingPath_of_affine`: the coordinates of the pole.
* `FurtherProofs.Orbifold.hasDerivAt_crossingPath`: the velocity.
* `FurtherProofs.Orbifold.crossingRay_side`: a straight side runs out on the unmoved screen.
-/

open Set Filter Function Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos)
open DefectTQFT.DualModel (leg)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ} (x : RegionIndex g) (G R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : ℝ) (j : Fin 4)

/-- The screen of a triangle on its turned tetrahedron, moved by `G`. -/
def crossingMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  G (screenPoint x id (layerScreen (regionAbove x) (R p)))

/-- A leg on it. -/
def crossingPath (t : ℝ) : ℝ × ℝ × ℝ :=
  crossingMap x G R (leg j t)

/-- The place of a point of a leg across from the centre. -/
def crossingAcross (t : ℝ) : ℝ :=
  (crossingPath x G R j t).2.1 - rayPlace (.inl x)

/-- The time of a point of a leg less the stagger. -/
def crossingLevel (t : ℝ) : ℝ :=
  (crossingPath x G R j t).2.2 - staggerSlope x K * crossingAcross x G R j t

/-- The screen of the pole from the screen of the layer. -/
theorem poleScreen_eq_layerScreen (p : ℝ × ℝ × ℝ) :
    poleScreen (regionAbove x) x.isLeft K p = ((layerScreen (regionAbove x) p).2.1,
      (layerScreen (regionAbove x) p).2.2 -
        outward x.isLeft * K * (layerScreen (regionAbove x) p).2.1) :=
  rfl

/-- A straight direction is no longer than one on the screen. -/
theorem norm_layerScreen_rayDir (b : Bool) : ‖layerScreen b (rayDir j)‖ ≤ 1 := by
  cases b <;> fin_cases j <;>
    norm_num [layerScreen_apply, rayDir, DualModel.isUpper, DualModel.side, outward,
      Prod.norm_def]

/-- The layer screen is bounded. -/
theorem norm_layerScreen_le (b : Bool) (p : ℝ × ℝ × ℝ) : ‖layerScreen b p‖ ≤ 2 * ‖p‖ := by
  obtain ⟨h₁, h₂, h₃⟩ := abs_layerScreen_le b p
  exact norm_prod_le_iff.2 ⟨h₁, norm_prod_le_iff.2 ⟨h₂, h₃⟩⟩

variable {x G R K j}

/-- **The velocity of a moved leg.** -/
theorem hasDerivAt_crossingPath (hR : ContDiff ℝ ∞ R) {t : ℝ}
    (hF : DifferentiableAt ℝ (fun p => G (screenPoint x id p))
      (layerScreen (regionAbove x) (R (leg j t)))) :
    HasDerivAt (crossingPath x G R j)
      (fderiv ℝ (fun p => G (screenPoint x id p)) (layerScreen (regionAbove x) (R (leg j t)))
        (layerScreen (regionAbove x) (fderiv ℝ R (leg j t) (deriv (leg j) t)))) t ∧
    ∀ v, fderiv ℝ (crossingMap x G R) (leg j t) v =
      fderiv ℝ (fun p => G (screenPoint x id p)) (layerScreen (regionAbove x) (R (leg j t)))
        (layerScreen (regionAbove x) (fderiv ℝ R (leg j t) v)) := by
  have h : HasFDerivAt (crossingMap x G R) _ (leg j t) :=
    hF.hasFDerivAt.comp (f := fun p => layerScreen (regionAbove x) (R p)) (leg j t)
      ((layerScreen (regionAbove x)).toContinuousLinearMap.hasFDerivAt.comp (leg j t)
        ((hR.differentiable (by simp)) _).hasFDerivAt)
  refine ⟨h.comp_hasDerivAt t ((DualModel.contDiff_leg j).differentiable (by simp) t).hasDerivAt,
    fun v => by rw [h.fderiv]; rfl⟩

/-- The velocities across and of the level. -/
theorem hasDerivAt_crossingLevel {t : ℝ} {v : ℝ × ℝ × ℝ}
    (h : HasDerivAt (crossingPath x G R j) v t) :
    HasDerivAt (crossingAcross x G R j) v.2.1 t ∧
      HasDerivAt (crossingLevel x G R K j) (v.2.2 - staggerSlope x K * v.2.1) t := by
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  have hu : HasDerivAt (crossingAcross x G R j) v.2.1 t :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h₂).sub_const _)
  exact ⟨hu, ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h₂).sub
    (hu.const_mul (staggerSlope x K))⟩

variable (x) in
/-- The affine screen in the coordinates of the pole. -/
theorem crossingLinear_pole (p : ℝ × ℝ × ℝ) :
    (crossingLinear x (layerScreen (regionAbove x) p)).2.1 =
        raySlope x * (poleScreen (regionAbove x) x.isLeft K p).1 ∧
      (crossingLinear x (layerScreen (regionAbove x) p)).2.2 -
          staggerSlope x K * (crossingLinear x (layerScreen (regionAbove x) p)).2.1 =
        (poleScreen (regionAbove x) x.isLeft K p).2 := by
  simp only [crossingLinear_apply, poleScreen_eq_layerScreen, staggerSlope_mul, and_self]

/-- **Where the moved screen is affine a leg has the coordinates of the pole.** -/
theorem crossingPath_of_affine (hR : ContDiff ℝ ∞ R) {ρ : ℝ}
    (haff : ∀ q ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) ρ,
      G (screenPoint x id q) = crossingCentre x + crossingLinear x q)
    {t : ℝ} (ht : ‖layerScreen (regionAbove x) (R (leg j t))‖ < ρ) :
    crossingMap x G R =ᶠ[𝓝 (leg j t)]
        (fun p => crossingCentre x + crossingLinear x (layerScreen (regionAbove x) (R p))) ∧
      crossingAcross x G R j =ᶠ[𝓝 t]
        (fun s => raySlope x * (poleScreen (regionAbove x) x.isLeft K (R (leg j s))).1) ∧
      crossingLevel x G R K j =ᶠ[𝓝 t]
        fun s => (poleScreen (regionAbove x) x.isLeft K (R (leg j s))).2 := by
  have hc : Continuous fun p => ‖layerScreen (regionAbove x) (R p)‖ :=
    ((layerScreen (regionAbove x)).continuous.comp hR.continuous).norm
  have hev : crossingMap x G R =ᶠ[𝓝 (leg j t)]
      fun p => crossingCentre x + crossingLinear x (layerScreen (regionAbove x) (R p)) := by
    filter_upwards [(hc.tendsto _).eventually (eventually_lt_nhds ht)] with p hp using
      haff _ (mem_closedBall_zero_iff.2 hp.le)
  refine ⟨hev, ?_, ?_⟩ <;>
    filter_upwards [((DualModel.contDiff_leg j).continuous.tendsto t).eventually hev] with s hs
  · rw [crossingAcross, crossingPath, hs, Prod.snd_add, Prod.fst_add,
      (crossingLinear_pole x (K := K) _).1]
    simp [crossingCentre]
  · rw [crossingLevel, crossingAcross, crossingPath, hs, Prod.snd_add, Prod.fst_add, Prod.snd_add]
    simp only [crossingCentre, zero_add, add_sub_cancel_left]
    exact (crossingLinear_pole x _).2

/-! ### The unmoved screen on a straight part -/

variable (x)

/-- **A straight strand stays at the centre across and a straight side runs out.** -/
theorem crossingRay_side {d : ℝ} (hd : d ∈ Icc (0 : ℝ) (1 / 3)) :
    (∀ j, j = oldLeg x ∨ j = freshLeg x →
      (screenPoint x id (d • layerScreen (regionAbove x) (rayDir j))).2.1 = rayPlace (.inl x) ∧
      (fderiv ℝ (screenPoint x id) (d • layerScreen (regionAbove x) (rayDir j))
        (layerScreen (regionAbove x) (rayDir j))).2.1 = 0) ∧
    ∀ out, 0 < outward out * (fderiv ℝ (screenPoint x id)
      (d • layerScreen (regionAbove x) (rayDir (outLeg x out)))
        (layerScreen (regionAbove x) (rayDir (outLeg x out)))).2.1 := by
  set σ := outward (regionAbove x)
  have key : ∀ j, ∃ D : ℝ,
      0 < outward x.isLeft * D ∧ HasDerivAt (fun e => (screenPoint x id
        (e • layerScreen (regionAbove x) (rayDir j))).2.1)
          (D * (layerScreen (regionAbove x) (rayDir j)).2.1) d ∧
      (fderiv ℝ (screenPoint x id) (d • layerScreen (regionAbove x) (rayDir j))
          (layerScreen (regionAbove x) (rayDir j))).2.1 =
        D * (layerScreen (regionAbove x) (rayDir j)).2.1 := fun j => by
    set v := layerScreen (regionAbove x) (rayDir j) with hv
    obtain ⟨hden, hP, -⟩ := layerScreen_smul_rayDir (regionAbove x) j hd
    simp only [map_smul, ← hv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hden hP
    set den := 1 + σ * (d * v.1)
    have hden0 : 0 < den := by simp only [den, σ]; linarith
    obtain ⟨D₀, hD₀, hpos⟩ := exists_hasDerivAt_layerTilted x
      (r := d * v.2.1 / den) (by
        rw [abs_div, abs_of_pos hden0, div_le_one hden0]
        simp only [den, σ]
        linarith)
    have hS := straightScale_pos (g + 2)
    have hcd : DifferentiableAt ℝ (screenPoint x id) (d • v) :=
      (contDiffAt_screenPoint x (by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linarith)).differentiableAt (by simp)
    suffices hd' : HasDerivAt (fun e => (screenPoint x id (e • v)).2.1)
        (4 / 3 * (straightScale (g + 2)) * D₀ / den ^ 2 * v.2.1) d from
      ⟨_, by
        rw [show outward x.isLeft * (4 / 3 * straightScale (g + 2) * D₀ / den ^ 2) =
          4 / 3 * straightScale (g + 2) / den ^ 2 * (outward x.isLeft * D₀) by ring]
        positivity, hd', (show HasDerivAt (fun e => (screenPoint x id (e • v)).2.1)
          (fderiv ℝ (screenPoint x id) (d • v) v).2.1 d from
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt d
            (hcd.hasFDerivAt.comp_hasDerivAt (f := fun e => e • v) d
              ((hasDerivAt_id' d).smul_const v |>.congr_deriv (one_smul _ _)))).unique hd'⟩
    have hr : HasDerivAt (fun e => e * v.2.1 / (1 + σ * (e * v.1))) (v.2.1 / den ^ 2) d := by
      refine (((hasDerivAt_id d).mul_const v.2.1).div
        ((((hasDerivAt_id d).mul_const v.1).const_mul σ).const_add 1) hden0.ne').congr_deriv ?_
      simp only [id, den]
      ring
    have h := (((hD₀.comp (h := fun e => e * v.2.1 / (1 + σ * (e * v.1))) d hr).sub_const
      (DefectTQFT.SurgeryHQFT.OpenBook.Model.mid (g + 2))).const_mul
        (straightScale (g + 2))).const_mul (4 / 3 : ℝ) |>.add_const (1 / 2)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun e => ?_)).congr_deriv ?_
    · simp only [screenPoint, fanHeight, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, comp_apply, σ]
    · field_simp
  refine ⟨fun j hj => ?_, fun out => ?_⟩
  · obtain ⟨D, -, -, e⟩ := key j
    have hv : (layerScreen (regionAbove x) (rayDir j)).2.1 = 0 := by
      have h := poleScreen_eq_layerScreen x 1 (rayDir j)
      rcases hj with rfl | rfl
      · rw [poleScreen_rayDir_old] at h; exact (congrArg Prod.fst h).symm
      · rw [poleScreen_rayDir_fresh] at h; exact (congrArg Prod.fst h).symm
    refine ⟨?_, by rw [e, hv, mul_zero]⟩
    simp [screenPoint, hv, rayPlace_eq_tilted]
  · obtain ⟨D, hD, -, e⟩ := key (outLeg x out)
    have h := poleScreen_eq_layerScreen x 1 (rayDir (outLeg x out))
    rw [poleScreen_rayDir_out] at h
    rw [e, ← congrArg Prod.fst h]
    have : outward out * outward out = 1 := by cases out <;> simp [outward]
    linear_combination hD - (D * outward x.isLeft) * this

end FurtherProofs.Orbifold

end
