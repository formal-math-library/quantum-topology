/-
The legs of an arch in the window of a site.
-/
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar
import Canon.DGGPR.Proofs.Spanning.Finger.Shift

/-!
# The legs of an arch

Where the arch runs along a leg, its band in the window of a collar is the straight ribbon over
the marked point under this leg, with the colour of the site.

## Main results

* `DGGPR.Finger.exists_leg`: the arch runs along a leg above height `1`.
* `DGGPR.Finger.Site.archBand_leg`: the band of the arch on a leg.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Filter Function Manifold

noncomputable section

universe u

namespace DGGPR.Finger

/-- The parameters of the arch about a leg. -/
def legRange (top : Bool) : Set ℝ :=
  {b | outward top * b ∈ Ioo (13 / 20 : ℝ) (9 / 10)}

theorem isOpen_legRange (top : Bool) : IsOpen (legRange top) :=
  isOpen_Ioo.preimage (continuous_const.mul continuous_id)

/-- The sign of a face has size `1`. -/
theorem abs_outward (top : Bool) : |outward top| = 1 := by
  cases top <;> simp [outward]

/-- The sign of a face squares to `1`. -/
theorem outward_mul_outward (top : Bool) : outward top * outward top = 1 := by
  cases top <;> simp [outward]

/-- About a leg the arch is vertical. -/
theorem arch_of_mem_legRange {top : Bool} {b : ℝ} (hb : b ∈ legRange top) :
    arch b = !₂[0, outward top, rise ((1 + b ^ 2) / 2)] := by
  have h2 : (outward top * b) ^ 2 = b ^ 2 := by
    rw [mul_pow, sq (outward top), outward_mul_outward, one_mul]
  refine arch_eq_leg (abs_outward top) (by linarith [hb.1]) ?_ ?_ <;>
    rw [← h2] <;> nlinarith [hb.1, hb.2]

/-- The velocity of the arch on a leg is vertical. -/
theorem deriv_arch_of_mem_legRange {top : Bool} {b : ℝ} (hb : b ∈ legRange top) :
    ∃ d, 0 < outward top * d ∧
      deriv arch b = d • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  refine ⟨deriv rise ((1 + b ^ 2) / 2) * b, ?_, ?_⟩
  · nlinarith [mul_pos (deriv_rise_pos ((1 + b ^ 2) / 2)) (show 0 < outward top * b by
      linarith [hb.1])]
  have hr : HasDerivAt (fun b : ℝ => rise ((1 + b ^ 2) / 2))
      (deriv rise ((1 + b ^ 2) / 2) * b) b :=
    ((rise.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt.comp b
      (((hasDerivAt_pow 2 b).const_add 1).div_const 2)).congr_deriv (by simp)
  refine ((hr.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add
    !₂[0, outward top, 0]).congr_of_eventuallyEq ?_ |>.deriv
  filter_upwards [(isOpen_legRange top).mem_nhds hb] with x hx
  rw [arch_of_mem_legRange hx]
  ext i
  fin_cases i <;> simp

/-- Above height `1` and below height `5` the arch runs along a leg. -/
theorem exists_leg {b : ℝ} (h₁ : 1 / 2 ≤ b ^ 2) (h₂ : b ^ 2 < 19 / 25) :
    ∃ top, b ∈ legRange top := by
  rcases le_or_gt 0 b with h | h
  · exact ⟨true, by simp only [legRange, outward, if_true, one_mul]
                    exact ⟨by nlinarith, by nlinarith⟩⟩
  · exact ⟨false, by simp only [legRange, outward, Bool.false_eq_true, if_false, neg_one_mul]
                     exact ⟨by nlinarith, by nlinarith⟩⟩

/-- The point of the arch at the foot of a leg. -/
theorem legParam_level_mem (top : Bool) :
    outward top * √(1 / 2) ∈ legRange top := by
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have h0 := Real.sqrt_nonneg (1 / 2 : ℝ)
  show outward top * (outward top * √(1 / 2)) ∈ Ioo (13 / 20 : ℝ) (9 / 10)
  rw [← mul_assoc, outward_mul_outward, one_mul]
  exact ⟨by nlinarith, by nlinarith⟩

/-- The foot of a leg is at height `1`. -/
theorem arch_foot (top : Bool) : arch (outward top * √(1 / 2)) = !₂[0, outward top, 1] := by
  rw [arch_of_mem_legRange (legParam_level_mem top), mul_pow, sq (outward top),
    outward_mul_outward, one_mul, Real.sq_sqrt (by norm_num),
    show (1 + 1 / 2 : ℝ) / 2 = 3 / 4 by norm_num, rise_three_quarters]

variable {C : Type u} {R S : DecoratedSurface C} (σ : Site S) (W : BordismB R.surface S.surface)

/-- The window is the collar over the plane. -/
theorem Site.outWindow_eq_collarLine (p : E3) :
    σ.outWindow W p = collarLine W.outCollar true (-p 2, σ.plane (planePart p)) := by
  simp [Site.outWindow, collarLine, outward]

/-- **The band of the arch on a leg** is the straight ribbon over the marked point under it. -/
theorem Site.archBand_leg {top : Bool} {b : ℝ} (hb : b ∈ legRange top) :
    archBand (σ.outWindow W) σ.spot.colour {b} =
      coreFigure (collarLine W.outCollar true) (σ.mark top) (-arch b 2) := by
  obtain ⟨d, hd, hda⟩ := deriv_arch_of_mem_legRange hb
  set q := arch b with hq
  have hq0 : 0 < q 2 := lt_of_lt_of_le (by norm_num) (two_thirds_le_arch_height b)
  have hqe : q = !₂[0, outward top, q 2] := by
    rw [hq, arch_of_mem_legRange hb]
    simp
  have hpl : planePart q = legFoot top := by rw [hqe, planePart_leg]
  have hw := ((σ.isLocalDiffeomorphAt_outWindow W hq0).1).mdifferentiableAt (by simp)
  set A : E3 →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (σ.outWindow W) q
  set Ψ := collarLine W.outCollar true
  set e₂ : E3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hΨ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ
      (-q 2, σ.plane (legFoot top)) :=
    mdifferentiableAt_collarLine W.isLocalDiffeomorph_outCollar (by simp [outward, hq0]) _
  -- along the line
  have hT {L : E3 →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))}
      (hL : HasMFDerivAt (𝓡 3) (𝓡∂ (2 + 1)) (σ.outWindow W) q L) :
      Eq (α := EuclideanSpace ℝ (Fin (2 + 1)))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, σ.plane (legFoot top))) (-q 2) 1)
        (-L e₂) := by
    let l : ℝ → E3 := fun t => !₂[0, outward top, -t]
    have hl : HasDerivAt l (-e₂) (-q 2) := by
      have e : l = fun t => !₂[0, outward top, 0] + t • -e₂ := by
        funext t
        ext i
        fin_cases i <;> simp [l, e₂]
      rw [e]
      simpa using ((hasDerivAt_id (-q 2)).smul_const (-e₂)).const_add !₂[0, outward top, (0 : ℝ)]
    have hlq : l (-q 2) = q := by simp only [l, neg_neg]; exact hqe.symm
    have h : (fun t => Ψ (t, σ.plane (legFoot top))) = σ.outWindow W ∘ l := funext fun t => by
      rw [Function.comp_apply, σ.outWindow_eq_collarLine, planePart_leg]
      simp [l, Ψ]
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, σ.plane (legFoot top))) (-q 2)
        (L.comp (ContinuousLinearMap.toSpanSingleton ℝ (-e₂))) := by
      rw [h]
      exact HasMFDerivAt.comp _ (by rwa [hlq]) hl.hasFDerivAt.hasMFDerivAt
    refine (congrArg (fun F : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => F 1) h1.mfderiv).trans ?_
    show L (ContinuousLinearMap.toSpanSingleton ℝ (-e₂) 1) = -L e₂
    rw [ContinuousLinearMap.toSpanSingleton_apply_one, map_neg]
  -- across the line
  have hS {L : E3 →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))}
      (hL : HasMFDerivAt (𝓡 3) (𝓡∂ (2 + 1)) (σ.outWindow W) q L) :
      Eq (α := EuclideanSpace ℝ (Fin (2 + 1))) (mfderiv (𝓡 2) (𝓡∂ (2 + 1))
        (fun y => Ψ (-q 2, y)) (σ.plane (legFoot top)) (σ.mark top).vec) (L acrossDir) := by
    let j : E2 → E3 := fun a => q 2 • e₂ + planeIncl a
    have hj : HasFDerivAt j planeIncl (legFoot top) := planeIncl.hasFDerivAt.const_add _
    have hjq : j (legFoot top) = q := by
      rw [← hpl]
      exact smul_add_planeIncl_planePart q
    have h : (fun y => Ψ (-q 2, y)) ∘ σ.plane = σ.outWindow W ∘ j := funext fun a => by
      have e2 : j a 2 = q 2 := by simp [j, e₂, planeIncl]
      have e0 : planePart (j a) = a := by
        ext i
        fin_cases i <;> simp [j, e₂, planeIncl]
      rw [Function.comp_apply, Function.comp_apply, σ.outWindow_eq_collarLine, e2, e0]
    have h1 : HasMFDerivAt (𝓡 2) (𝓡∂ (2 + 1)) ((fun y => Ψ (-q 2, y)) ∘ σ.plane) (legFoot top)
        (L.comp planeIncl) := by
      rw [h]
      exact HasMFDerivAt.comp _ (by rwa [hjq]) hj.hasMFDerivAt
    have h2 := (hΨ.comp _ (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).hasMFDerivAt.comp
      (g := fun y => Ψ (-q 2, y)) (legFoot top)
      (σ.contMDiff_plane.mdifferentiableAt (by simp)).hasMFDerivAt
    have e : planeIncl (EuclideanSpace.single 0 1 : E2) = acrossDir := by
      ext i
      fin_cases i <;> simp [planeIncl, acrossDir]
    exact (congrArg (fun F : E2 →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) =>
      F (EuclideanSpace.single 0 1)) (hasMFDerivAt_unique h2 h1)).trans (congrArg L e)
  have hpt : σ.outWindow W q = Ψ (-q 2, (σ.mark top).pt) := by
    rw [σ.outWindow_eq_collarLine, hpl]
    rfl
  have hdne : d ≠ 0 := fun h => by simp [h] at hd
  have hpos : outward (σ.mark top).positive = -outward top := by
    cases top <;> simp [Site.mark, outward]
  set D' : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, (σ.mark top).pt)) (-q 2) 1
  set S' : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (-q 2, y)) (σ.mark top).pt (σ.mark top).vec
  have hD' : D' = -A e₂ := hT hw.hasMFDerivAt
  have hS' : S' = A acrossDir := hS hw.hasMFDerivAt
  ext z
  constructor
  · rintro ⟨b', hb', α, hα, β, hβ, γ, rfl⟩
    rw [mem_singleton_iff] at hb'
    subst b'
    refine ⟨α * (outward top * d), mul_pos hα hd, β, hβ, -(γ * d), figurePoint_ext hpt ?_ ?_ _⟩
    · show α • A (deriv arch b) = (α * (outward top * d) * outward (σ.mark top).positive) • D'
      rw [hda, map_smul, hD', hpos, smul_neg, smul_smul, ← neg_smul]
      refine congrArg (· • A e₂) ?_
      linear_combination -(α * d) * outward_mul_outward top
    · show β • A acrossDir + γ • A (deriv arch b) = β • S' + (-(γ * d)) • D'
      rw [hda, map_smul, hD', hS', smul_smul, neg_smul_neg]
  · rintro ⟨α, hα, β, hβ, c, rfl⟩
    refine ⟨b, rfl, α / (outward top * d), div_pos hα hd, β, hβ, -(c / d),
      figurePoint_ext hpt.symm ?_ ?_ _⟩
    · show (α * outward (σ.mark top).positive) • D' =
        (α / (outward top * d)) • A (deriv arch b)
      rw [hda, map_smul, hD', hpos, smul_neg, smul_smul, ← neg_smul]
      refine congrArg (· • A e₂) ?_
      have ho : outward top ≠ 0 := by cases top <;> simp [outward]
      field_simp
      linear_combination outward_mul_outward top
    · show β • S' + c • D' = β • A acrossDir + (-(c / d)) • A (deriv arch b)
      rw [hda, map_smul, hD', hS', smul_smul, neg_mul, div_mul_cancel₀ _ hdne, smul_neg,
        neg_smul]

end DGGPR.Finger

end
