/-
The screen on which the loop of a side of the two-point sphere is read.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.InnerVelocity
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The screen of a side

Where the shear is linear, at the places from `-3` on, the height on the screen is the level plus
`100 / (2 ± 1/100)` times the place and the sideways coordinate is then proportional to the level
alone: the pushed diameter turns over a single rectangle with level bases. Far to the left both
are shifts, so that the columns and their square stand upright. The depth is the height against
that of the slanted middle sheet.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.knee`: constant to the left, the identity to the right.
* `DefectTQFT.FRS.SphereSketch.sideScreen`, `DefectTQFT.FRS.SphereSketch.sideUnscreen`.

## Main results

* `DefectTQFT.FRS.SphereSketch.det3_fderiv_sideUnscreen`: the screen keeps the orientation.
* `DefectTQFT.FRS.SphereSketch.sideScreen_of_linear`: the screen where the shear is linear.
-/

open Set Real Filter
open RibbonGraphB (det3)
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- `a` up to `a`, the identity from `b` on. -/
def knee (a b x : ℝ) : ℝ :=
  (x - a) * smoothStep a b x + a

theorem contDiff_knee (a b : ℝ) : ContDiff ℝ ∞ (knee a b) :=
  ((contDiff_id.sub contDiff_const).mul (contDiff_smoothStep a b)).add contDiff_const

theorem knee_of_le {a b x : ℝ} (h : a < b) (hx : x ≤ a) : knee a b x = a := by
  rw [knee, smoothStep_of_le h hx, mul_zero, zero_add]

theorem knee_of_ge {a b x : ℝ} (h : a < b) (hx : b ≤ x) : knee a b x = x := by
  rw [knee, smoothStep_of_ge h hx, mul_one, sub_add_cancel]

theorem le_knee {a b : ℝ} (h : a < b) (x : ℝ) : a ≤ knee a b x := by
  rcases le_or_gt x a with hx | hx
  · rw [knee_of_le h hx]
  · rw [knee]
    have := mul_nonneg (sub_nonneg.2 hx.le)
      (show 0 ≤ smoothStep a b x from smoothTransition.nonneg _)
    linarith

theorem knee_le {a b : ℝ} (h : a < b) (x : ℝ) : knee a b x ≤ max a x := by
  rcases le_or_gt x a with hx | hx
  · rw [knee_of_le h hx]
    exact le_max_left _ _
  · refine le_max_of_le_right ?_
    rw [knee]
    have := mul_le_mul_of_nonneg_left (show smoothStep a b x ≤ 1 from smoothTransition.le_one _)
      (sub_nonneg.2 hx.le)
    linarith

theorem monotone_knee {a b : ℝ} (h : a < b) : Monotone (knee a b) := fun x y hxy => by
  rcases le_or_gt x a with hx | hx
  · rw [knee_of_le h hx]
    exact le_knee h y
  · simp only [knee]
    have := mul_le_mul (sub_le_sub_right hxy a) (monotone_smoothStep h hxy)
      (smoothTransition.nonneg _) (by linarith)
    linarith

theorem deriv_knee_of_lt {a b x : ℝ} (h : a < b) (hx : x < a) : deriv (knee a b) x = 0 := by
  have e : knee a b =ᶠ[𝓝 x] fun _ => a :=
    (eventually_lt_nhds hx).mono fun _ hy => knee_of_le h hy.le
  rw [e.deriv_eq, deriv_const]

/-- The slope of the shear of a side, taken positive. -/
def sideSlope (above : Bool) : ℝ :=
  2 + scale * side above

theorem sideSlope_mem (above : Bool) : sideSlope above ∈ Icc (199 / 100 : ℝ) (201 / 100) := by
  cases above <;> norm_num [sideSlope, scale, side]

theorem sideSlope_pos (above : Bool) : 0 < sideSlope above := by
  linarith [(sideSlope_mem above).1]

/-- How much the height on the screen grows with the place. -/
theorem steep_mem (above : Bool) : 100 / sideSlope above ∈ Ioo (49 : ℝ) 51 := by
  have h := sideSlope_pos above
  obtain ⟨h1, h2⟩ := sideSlope_mem above
  exact ⟨(lt_div_iff₀ h).2 (by linarith), (div_lt_iff₀ h).2 (by linarith)⟩

/-- The height on the screen. -/
def sideHeight (above : Bool) (X Z : ℝ) : ℝ :=
  Z + 100 / sideSlope above * knee (-4) (-3) X

/-- The sideways coordinate on the screen, in fortieths from the middle. -/
def sideAcross (above : Bool) (X Z : ℝ) : ℝ :=
  X - sideSlope above / 100 * knee (-150) (-120) (sideHeight above X Z)

/-- The height of the middle sheet over a place. -/
def sideSheet (above : Bool) (X : ℝ) : ℝ :=
  side above * ((1 - smoothStep (-4) (-3) X) * 2 +
    smoothStep (-4) (-3) X * (-X / sideSlope above))

/-- **The screen of a side**: depth, place and height in the cube of a point of the drawing. -/
def sideScreen (above : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (p.1 - sideSheet above p.2.1) / 16, 1 / 2 + sideAcross above p.2.1 p.2.2 / 40,
    (sideHeight above p.2.1 p.2.2 + 260) / 300)

/-- The place in the drawing of a place on the screen. -/
def sideUnplace (above : Bool) (p : ℝ × ℝ × ℝ) : ℝ :=
  40 * (p.2.1 - 1 / 2) + sideSlope above / 100 * knee (-150) (-120) (300 * p.2.2 - 260)

/-- From the screen to the drawing. -/
def sideUnscreen (above : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (16 * (p.1 - 1 / 2) + sideSheet above (sideUnplace above p), sideUnplace above p,
    300 * p.2.2 - 260 - 100 / sideSlope above * knee (-4) (-3) (sideUnplace above p))

theorem sideUnscreen_sideScreen (above : Bool) (p : ℝ × ℝ × ℝ) :
    sideUnscreen above (sideScreen above p) = p := by
  have hh : 300 * (sideScreen above p).2.2 - 260 = sideHeight above p.2.1 p.2.2 := by
    simp only [sideScreen]
    ring
  have hX : sideUnplace above (sideScreen above p) = p.2.1 := by
    rw [sideUnplace, hh]
    simp only [sideScreen, sideAcross]
    ring
  simp only [sideUnscreen, hX, hh]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp only [sideScreen]
    ring
  · simp only [sideHeight]
    ring

theorem sideScreen_sideUnscreen (above : Bool) (p : ℝ × ℝ × ℝ) :
    sideScreen above (sideUnscreen above p) = p := by
  have hh : sideHeight above (sideUnplace above p) (sideUnscreen above p).2.2 =
      300 * p.2.2 - 260 := by
    simp only [sideHeight, sideUnscreen]
    ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [sideScreen, sideUnscreen]
    ring
  · show 1 / 2 + sideAcross above (sideUnplace above p) (sideUnscreen above p).2.2 / 40 = p.2.1
    rw [sideAcross, hh]
    simp only [sideUnplace]
    ring
  · show (sideHeight above (sideUnplace above p) (sideUnscreen above p).2.2 + 260) / 300 = p.2.2
    rw [hh]
    ring

theorem sideUnscreen_injective (above : Bool) : Function.Injective (sideUnscreen above) :=
  Function.LeftInverse.injective (sideScreen_sideUnscreen above)

theorem contDiff_sideSheet (above : Bool) : ContDiff ℝ ∞ (sideSheet above) :=
  contDiff_const.mul (((contDiff_const.sub (contDiff_smoothStep _ _)).mul contDiff_const).add
    ((contDiff_smoothStep _ _).mul (contDiff_id.neg.div_const _)))

theorem contDiff_sideScreen (above : Bool) : ContDiff ℝ ∞ (sideScreen above) := by
  have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => sideHeight above p.2.1 p.2.2 :=
    contDiff_snd.snd.add (contDiff_const.mul ((contDiff_knee _ _).comp contDiff_snd.fst))
  exact (contDiff_const.add ((contDiff_fst.sub
    ((contDiff_sideSheet above).comp contDiff_snd.fst)).div_const _)).prodMk
      ((contDiff_const.add ((contDiff_snd.fst.sub (contDiff_const.mul
        ((contDiff_knee _ _).comp hh))).div_const _)).prodMk
          ((hh.add contDiff_const).div_const _))

theorem contDiff_sideUnplace (above : Bool) : ContDiff ℝ ∞ (sideUnplace above) :=
  (contDiff_const.mul (contDiff_snd.fst.sub contDiff_const)).add (contDiff_const.mul
    ((contDiff_knee _ _).comp ((contDiff_const.mul contDiff_snd.snd).sub contDiff_const)))

theorem contDiff_sideUnscreen (above : Bool) : ContDiff ℝ ∞ (sideUnscreen above) :=
  ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).add
      ((contDiff_sideSheet above).comp (contDiff_sideUnplace above))).prodMk
    ((contDiff_sideUnplace above).prodMk (((contDiff_const.mul contDiff_snd.snd).sub
      contDiff_const).sub (contDiff_const.mul
        ((contDiff_knee _ _).comp (contDiff_sideUnplace above)))))

/-- The differentials are inverse to each other. -/
theorem fderiv_sideUnscreen_fderiv_sideScreen (above : Bool) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (sideUnscreen above) (sideScreen above p) (fderiv ℝ (sideScreen above) p v) = v := by
  have h := fderiv_comp p ((contDiff_sideUnscreen above).differentiable (by simp) _)
    ((contDiff_sideScreen above).differentiable (by simp) p)
  rw [show sideUnscreen above ∘ sideScreen above = id from
    funext (sideUnscreen_sideScreen above), fderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

/-- **The screen keeps the orientation.** -/
theorem det3_fderiv_sideUnscreen (above : Bool) (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (sideUnscreen above) p (1, 0, 0))
      (fderiv ℝ (sideUnscreen above) p (0, 1, 0)) (fderiv ℝ (sideUnscreen above) p (0, 0, 1)) := by
  set X' := sideSlope above / 100 * (deriv (knee (-150) (-120)) (300 * p.2.2 - 260) * 300)
  set K := 100 / sideSlope above * deriv (knee (-4) (-3)) (sideUnplace above p)
  set S := deriv (sideSheet above) (sideUnplace above p)
  have hX : ∀ v, fderiv ℝ (sideUnplace above) p v = 40 * v.2.1 + X' * v.2.2 := by
    intro v
    have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => 300 * p.2.2 - 260) _ p :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).snd.const_mul 300).sub_const 260
    have h : HasFDerivAt (sideUnplace above) _ p :=
      (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fst.sub_const (1 / 2)).const_mul 40).add
        ((((contDiff_knee (-150) (-120)).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
          h3).const_mul (sideSlope above / 100))
    rw [h.fderiv]
    simp [X']
    ring
  have hd : ∀ v, fderiv ℝ (sideUnscreen above) p v = (16 * v.1 + S * (40 * v.2.1 + X' * v.2.2),
      40 * v.2.1 + X' * v.2.2, 300 * v.2.2 - K * (40 * v.2.1 + X' * v.2.2)) := by
    intro v
    have hu := ((contDiff_sideUnplace above).differentiable (by simp) p).hasFDerivAt
    have h : HasFDerivAt (sideUnscreen above) _ p :=
      (((hasFDerivAt_fst.sub_const (1 / 2)).const_mul 16).add
          (((contDiff_sideSheet above).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
            hu)).prodMk
        (hu.prodMk ((((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).snd.const_mul 300).sub_const 260).sub
          ((((contDiff_knee (-4) (-3)).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
            hu).const_mul (100 / sideSlope above))))
    rw [h.fderiv]
    simp [hX v, K, S]
    ring
  rw [hd, hd, hd]
  simp only [det3]
  ring_nf
  norm_num

/-- **Where the shear is linear the screen is affine.** -/
theorem sideScreen_of_linear (above : Bool) {p : ℝ × ℝ × ℝ} (hX : -3 ≤ p.2.1)
    (hh : -120 ≤ p.2.2 + 100 / sideSlope above * p.2.1) :
    sideScreen above p = (1 / 2 + (p.1 + side above * p.2.1 / sideSlope above) / 16,
      1 / 2 - sideSlope above * p.2.2 / 4000,
      (p.2.2 + 100 / sideSlope above * p.2.1 + 260) / 300) := by
  have := (sideSlope_pos above).ne'
  have e : sideHeight above p.2.1 p.2.2 = p.2.2 + 100 / sideSlope above * p.2.1 := by
    rw [sideHeight, knee_of_ge (by norm_num) hX]
  simp only [sideScreen, sideAcross, sideSheet, e, knee_of_ge (by norm_num : (-150 : ℝ) < -120) hh,
    smoothStep_of_ge (by norm_num : (-4 : ℝ) < -3) hX]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> field_simp <;> ring

/-- Far to the left the screen is a shift. -/
theorem sideScreen_of_left (above : Bool) {p : ℝ × ℝ × ℝ} (hX : p.2.1 ≤ -4) (hZ : p.2.2 ≤ 46) :
    sideScreen above p = (1 / 2 + (p.1 - side above * 2) / 16,
      1 / 2 + (p.2.1 + 3 / 2 * sideSlope above) / 40,
      (p.2.2 - 400 / sideSlope above + 260) / 300) := by
  have h1 := (steep_mem above).1
  have hk : knee (-4) (-3) p.2.1 = -4 := knee_of_le (by norm_num) hX
  have hh : sideHeight above p.2.1 p.2.2 = p.2.2 - 400 / sideSlope above := by
    rw [sideHeight, hk]
    ring
  have hle : p.2.2 - 400 / sideSlope above ≤ -150 := by
    rw [show 400 / sideSlope above = 4 * (100 / sideSlope above) by ring]
    linarith
  simp only [sideScreen, sideAcross, sideSheet, hh,
    knee_of_le (by norm_num : (-150 : ℝ) < -120) hle,
    smoothStep_of_le (by norm_num : (-4 : ℝ) < -3) hX]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring

/-- Out of the sheets the screen moves only the depth. -/
theorem fderiv_sideScreen_depth (above : Bool) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (sideScreen above) p (1, 0, 0) = (1 / 16, 0, 0) := by
  rw [← DifferentiableAt.lineDeriv_eq_fderiv
    ((contDiff_sideScreen above).differentiable (by simp) p)]
  have h : HasDerivAt (fun t : ℝ => sideScreen above (p + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ))))
      (1 / 16, 0, 0) 0 := by
    have e : (fun t : ℝ => sideScreen above (p + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))) = fun t =>
        ((sideScreen above p).1 + t / 16, (sideScreen above p).2) := by
      funext t
      simp only [sideScreen, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_one,
        mul_zero, add_zero]
      refine Prod.ext ?_ rfl
      ring
    rw [e]
    exact (((hasDerivAt_id (0 : ℝ)).div_const 16).const_add _).prodMk (hasDerivAt_const _ _)
  exact h.deriv

/-- The differential where the shear is linear. -/
theorem fderiv_sideScreen_of_linear (above : Bool) {p : ℝ × ℝ × ℝ} (hX : -3 < p.2.1)
    (hh : -120 < p.2.2 + 100 / sideSlope above * p.2.1) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (sideScreen above) p v = ((v.1 + side above * v.2.1 / sideSlope above) / 16,
      -(sideSlope above * v.2.2 / 4000), (v.2.2 + 100 / sideSlope above * v.2.1) / 300) := by
  have he : sideScreen above =ᶠ[𝓝 p] fun p =>
      (1 / 2 + (p.1 + side above * p.2.1 / sideSlope above) / 16,
        1 / 2 - sideSlope above * p.2.2 / 4000,
        (p.2.2 + 100 / sideSlope above * p.2.1 + 260) / 300) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).mem_nhds hX,
      (isOpen_lt continuous_const ((continuous_snd.comp continuous_snd).add
        (continuous_const.mul (continuous_fst.comp continuous_snd)))).mem_nhds hh] with q h1 h2
    exact sideScreen_of_linear above (le_of_lt h1) (le_of_lt h2)
  rw [he.fderiv_eq]
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1) _ p := hasFDerivAt_fst (𝕜 := ℝ)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1) _ p := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fst
  have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2) _ p := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).snd
  simp only [div_eq_mul_inv]
  have h := (((h1.fun_add ((h2.const_mul (side above)).mul_const (sideSlope above)⁻¹)).mul_const
      (16 : ℝ)⁻¹).const_add (1 * 2⁻¹)).prodMk
    ((((h3.const_mul (sideSlope above)).mul_const (4000 : ℝ)⁻¹).const_sub (1 * 2⁻¹)).prodMk
      (((h3.fun_add (h2.const_mul (100 * (sideSlope above)⁻¹))).add_const 260).mul_const
        (300 : ℝ)⁻¹))
  rw [h.fderiv]
  simp
  refine ⟨?_, ?_, ?_⟩ <;> ring

end DefectTQFT.FRS.SphereSketch

end
