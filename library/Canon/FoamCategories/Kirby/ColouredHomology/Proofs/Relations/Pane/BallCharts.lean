/-
The charts of the three necks of a pane.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Balls
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Equations

/-!
# The necks of a pane

Each of the three changes of a tube into two discs in a pane is seen in a chart of height, place
and angle.  Along the axis of a tube the square of the radius is `1 + v²` for the equations of a
pair, so the two transverse coordinates are divided by `√(1 + v²)`, and the angle is read off
through the sine of its half, kept between `-1` and `1` where the equations have no zeros.

## Main results

* `FoamCat.KirbyColour.isNeckChart_capDip`: the tube about the axis of the heights.
* `FoamCat.KirbyColour.isNeckChart_straightDip`: the tube about the axis of the places.
* `FoamCat.KirbyColour.isNeckChart_pinch`: the tube along the angle of the round circle.
* `FoamCat.KirbyColour.capDipChart_tip` and its companions: the tips of the discs.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna.LevelSheet (Slice lift)

/-- The space of the coordinates of a model. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Height, place and angle -/

/-- The point with a given height, place and angle. -/
def coordPoint (j : ℕ) (p : R3) : Slice := panePoint j (p 0) (p 1) (p 2)

/-- Height, place and the angle read about `c`. -/
def coordInverse (j : ℕ) (c : ℝ) (q : Slice) : R3 :=
  !₂[paneHeight q.1, pairPlace j q.2, c + Complex.arg (q.1 * Complex.exp (-(c * Complex.I)))]

/-- Heights below `6` and angles less than a half turn from `c`. -/
def coordDomain (c : ℝ) : Set R3 := {p | |p 0| < 6 ∧ |p 2 - c| < Real.pi}

theorem contDiff_coordPoint (j : ℕ) : ContDiff ℝ ∞ (coordPoint j) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : R3 => p i := fun i =>
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff
  have hl : ContDiff ℝ ∞ fun p : R3 => levelRadius 2 (1 + p 0 / 6) := by
    unfold levelRadius
    fun_prop
  refine ContDiff.prodMk ?_ (contDiff_const.add ((contDiff_const.mul (hp 1)).div_const _))
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hl)).mul
    ((Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((Complex.ofRealCLM.contDiff.comp (hp 2)).mul contDiff_const))

theorem paneBase_mul_exp (l t c : ℝ) :
    paneBase l t * Complex.exp (-(c * Complex.I)) = paneBase l (t - c) := by
  rw [paneBase, paneBase, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem paneBase_mem_slitPlane {l t : ℝ} (hl : l ∈ Icc (0 : ℝ) 2) (ht : |t| < Real.pi) :
    paneBase l t ∈ Complex.slitPlane := by
  obtain ⟨h1, h2⟩ := levelRadius_mem hl
  obtain ⟨t1, t2⟩ := abs_lt.1 ht
  refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, fun e => ?_⟩
  · rw [arg_paneBase hl ⟨t1, t2.le⟩]
    exact t2.ne
  · have := norm_paneBase (l := l) (by linarith) t
    rw [e, norm_zero] at this
    linarith

theorem level_mem_Icc {v : ℝ} (h : |v| ≤ 6) : 1 + v / 6 ∈ Icc (0 : ℝ) 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> linarith

theorem coordInverse_coordPoint (j : ℕ) {c : ℝ} {p : R3} (hp : p ∈ coordDomain c) :
    coordInverse j c (coordPoint j p) = p := by
  obtain ⟨t1, t2⟩ := abs_lt.1 hp.2
  have e : c + Complex.arg (paneBase (1 + p 0 / 6) (p 2) * Complex.exp (-(c * Complex.I))) = p 2 :=
    by rw [paneBase_mul_exp, arg_paneBase (level_mem_Icc hp.1.le) ⟨t1, t2.le⟩]; ring
  ext i
  fin_cases i <;>
    simp [coordInverse, coordPoint, panePoint, paneHeight_paneBase hp.1.le, pairPlace_middle_add, e]

theorem differentiableAt_coordInverse (j : ℕ) {c : ℝ} {p : R3} (hp : p ∈ coordDomain c) :
    DifferentiableAt ℝ (coordInverse j c) (coordPoint j p) := by
  have hs : (coordPoint j p).1 * Complex.exp (-(c * Complex.I)) ∈ Complex.slitPlane := by
    rw [coordPoint, panePoint, paneBase_mul_exp]
    exact paneBase_mem_slitPlane (level_mem_Icc hp.1.le) hp.2
  have hlog := ((Complex.contDiffAt_log (n := ∞) hs).restrict_scalars ℝ).differentiableAt (by simp)
  have hmul : DifferentiableAt ℝ (fun q : Slice => q.1 * Complex.exp (-(c * Complex.I)))
      (coordPoint j p) := by fun_prop
  refine (differentiableAt_piLp 2).2 fun i => ?_
  fin_cases i
  · exact ((contDiff_paneHeight.differentiable (by simp)).comp differentiable_fst) _
  · exact (((contDiff_pairPlace j).differentiable (by simp)).comp differentiable_snd) _
  · have h2 : DifferentiableAt ℝ
        (fun q : Slice => Complex.arg (q.1 * Complex.exp (-(c * Complex.I)))) (coordPoint j p) :=
      (Complex.imCLM.differentiableAt.comp _ (hlog.comp (coordPoint j p) hmul)
        ).congr_of_eventuallyEq (Eventually.of_forall fun q => by simp [Complex.log_im])
    exact (differentiableAt_const c).add h2

theorem isOpen_coordDomain (c : ℝ) : IsOpen (coordDomain c) :=
  (isOpen_lt (f := fun p : R3 => |p 0|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun p : R3 => |p 2 - c|) (by fun_prop) continuous_const)

theorem bijective_fderiv_coordPoint (j : ℕ) {c : ℝ} {p : R3} (hp : p ∈ coordDomain c) :
    Bijective (fderiv ℝ (coordPoint j) p) := by
  have hd := (contDiff_coordPoint j).differentiable (by simp) p
  have hid : coordInverse j c ∘ coordPoint j =ᶠ[𝓝 p] id := by
    filter_upwards [(isOpen_coordDomain c).mem_nhds hp] with z hz
    exact coordInverse_coordPoint j hz
  have h := ((differentiableAt_coordInverse j hp).hasFDerivAt.comp p
    hd.hasFDerivAt).congr_of_eventuallyEq hid.symm |>.unique (hasFDerivAt_id p)
  have hinj : Injective (fderiv ℝ (coordPoint j) p) := fun a b e => by
    simpa [e] using (congr($h a)).symm.trans
      (show fderiv ℝ (coordInverse j c) (coordPoint j p) (fderiv ℝ (coordPoint j) p a) = b by
        rw [e]; exact congr($h b))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (coordPoint j) p).toLinearMap)
    (by simp [Complex.finrank_real_complex])).1 hinj⟩

theorem coordPoint_coords (j : ℕ) {q : Slice} (h : |paneHeight q.1| ≤ 6) :
    coordPoint j !₂[paneHeight q.1, pairPlace j q.2, Complex.arg q.1] = q := by
  refine Prod.ext ?_ ?_
  · simp [coordPoint, panePoint, paneBase_height_arg h]
  · simp only [coordPoint, panePoint]
    simp only [pairPlace]
    simp
    field_simp [(pairHalf_pos j).ne']
    ring

/-- The value of an equation at given coordinates. -/
theorem paneFn_coordPoint (j : ℕ) (f : ℝ → ℝ → ℂ → ℝ) {p : R3} (h : |p 0| ≤ 6) :
    paneFn j f (coordPoint j p) =
      parallelSign j * f (p 0) (p 1) (paneBase (1 + p 0 / 6) (p 2)) := by
  simp [paneFn, coordPoint, panePoint, paneHeight_paneBase h, pairPlace_middle_add]

theorem paneBase_add_pi (l t : ℝ) : paneBase l (Real.pi + t) = -paneBase l t := by
  rw [paneBase, paneBase, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem paneHeight_neg (w : ℂ) : paneHeight (-w) = paneHeight w := by
  simp [paneHeight, paneLevel, paneInner, paneOuter, paneRadius, paneNorm]

theorem paneCos_eq_cos_arg {w : ℂ} (h : |paneHeight w| ≤ 6) :
    paneCos w = Real.cos (Complex.arg w) := by
  conv_lhs => rw [← paneBase_height_arg h]
  rw [paneCos_paneBase_height h]

theorem paneCos_neg (w : ℂ) : paneCos (-w) = -paneCos w := by
  simp [paneCos, paneNorm, neg_div]

/-! ### The angle of a tube -/

/-- The weight which bends the sine of half the angle from `91/100` to `93/100`. -/
def sineWeight (x : ℝ) : ℝ := Real.smoothTransition ((x ^ 2 - 8281 / 10000) / (368 / 10000))

/-- The identity up to `91/100`, bent below `1`. -/
def sineBend (x : ℝ) : ℝ :=
  (1 - sineWeight x) * x + sineWeight x * (x / Real.sqrt (x ^ 2 + 1351 / 10000))

/-- The angle across a tube: the sine of its half is bent. -/
def tubeAngle (z : ℝ) : ℝ := 2 * Real.arcsin (sineBend (5 * Real.sqrt 2 / 6 * z))

theorem sineBend_eq {x : ℝ} (h : |x| ≤ 91 / 100) : sineBend x = x := by
  have : x ^ 2 ≤ 8281 / 10000 := by nlinarith [sq_abs x, abs_nonneg x]
  rw [sineBend, sineWeight, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem contDiff_sineBend : ContDiff ℝ ∞ sineBend := by
  have hw : ContDiff ℝ ∞ sineWeight := Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  exact ((contDiff_const.sub hw).mul contDiff_id).add (hw.mul (contDiff_id.div
    (((contDiff_id.pow 2).add contDiff_const).sqrt fun x => by positivity)
    fun x => (Real.sqrt_pos.2 (by positivity)).ne'))

theorem exists_hasDerivAt_sineBend (x : ℝ) : ∃ d, 0 < d ∧ HasDerivAt sineBend d x := by
  have hpos : (0 : ℝ) < x ^ 2 + 1351 / 10000 := by positivity
  set r := Real.sqrt (x ^ 2 + 1351 / 10000) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hpos
  have hr2 : r ^ 2 = x ^ 2 + 1351 / 10000 := Real.sq_sqrt hpos.le
  set u := (x ^ 2 - 8281 / 10000) / (368 / 10000) with hu
  have hS := (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) u
  have hw : HasDerivAt sineWeight (deriv Real.smoothTransition u * (2 * x / (368 / 10000))) x :=
    hS.hasDerivAt.comp x (by
      simpa using ((hasDerivAt_pow 2 x).sub_const (8281 / 10000 : ℝ)).div_const (368 / 10000))
  have hg : HasDerivAt (fun y : ℝ => y / Real.sqrt (y ^ 2 + 1351 / 10000))
      (1351 / 10000 / r ^ 3) x := by
    refine ((hasDerivAt_id' x).fun_div (((hasDerivAt_pow 2 x).add_const
      (1351 / 10000 : ℝ)).sqrt hpos.ne') hr0.ne').congr_deriv ?_
    rw [← hr]
    push_cast
    field_simp
    linear_combination 10000 * hr2
  refine ⟨_, ?_, ((hw.const_sub 1).fun_mul (hasDerivAt_id' x)).fun_add (hw.fun_mul hg)⟩
  have h0 : 0 ≤ sineWeight x := Real.smoothTransition.nonneg _
  have h1 : sineWeight x ≤ 1 := Real.smoothTransition.le_one _
  have hS0 : 0 ≤ deriv Real.smoothTransition u := by
    rw [← derivWithin_univ]
    exact (Real.smoothTransition.monotone.monotoneOn _).derivWithin_nonneg
  have hS1 : 0 ≤ deriv Real.smoothTransition u * (x / r - x) * x := by
    rcases le_or_gt (x ^ 2) (8649 / 10000) with hle | hgt
    · have hr1 : r ≤ 1 := by nlinarith
      have hq : 1 ≤ 1 / r := (le_div_iff₀ hr0).2 (by linarith)
      rw [show deriv Real.smoothTransition u * (x / r - x) * x =
        deriv Real.smoothTransition u * (x ^ 2 * (1 / r - 1)) by ring]
      exact mul_nonneg hS0 (mul_nonneg (sq_nonneg x) (by linarith))
    · have : IsLocalMax Real.smoothTransition u := Eventually.of_forall fun y => by
        rw [Real.smoothTransition.one_of_one_le (x := u)
          (by rw [hu, le_div_iff₀ (by norm_num)]; linarith)]
        exact Real.smoothTransition.le_one y
      rw [this.deriv_eq_zero]
      simp
  have hp : 0 < (1 - sineWeight x) + sineWeight x * (1351 / 10000 / r ^ 3) := by
    rcases h1.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg h0 (by positivity))
    · rw [h]; simp only [sub_self, zero_add, one_mul]; positivity
  rw [← hr]
  linear_combination hp + (2 / (368 / 10000) : ℝ) * hS1

theorem sineBend_zero : sineBend 0 = 0 := sineBend_eq (by norm_num)

theorem strictMono_sineBend : StrictMono sineBend := by
  choose d hd hd' using exists_hasDerivAt_sineBend
  exact strictMono_of_hasDerivAt_pos hd' hd

theorem abs_sineBend_lt_one (x : ℝ) : |sineBend x| < 1 := by
  have h0 : 0 ≤ sineWeight x := Real.smoothTransition.nonneg _
  have h1 : sineWeight x ≤ 1 := Real.smoothTransition.le_one _
  have hr : |x / Real.sqrt (x ^ 2 + 1351 / 10000)| < 1 := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_lt_one (Real.sqrt_pos.2 (by positivity)),
      Real.lt_sqrt (abs_nonneg x), sq_abs]
    linarith
  have hx : |(1 - sineWeight x) * x| ≤ 1 - sineWeight x := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
    rcases le_or_gt (x ^ 2) (8649 / 10000) with hle | hgt
    · exact mul_le_of_le_one_right (sub_nonneg.2 h1) (by nlinarith [sq_abs x, abs_nonneg x])
    · rw [sineWeight, Real.smoothTransition.one_of_one_le
        (by rw [le_div_iff₀ (by norm_num)]; linarith)]
      simp
  rcases h0.lt_or_eq with h | h
  · calc |sineBend x| ≤ |(1 - sineWeight x) * x| +
          |sineWeight x * (x / Real.sqrt (x ^ 2 + 1351 / 10000))| := abs_add_le _ _
      _ < (1 - sineWeight x) + sineWeight x := by
          rw [abs_mul (sineWeight x), abs_of_pos h]
          exact add_lt_add_of_le_of_lt hx (mul_lt_of_lt_one_right h hr)
      _ = 1 := sub_add_cancel _ _
  · rw [sineBend, ← h, zero_mul, add_zero, sub_zero, one_mul]
    rw [← h, sub_zero, one_mul] at hx
    refine hx.lt_of_ne fun e => ?_
    rw [sineWeight, Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by norm_num), ← sq_abs, e]; norm_num)] at h
    norm_num at h

theorem sq_sineBend_of_le {x : ℝ} (h : 91 / 100 ≤ |x|) :
    8281 / 10000 ≤ sineBend x ^ 2 := by
  rcases le_abs.1 h with h | h
  · have := strictMono_sineBend.monotone h
    rw [sineBend_eq (by norm_num)] at this
    nlinarith
  · have := strictMono_sineBend.monotone (show x ≤ -(91 / 100) by linarith)
    rw [sineBend_eq (x := -(91 / 100)) (by norm_num)] at this
    nlinarith

theorem cos_tubeAngle (z : ℝ) :
    Real.cos (tubeAngle z) = 1 - 2 * sineBend (5 * Real.sqrt 2 / 6 * z) ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_sineBend_lt_one (5 * Real.sqrt 2 / 6 * z))
  rw [tubeAngle, Real.cos_two_mul, Real.cos_sq', Real.sin_arcsin h1.le h2.le]
  ring

theorem abs_tubeAngle_lt (z : ℝ) : |tubeAngle z| < Real.pi := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_sineBend_lt_one (5 * Real.sqrt 2 / 6 * z))
  have := Real.arcsin_lt_pi_div_two.2 h2
  have := Real.neg_pi_div_two_lt_arcsin.2 h1
  rw [tubeAngle, abs_lt]
  constructor <;> linarith

theorem contDiff_tubeAngle : ContDiff ℝ ∞ tubeAngle := by
  refine contDiff_const.mul (contDiff_iff_contDiffAt.2 fun z => ?_)
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_sineBend_lt_one (5 * Real.sqrt 2 / 6 * z))
  exact ContDiffAt.comp (g := Real.arcsin)
    (f := fun w => sineBend (5 * Real.sqrt 2 / 6 * w)) z
    (Real.contDiffAt_arcsin h1.ne' h2.ne)
    (contDiff_sineBend.comp (contDiff_const.mul contDiff_id)).contDiffAt

theorem exists_hasDerivAt_tubeAngle (z : ℝ) : ∃ d, d ≠ 0 ∧ HasDerivAt tubeAngle d z := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_sineBend_lt_one (5 * Real.sqrt 2 / 6 * z))
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_sineBend (5 * Real.sqrt 2 / 6 * z)
  have hs : 0 < Real.sqrt (1 - sineBend (5 * Real.sqrt 2 / 6 * z) ^ 2) :=
    Real.sqrt_pos.2 (by nlinarith)
  refine ⟨_, ?_, ((Real.hasDerivAt_arcsin h1.ne' h2.ne).comp z
    (hd'.comp z ((hasDerivAt_id' z).const_mul (5 * Real.sqrt 2 / 6)))).const_mul 2⟩
  positivity

theorem strictMono_tubeAngle : StrictMono tubeAngle := fun a b h => by
  refine mul_lt_mul_of_pos_left (Real.strictMonoOn_arcsin ?_ ?_ (strictMono_sineBend
    (mul_lt_mul_of_pos_left h (by positivity)))) two_pos
  all_goals exact abs_le.1 (abs_sineBend_lt_one _).le

theorem tubeAngle_eq {z t : ℝ} (ht : |t| ≤ Real.pi) (hs : |Real.sin (t / 2)| ≤ 91 / 100)
    (h : 5 * Real.sqrt 2 / 6 * z = Real.sin (t / 2)) : tubeAngle z = t := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  rw [tubeAngle, h, sineBend_eq hs, Real.arcsin_sin (by linarith) (by linarith)]
  ring

/-! ### The coordinates about a tube of a pair -/

/-- The scale across a tube of a pair. -/
def tubeScale (v : ℝ) : ℝ := Real.sqrt (1 + v ^ 2)

/-- Axis, transverse coordinate and angle. -/
def tubeCoords (y : R3) : R3 :=
  !₂[y 0, 5 / 3 * (y 1 * tubeScale (y 0)), tubeAngle (y 2 * tubeScale (y 0))]

theorem tubeScale_pos (v : ℝ) : 0 < tubeScale v := Real.sqrt_pos.2 (by positivity)

theorem tubeScale_sq (v : ℝ) : tubeScale v ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)

theorem contDiff_tubeScale : ContDiff ℝ ∞ tubeScale :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun v => (show (0 : ℝ) < _ by positivity).ne'

theorem contDiff_tubeCoords : ContDiff ℝ ∞ tubeCoords := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : R3 => p i := fun i =>
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff
  have hm := contDiff_tubeScale.comp (hp 0)
  refine contDiff_piLp'.{0} 2 fun i => ?_
  fin_cases i
  · exact hp 0
  · exact contDiff_const.mul ((hp 1).mul hm)
  · exact contDiff_tubeAngle.comp ((hp 2).mul hm)

theorem injective_tubeCoords : Injective tubeCoords := by
  intro a b e
  have e0 : a 0 = b 0 := (congrArg (fun p : R3 => p 0) e :)
  have e1 : 5 / 3 * (a 1 * tubeScale (a 0)) = 5 / 3 * (b 1 * tubeScale (b 0)) :=
    (congrArg (fun p : R3 => p 1) e :)
  have e2 : tubeAngle (a 2 * tubeScale (a 0)) = tubeAngle (b 2 * tubeScale (b 0)) :=
    (congrArg (fun p : R3 => p 2) e :)
  have hm := (tubeScale_pos (b 0)).ne'
  rw [e0] at e1 e2
  ext i
  fin_cases i
  · exact e0
  · exact mul_right_cancel₀ hm (mul_left_cancel₀ (by norm_num) e1)
  · exact mul_right_cancel₀ hm (strictMono_tubeAngle.injective e2)

theorem bijective_fderiv_tubeCoords (y : R3) : Bijective (fderiv ℝ tubeCoords y) := by
  have hp := fun i : Fin 3 => (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt (x := y)
  have hc := (contDiff_tubeCoords.differentiable (by simp) y).hasFDerivAt
  have hm := (contDiff_tubeScale.differentiable (by simp) (y 0)).hasDerivAt.comp_hasFDerivAt y
    (hp 0)
  obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_tubeAngle (y 2 * tubeScale (y 0))
  have hinj : Injective (fderiv ℝ tubeCoords y) := by
    rw [injective_iff_map_eq_zero]
    intro h e
    have k : ∀ (i : Fin 3) {g : R3 → ℝ} {g' : R3 →L[ℝ] ℝ}, HasFDerivAt g g' y →
        (∀ z, tubeCoords z i = g z) → g' h = 0 := fun i g g' hg hz => by
      have h' := ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt.comp y hc).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (hz z).symm)
      rw [hg.unique h']
      simp [e]
    have h0 : h 0 = 0 := by simpa using k 0 (hp 0) fun z => rfl
    have h1 := k 1 (((hp 1).mul hm).const_mul (5 / 3 : ℝ)) fun z => rfl
    have h2 := k 2 (hd.comp_hasFDerivAt y ((hp 2).mul hm)) fun z => rfl
    simp [h0, (tubeScale_pos (y 0)).ne'] at h1
    simp [h0, hd0, (tubeScale_pos (y 0)).ne'] at h2
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ tubeCoords y).toLinearMap)).1 hinj⟩

theorem tubeCoords_bounds {y : R3} (hy : y ∈ ball (0 : R3) (11 / 10)) :
    |y 0| < 3 ∧ |5 / 3 * (y 1 * tubeScale (y 0))| < 3 := by
  have hn : ‖y‖ ^ 2 < 121 / 100 := by nlinarith [mem_ball_zero_iff.1 hy, norm_nonneg y]
  rw [norm_sq_R3] at hn
  constructor
  · exact abs_lt_of_sq_lt_sq (by nlinarith) (by norm_num)
  · refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    rw [mul_pow, mul_pow, tubeScale_sq]
    nlinarith [mul_nonneg (sq_nonneg (y 1)) (show (0 : ℝ) ≤ 221 / 100 - (1 + y 0 ^ 2) by
      nlinarith)]

/-- Where the angle is not bent. -/
def unbentSet : Set R3 := {y | |5 * Real.sqrt 2 / 6 * (y 2 * tubeScale (y 0))| < 91 / 100}

theorem isOpen_unbentSet : IsOpen unbentSet :=
  isOpen_lt (continuous_const.mul (((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous).mul
    (contDiff_tubeScale.continuous.comp
      (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).continuous))).abs continuous_const

/-- The equation of a tube of a pair in these coordinates, where the angle is not bent. -/
theorem sq_sub_cos_tubeCoords {y : R3} (hy : y ∈ unbentSet) :
    (5 / 3 * (y 1 * tubeScale (y 0))) ^ 2 - y 0 ^ 2 -
        Real.cos (tubeAngle (y 2 * tubeScale (y 0))) =
      25 / 9 * (1 + y 0 ^ 2) * tubeModelFn y := by
  rw [cos_tubeAngle, sineBend_eq (le_of_lt hy), tubeModelFn]
  linear_combination (25 / 9 * (y 1 ^ 2 + y 2 ^ 2)) * tubeScale_sq (y 0) +
    (y 2 ^ 2 * tubeScale (y 0) ^ 2 * 25 / 18) * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

/-- Where the angle is bent, the closed ball has no zeros. -/
theorem pos_of_bent {y : R3} (hn : ‖y‖ ≤ 1) (hy : y ∉ unbentSet) :
    0 < tubeModelFn y ∧ 0 < discsModelFn y ∧
      0 < (5 / 3 * (y 1 * tubeScale (y 0))) ^ 2 - y 0 ^ 2 -
        Real.cos (tubeAngle (y 2 * tubeScale (y 0))) := by
  have h91 : 91 / 100 ≤ |5 * Real.sqrt 2 / 6 * (y 2 * tubeScale (y 0))| := not_lt.1 hy
  have hs : 8281 / 10000 ≤ 25 / 18 * (y 2 ^ 2 * (1 + y 0 ^ 2)) := by
    have := pow_le_pow_left₀ (by norm_num) h91 2
    rw [sq_abs, mul_pow, mul_pow (y 2), tubeScale_sq, div_pow, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num)] at this
    norm_num at this ⊢
    linarith
  have hn2 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ 1 := by
    rw [← norm_sq_R3]
    exact pow_le_one₀ (norm_nonneg y) hn
  have h0 : y 0 ^ 2 < 16 / 25 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith [mul_le_mul_of_nonneg_right (show y 2 ^ 2 ≤ 1 - y 0 ^ 2 by nlinarith)
      (show (0 : ℝ) ≤ 1 + y 0 ^ 2 by positivity)]
  have h2 : 9 / 25 < y 2 ^ 2 := by nlinarith
  have ht : 0 < tubeModelFn y := by
    unfold tubeModelFn
    nlinarith
  refine ⟨ht, ?_, ?_⟩
  · have : discsModelFn y = tubeModelFn y + 9 / 25 * discDrop (y 0) := by
      unfold discsModelFn tubeModelFn; ring
    rw [this]
    nlinarith [discDrop_nonneg (y 0)]
  · rw [cos_tubeAngle]
    nlinarith [sq_sineBend_of_le h91, sq_nonneg (5 / 3 * (y 1 * tubeScale (y 0)))]

/-- A point near a tube has coordinates in the ball. -/
theorem exists_tubeCoords {x₀ x₁ t : ℝ} (h0 : |x₀| < 4 / 5) (ht : |t| ≤ Real.pi)
    (h : x₁ ^ 2 ≤ x₀ ^ 2 + Real.cos t) :
    ∃ y ∈ ball (0 : R3) 1, tubeCoords y = !₂[x₀, x₁, t] := by
  set s := Real.sin (t / 2) with hs
  set m := tubeScale x₀ with hm
  have hm0 : 0 < m := tubeScale_pos x₀
  have hm2 : m ^ 2 = 1 + x₀ ^ 2 := tubeScale_sq x₀
  have hcos : 2 * s ^ 2 = 1 - Real.cos t := by
    rw [show t = 2 * (t / 2) by ring, Real.cos_two_mul, Real.cos_sq', hs]
    ring
  have hx : x₀ ^ 2 < 16 / 25 := by nlinarith [sq_abs x₀, abs_nonneg x₀]
  have ha : (5 * Real.sqrt 2 / 6 : ℝ) ≠ 0 := by positivity
  refine ⟨!₂[x₀, 3 * x₁ / (5 * m), s / (5 * Real.sqrt 2 / 6 * m)], ?_, ?_⟩
  · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_R3]
    have e1 : (3 * x₁ / (5 * m)) ^ 2 = 9 / 25 * x₁ ^ 2 / m ^ 2 := by
      field_simp
      ring
    have e2 : (s / (5 * Real.sqrt 2 / 6 * m)) ^ 2 = 9 / 25 * (2 * s ^ 2) / m ^ 2 := by
      rw [div_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      field_simp
      ring
    have hle : 9 / 25 * x₁ ^ 2 / m ^ 2 + 9 / 25 * (2 * s ^ 2) / m ^ 2 ≤ 9 / 25 := by
      rw [← add_div, div_le_iff₀ (by positivity)]
      nlinarith
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [e1, e2]
    linarith
  · have hs' : |s| ≤ 91 / 100 := by
      refine abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x₁]) (by norm_num)
    ext i
    fin_cases i
    · rfl
    · simp [tubeCoords, ← hm]
      field_simp
    · simpa [tubeCoords, ← hm] using tubeAngle_eq ht hs' (by field_simp; rfl)

/-! ### Charts from coordinates -/

/-- An equation changed by a nonnegative function agrees with the first where that vanishes. -/
theorem agree_of_add_eq {G G₀ g : Slice → ℝ} {s : ℝ} {q : Slice} (hG : ContDiff ℝ ∞ G)
    (hg : ContDiff ℝ ∞ g) (he : ∀ p, G₀ p = G p + s * g p) (h0 : ∀ p, 0 ≤ g p) (hq : g q = 0) :
    G q = G₀ q ∧ fderiv ℝ G q = fderiv ℝ G₀ q := by
  have hd : fderiv ℝ g q = 0 :=
    IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun p => hq ▸ h0 p)
  refine ⟨by rw [he, hq, mul_zero, add_zero], ?_⟩
  rw [show G₀ = fun p => G p + s * g p from funext he,
    fderiv_fun_add (hG.differentiable (by simp) q) ((hg.differentiable (by simp) q).const_mul s),
    fderiv_const_mul (hg.differentiable (by simp) q), hd, smul_zero, add_zero]

/-- A multiple of an equation has at its zeros a multiple of the differential. -/
theorem exists_fderiv_factor {H : Slice → ℝ} {ψ : R3 → Slice} {F k : R3 → ℝ} {σ : ℝ} {y : R3}
    (hH : ContDiff ℝ ∞ H) (hψ : DifferentiableAt ℝ ψ y) (hF : DifferentiableAt ℝ F y)
    (hk : DifferentiableAt ℝ k y) (hσ : 0 < σ * k y)
    (he : (fun z => H (ψ z)) =ᶠ[𝓝 y] fun z => k z * F z) (h0 : F y = 0) :
    ∃ a, 0 < σ * a ∧ ∀ h, fderiv ℝ H (ψ y) (fderiv ℝ ψ y h) = a * fderiv ℝ F y h := by
  refine ⟨k y, hσ, fun h => ?_⟩
  have e := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_mul hk hF, h0, zero_smul, add_zero,
    show (fun z => H (ψ z)) = H ∘ ψ from rfl,
    fderiv_comp y (hH.differentiable (by simp) _) hψ] at e
  simpa using congr($e h)

/-- **A chart from coordinates** in which the equations are multiples of the models where this
matters. -/
theorem isNeckChart_coords {j : ℕ} {c : ℝ} {Φ : R3 → R3} {G G₀ : Slice → ℝ} {σ : ℝ}
    {U : Set R3} {k : R3 → ℝ} (hG : ContDiff ℝ ∞ G) (hG₀ : ContDiff ℝ ∞ G₀)
    (hΦ : ContDiff ℝ ∞ Φ) (hinj : Injective Φ) (hbij : ∀ y, Bijective (fderiv ℝ Φ y))
    (hbox : ∀ y ∈ ball (0 : R3) (11 / 10), |Φ y 0| < 3 ∧ |Φ y 1| < 3 ∧ |Φ y 2 - c| < Real.pi)
    (hσ : σ ≠ 0) (hU : IsOpen U) (hk : Differentiable ℝ k) (hkσ : ∀ y, 0 < σ * k y)
    (hid : ∀ y ∈ U ∩ ball (0 : R3) (11 / 10),
      G (coordPoint j (Φ y)) = k y * tubeModelFn y ∧
        G₀ (coordPoint j (Φ y)) = k y * discsModelFn y)
    (hout : ∀ y, ‖y‖ ≤ 1 → y ∉ U → G (coordPoint j (Φ y)) ≠ 0 ∧ tubeModelFn y ≠ 0 ∧
      G₀ (coordPoint j (Φ y)) ≠ 0 ∧ discsModelFn y ≠ 0)
    (hagree : ∀ q ∈ paneSheet G ∪ paneSheet G₀, q ∉ (coordPoint j ∘ Φ) '' ball 0 1 →
      G q = G₀ q ∧ fderiv ℝ G q = fderiv ℝ G₀ q) :
    IsNeckChart j (coordPoint j ∘ Φ) G G₀ σ := by
  have hdom : ∀ y ∈ ball (0 : R3) (11 / 10), Φ y ∈ coordDomain c := fun y hy =>
    ⟨(hbox y hy).1.trans (by norm_num), (hbox y hy).2.2⟩
  have hdiff : Differentiable ℝ (coordPoint j ∘ Φ) :=
    ((contDiff_coordPoint j).comp hΦ).differentiable (by simp)
  have hin : ∀ {y : R3}, ‖y‖ ≤ 1 → y ∈ ball (0 : R3) (11 / 10) := fun {y} hy => by
    rw [mem_ball_zero_iff]; linarith
  have hnhds : ∀ {y : R3}, ‖y‖ ≤ 1 → y ∈ U → U ∩ ball (0 : R3) (11 / 10) ∈ 𝓝 y :=
    fun hy hyU => (hU.inter isOpen_ball).mem_nhds ⟨hyU, hin hy⟩
  have hk0 : ∀ y, k y ≠ 0 := fun y e => by simpa [e] using hkσ y
  refine ⟨((contDiff_coordPoint j).comp hΦ).contDiffOn, fun y hy z hz e => hinj ?_,
    fun y hy => ?_, fun y hy => ?_, hσ, fun y hy => ?_, fun y hy h0 => ?_, fun y hy => ?_,
    fun y hy h0 => ?_, hagree⟩
  · rw [← coordInverse_coordPoint j (hdom y hy), ← coordInverse_coordPoint j (hdom z hz)]
    exact congrArg _ e
  · rw [fderiv_comp y ((contDiff_coordPoint j).differentiable (by simp) _)
      (hΦ.differentiable (by simp) y)]
    exact (bijective_fderiv_coordPoint j (hdom y hy)).comp (hbij y)
  · obtain ⟨h1, h2, -⟩ := hbox y hy
    have e1 : paneHeight (coordPoint j (Φ y)).1 = Φ y 0 := paneHeight_paneBase (by linarith) _
    have e2 : pairPlace j (coordPoint j (Φ y)).2 = Φ y 1 := pairPlace_middle_add j _
    refine ⟨lift_mem_paneBox (by norm_num) ?_ ?_, ?_⟩
    · rw [comp_apply, e1]; linarith
    · rw [comp_apply, e2]; linarith
    · rw [turnWeight, comp_apply, e1, e2,
        heightCutoff_eq_one (by nlinarith [sq_abs (Φ y 0), abs_nonneg (Φ y 0)]),
        heightCutoff_eq_one (by nlinarith [sq_abs (Φ y 1), abs_nonneg (Φ y 1)]), mul_one]
  · by_cases hyU : y ∈ U
    · rw [comp_apply, (hid y ⟨hyU, hin hy⟩).1]
      simp [hk0 y]
    · obtain ⟨a, b, -, -⟩ := hout y hy hyU
      exact iff_of_false a b
  · have hyU : y ∈ U := by_contra fun hc => (hout y hy hc).2.1 h0
    exact exists_fderiv_factor hG (hdiff y) (contDiff_tubeModelFn.differentiable (by simp) y)
      (hk y) (hkσ y) (Filter.mem_of_superset (hnhds hy hyU) fun z hz => (hid z hz).1) h0
  · by_cases hyU : y ∈ U
    · rw [comp_apply, (hid y ⟨hyU, hin hy⟩).2]
      simp [hk0 y]
    · obtain ⟨-, -, a, b⟩ := hout y hy hyU
      exact iff_of_false a b
  · have hyU : y ∈ U := by_contra fun hc => (hout y hy hc).2.2.2 h0
    exact exists_fderiv_factor hG₀ (hdiff y) (contDiff_discsModelFn.differentiable (by simp) y)
      (hk y) (hkσ y) (Filter.mem_of_superset (hnhds hy hyU) fun z hz => (hid z hz).2) h0

/-! ### The three necks -/

/-- The chart of the tube about the axis of the heights. -/
def capDipChart (j : ℕ) : R3 → Slice := coordPoint j ∘ tubeCoords

/-- Height and place exchanged, the angle turned by a half turn. -/
def straightCoords (y : R3) : R3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1) (tubeCoords y) +
    !₂[0, 0, Real.pi]

/-- The chart of the tube about the axis of the places. -/
def straightDipChart (j : ℕ) : R3 → Slice := coordPoint j ∘ straightCoords

/-- The axis is the angle. -/
def pinchCoords : R3 ≃ₗᵢ[ℝ] R3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3).symm

/-- The chart of the tube along the angle of the round circle. -/
def pinchChart (j : ℕ) : R3 → Slice := coordPoint j ∘ pinchCoords

theorem straightCoords_apply (y : R3) :
    straightCoords y =
      !₂[5 / 3 * (y 1 * tubeScale (y 0)), y 0, Real.pi + tubeAngle (y 2 * tubeScale (y 0))] := by
  ext i
  fin_cases i <;> simp [straightCoords, tubeCoords, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft', add_comm, Equiv.swap_apply_of_ne_of_ne]

theorem pinchCoords_apply (y : R3) : pinchCoords y = !₂[y 1, y 2, y 0] := by
  ext i
  fin_cases i <;>
    simp [pinchCoords, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', finRotate_apply]

theorem tubeCoords_axis (v : ℝ) : tubeCoords !₂[v, 0, 0] = !₂[v, 0, 0] := by
  ext i
  fin_cases i <;> simp [tubeCoords, tubeAngle, sineBend_zero]

theorem capDipChart_tip (j : ℕ) (v : ℝ) : capDipChart j !₂[v, 0, 0] = panePoint j v 0 0 := by
  simp [capDipChart, tubeCoords_axis, coordPoint]

theorem straightDipChart_tip (j : ℕ) (u : ℝ) :
    straightDipChart j !₂[u, 0, 0] = panePoint j 0 u Real.pi := by
  simp [straightDipChart, straightCoords_apply, coordPoint, tubeAngle, sineBend_zero]

theorem pinchChart_tip (j : ℕ) (t : ℝ) : pinchChart j !₂[t, 0, 0] = panePoint j 0 0 t := by
  simp [pinchChart, pinchCoords_apply, coordPoint]

theorem differentiable_axisFactor (s : ℝ) :
    Differentiable ℝ fun y : R3 => s * (25 / 9 * (1 + y 0 ^ 2)) := by fun_prop

/-- **The tube about the axis of the heights.** -/
theorem isNeckChart_capDip (j : ℕ) :
    IsNeckChart j (capDipChart j) (paneFn j neckFn) (paneFn j capDipFn) (parallelSign j) := by
  have hval : ∀ y ∈ ball (0 : R3) (11 / 10), paneFn j neckFn (coordPoint j (tubeCoords y)) =
      parallelSign j * ((5 / 3 * (y 1 * tubeScale (y 0))) ^ 2 - y 0 ^ 2 -
        Real.cos (tubeAngle (y 2 * tubeScale (y 0)))) := fun y hy => by
    have h0 : |y 0| < 3 := (tubeCoords_bounds hy).1
    have h2 : y 0 ^ 2 ≤ 9 := by nlinarith [sq_abs (y 0), abs_nonneg (y 0)]
    rw [paneFn_coordPoint j _ (show |tubeCoords y 0| ≤ 6 by simp [tubeCoords]; linarith), neckFn,
      paneCos_paneBase_height (show |tubeCoords y 0| ≤ 6 by simp [tubeCoords]; linarith)]
    simp [tubeCoords, bentSquare_eq_sq (show y 0 ^ 2 ≤ 49 / 4 by linarith), heightCutoff_eq_one h2]
  have hdip : ∀ y ∈ ball (0 : R3) (11 / 10), paneFn j capDipFn (coordPoint j (tubeCoords y)) =
      paneFn j neckFn (coordPoint j (tubeCoords y)) + parallelSign j * neckDip (y 0) :=
    fun y hy => by
      have h6 : |tubeCoords y 0| ≤ 6 := by
        simp [tubeCoords]; linarith [(tubeCoords_bounds hy).1]
      rw [paneFn_coordPoint j _ h6, paneFn_coordPoint j _ h6, capDipFn]
      simp [tubeCoords]
      ring
  refine isNeckChart_coords (c := 0) (U := unbentSet)
    (k := fun y => parallelSign j * (25 / 9 * (1 + y 0 ^ 2)))
    (contDiff_paneFn j contDiff_neckFn) (contDiff_paneFn j contDiff_capDipFn) contDiff_tubeCoords
    injective_tubeCoords bijective_fderiv_tubeCoords (fun y hy => ?_) (parallelSign_ne_zero j)
    isOpen_unbentSet (differentiable_axisFactor _) (fun y => ?_) (fun y hy => ?_)
    (fun y hy hyU => ?_) (fun q hq hq' => ?_)
  · rw [sub_zero]
    exact ⟨(tubeCoords_bounds hy).1, (tubeCoords_bounds hy).2, abs_tubeAngle_lt _⟩
  · rw [← mul_assoc, parallelSign_mul_self, one_mul]
    positivity
  · constructor
    · rw [hval y hy.2, sq_sub_cos_tubeCoords hy.1]
      ring
    · rw [hdip y hy.2, hval y hy.2, sq_sub_cos_tubeCoords hy.1, neckDip]
      unfold tubeModelFn discsModelFn
      ring
  · have hy' : y ∈ ball (0 : R3) (11 / 10) := by rw [mem_ball_zero_iff]; linarith
    obtain ⟨h1, h2, h3⟩ := pos_of_bent hy hyU
    refine ⟨?_, h1.ne', ?_, h2.ne'⟩
    · rw [hval y hy']
      exact mul_ne_zero (parallelSign_ne_zero j) h3.ne'
    · rw [hdip y hy', hval y hy', ← mul_add]
      exact mul_ne_zero (parallelSign_ne_zero j)
        (add_pos_of_pos_of_nonneg h3 (neckDip_nonneg _)).ne'
  · refine agree_of_add_eq (s := parallelSign j) (g := fun p => neckDip (paneHeight p.1))
      (contDiff_paneFn j contDiff_neckFn)
      (contDiff_neckDip.comp (contDiff_paneHeight.comp contDiff_fst))
      (fun p => by simp only [paneFn, capDipFn]; ring) (fun p => neckDip_nonneg _) ?_
    by_contra hne
    have hv : |paneHeight q.1| < 4 / 5 := lt_of_not_ge fun h => hne (neckDip_eq_zero h)
    have hle : neckFn (paneHeight q.1) (pairPlace j q.2) q.1 ≤ 0 := by
      rcases hq with h | h
      · exact (paneFn_eq_zero_iff.1 h.1).le
      · have := paneFn_eq_zero_iff.1 h.1
        rw [capDipFn] at this
        linarith [neckDip_nonneg (paneHeight q.1)]
    have hsq : paneHeight q.1 ^ 2 < 16 / 25 := by
      nlinarith [sq_abs (paneHeight q.1), abs_nonneg (paneHeight q.1)]
    rw [neckFn, bentSquare_eq_sq (by linarith), heightCutoff_eq_one (by linarith),
      paneCos_eq_cos_arg (by linarith), mul_one] at hle
    obtain ⟨y, hy, e⟩ := exists_tubeCoords (x₁ := pairPlace j q.2) hv
      (Complex.abs_arg_le_pi q.1) (by linarith)
    exact hq' ⟨y, hy, by rw [comp_apply, e, coordPoint_coords j (by linarith)]⟩

/-- **The tube about the axis of the places.** -/
theorem isNeckChart_straightDip (j : ℕ) :
    IsNeckChart j (straightDipChart j) (paneFn j neckFn) (paneFn j straightDipFn)
      (-parallelSign j) := by
  have hbd : ∀ {y : R3}, y ∈ ball (0 : R3) (11 / 10) → |straightCoords y 0| ≤ 6 := fun {y} hy => by
    rw [straightCoords_apply]
    exact ((tubeCoords_bounds hy).2.trans (by norm_num)).le
  have hval : ∀ y ∈ ball (0 : R3) (11 / 10), paneFn j neckFn (coordPoint j (straightCoords y)) =
      -parallelSign j * ((5 / 3 * (y 1 * tubeScale (y 0))) ^ 2 - y 0 ^ 2 -
        Real.cos (tubeAngle (y 2 * tubeScale (y 0)))) := fun y hy => by
    have h0 := (tubeCoords_bounds hy).2
    set v := 5 / 3 * (y 1 * tubeScale (y 0)) with hv
    have h2 : v ^ 2 ≤ 9 := by nlinarith [sq_abs v, abs_nonneg v]
    rw [paneFn_coordPoint j _ (hbd hy), neckFn, paneCos_paneBase_height (hbd hy)]
    simp [straightCoords_apply, ← hv, bentSquare_eq_sq (show v ^ 2 ≤ 49 / 4 by linarith),
      heightCutoff_eq_one h2, Real.cos_add]
    ring
  have hdip : ∀ y ∈ ball (0 : R3) (11 / 10),
      paneFn j straightDipFn (coordPoint j (straightCoords y)) =
      paneFn j neckFn (coordPoint j (straightCoords y)) + -parallelSign j * neckDip (y 0) :=
    fun y hy => by
      rw [paneFn_coordPoint j _ (hbd hy), paneFn_coordPoint j _ (hbd hy), straightDipFn]
      simp [straightCoords_apply]
      ring
  refine isNeckChart_coords (c := Real.pi) (U := unbentSet)
    (k := fun y => -parallelSign j * (25 / 9 * (1 + y 0 ^ 2)))
    (contDiff_paneFn j contDiff_neckFn) (contDiff_paneFn j contDiff_straightDipFn)
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.swap (0 : Fin 3) 1)).contDiff.comp contDiff_tubeCoords |>.add contDiff_const)
    (fun a b e => injective_tubeCoords (LinearIsometryEquiv.injective _ (add_right_cancel e)))
    (fun y => ?_) (fun y hy => ?_) (neg_ne_zero.2 (parallelSign_ne_zero j))
    isOpen_unbentSet (differentiable_axisFactor _) (fun y => ?_) (fun y hy => ?_)
    (fun y hy hyU => ?_) (fun q hq hq' => ?_)
  · rw [show straightCoords = fun y => ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.swap (0 : Fin 3) 1)).toContinuousLinearEquiv ∘ tubeCoords) y + !₂[0, 0, Real.pi]
      from rfl, fderiv_add_const, ContinuousLinearEquiv.comp_fderiv]
    exact (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)).bijective.comp
      (bijective_fderiv_tubeCoords y)
  · rw [straightCoords_apply]
    refine ⟨(tubeCoords_bounds hy).2, (tubeCoords_bounds hy).1, ?_⟩
    rw [show (!₂[5 / 3 * (y 1 * tubeScale (y 0)), y 0,
        Real.pi + tubeAngle (y 2 * tubeScale (y 0))] : R3) 2 - Real.pi =
      tubeAngle (y 2 * tubeScale (y 0)) by simp]
    exact abs_tubeAngle_lt _
  · rw [← mul_assoc, neg_mul_neg, parallelSign_mul_self, one_mul]
    positivity
  · constructor
    · rw [hval y hy.2, sq_sub_cos_tubeCoords hy.1]
      ring
    · rw [hdip y hy.2, hval y hy.2, sq_sub_cos_tubeCoords hy.1, neckDip]
      unfold tubeModelFn discsModelFn
      ring
  · have hy' : y ∈ ball (0 : R3) (11 / 10) := by rw [mem_ball_zero_iff]; linarith
    obtain ⟨h1, h2, h3⟩ := pos_of_bent hy hyU
    refine ⟨?_, h1.ne', ?_, h2.ne'⟩
    · rw [hval y hy']
      exact mul_ne_zero (neg_ne_zero.2 (parallelSign_ne_zero j)) h3.ne'
    · rw [hdip y hy', hval y hy', ← mul_add]
      exact mul_ne_zero (neg_ne_zero.2 (parallelSign_ne_zero j))
        (add_pos_of_pos_of_nonneg h3 (neckDip_nonneg _)).ne'
  · refine agree_of_add_eq (s := -parallelSign j) (g := fun p => neckDip (pairPlace j p.2))
      (contDiff_paneFn j contDiff_neckFn)
      (contDiff_neckDip.comp ((contDiff_pairPlace j).comp contDiff_snd))
      (fun p => by simp only [paneFn, straightDipFn]; ring) (fun p => neckDip_nonneg _) ?_
    by_contra hne
    have hu : |pairPlace j q.2| < 4 / 5 := lt_of_not_ge fun h => hne (neckDip_eq_zero h)
    have hle : 0 ≤ neckFn (paneHeight q.1) (pairPlace j q.2) q.1 := by
      rcases hq with h | h
      · exact (paneFn_eq_zero_iff.1 h.1).ge
      · have := paneFn_eq_zero_iff.1 h.1
        rw [straightDipFn] at this
        linarith [neckDip_nonneg (pairPlace j q.2)]
    have husq : pairPlace j q.2 ^ 2 < 16 / 25 := by
      nlinarith [sq_abs (pairPlace j q.2), abs_nonneg (pairPlace j q.2)]
    rw [neckFn] at hle
    have hsq : paneHeight q.1 ^ 2 < 2 := by
      by_contra hc
      have hM := le_bentSquare (a := 2) (by norm_num) (not_lt.1 hc)
      obtain ⟨c1, c2⟩ := heightCutoff_mem (paneHeight q.1)
      nlinarith [abs_le.1 (abs_paneCos_le_one q.1)]
    rw [bentSquare_eq_sq (by linarith), heightCutoff_eq_one (by linarith), mul_one] at hle
    have hh : |paneHeight q.1| ≤ 6 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
    have hh' : |paneHeight (-q.1)| ≤ 6 := by rwa [paneHeight_neg]
    have hcos : Real.cos (Complex.arg (-q.1)) = -paneCos q.1 := by
      rw [← paneCos_eq_cos_arg hh', paneCos_neg]
    obtain ⟨y, hy, e⟩ := exists_tubeCoords (x₁ := paneHeight q.1) hu
      (Complex.abs_arg_le_pi (-q.1)) (by linarith)
    refine hq' ⟨y, hy, ?_⟩
    have e0 : y 0 = pairPlace j q.2 := congrArg (fun p : R3 => p 0) e
    have e1 : 5 / 3 * (y 1 * tubeScale (y 0)) = paneHeight q.1 :=
      congrArg (fun p : R3 => p 1) e
    have e2 : tubeAngle (y 2 * tubeScale (y 0)) = Complex.arg (-q.1) :=
      congrArg (fun p : R3 => p 2) e
    rw [comp_apply, straightCoords_apply, e1, e2, e0]
    conv_rhs => rw [← coordPoint_coords j hh]
    refine Prod.ext ?_ (by simp [coordPoint, panePoint])
    simp only [coordPoint, panePoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [paneBase_add_pi, ← paneHeight_neg q.1, paneBase_height_arg hh', neg_neg,
      paneHeight_neg, paneBase_height_arg hh]

/-- **The tube along the angle of the round circle.** -/
theorem isNeckChart_pinch (j : ℕ) :
    IsNeckChart j (pinchChart j) (paneFn j roundFn) (paneFn j pinchedFn) (parallelSign j) := by
  have hb : ∀ {y : R3}, y ∈ ball (0 : R3) (11 / 10) →
      |y 1| < 3 ∧ |y 2| < 3 ∧ |y 0| < Real.pi := fun {y} hy => by
    have h : ∀ i, |y i| < 3 := fun i => lt_of_le_of_lt (PiLp.norm_apply_le y i)
      ((mem_ball_zero_iff.1 hy).trans (by norm_num))
    exact ⟨h 1, h 2, (h 0).trans Real.pi_gt_three⟩
  refine isNeckChart_coords (c := 0) (U := univ) (k := fun _ => parallelSign j)
    (contDiff_paneFn j contDiff_roundFn) (contDiff_paneFn j contDiff_pinchedFn)
    pinchCoords.contDiff pinchCoords.injective (fun y => ?_) (fun y hy => ?_)
    (parallelSign_ne_zero j) isOpen_univ (differentiable_const _) (fun y => ?_) (fun y hy => ?_)
    (fun y hy hyU => absurd (mem_univ y) hyU) (fun q hq hq' => ?_)
  · rw [show (pinchCoords : R3 → R3) = pinchCoords.toContinuousLinearEquiv from rfl,
      ContinuousLinearEquiv.fderiv]
    exact ContinuousLinearEquiv.bijective _
  · simpa [pinchCoords_apply] using hb hy
  · rw [parallelSign_mul_self]
    exact one_pos
  · obtain ⟨h1, h2, h0⟩ := hb hy.2
    have h6 : |pinchCoords y 0| ≤ 6 := by simp [pinchCoords_apply]; linarith
    obtain ⟨t1, t2⟩ := abs_lt.1 h0
    rw [paneFn_coordPoint j _ h6, paneFn_coordPoint j _ h6, roundFn, pinchedFn, pinchRadius,
      paneInner_eq_zero (norm_paneBase_height h6 _).1,
      arg_paneBase (level_mem_Icc h6) (by simpa [pinchCoords_apply] using ⟨t1, t2.le⟩)]
    simp [pinchCoords_apply, tubeModelFn, discsModelFn, parallelSign_ne_zero j]
    ring
  · refine agree_of_add_eq (s := parallelSign j) (g := fun p => 9 / 25 - pinchRadius p.1)
      (contDiff_paneFn j contDiff_roundFn)
      (contDiff_const.sub (contDiff_pinchRadius.comp contDiff_fst))
      (fun p => by simp only [paneFn, roundFn, pinchedFn]; ring)
      (fun p => sub_nonneg.2 (pinchRadius_le _)) ?_
    by_contra hne
    have ht : |Complex.arg q.1| < 4 / 5 := lt_of_not_ge fun h => hne (by
      simp [pinchRadius, discDrop_eq_zero h])
    have hle : pairPlace j q.2 ^ 2 + paneHeight q.1 ^ 2 ≤ 9 / 25 := by
      rcases hq with h | h
      · have := paneFn_eq_zero_iff.1 h.1
        rw [roundFn] at this
        linarith
      · have := paneFn_eq_zero_iff.1 h.1
        rw [pinchedFn] at this
        linarith [pinchRadius_le q.1]
    refine hq' ⟨!₂[Complex.arg q.1, paneHeight q.1, pairPlace j q.2], ?_, ?_⟩
    · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_R3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_abs (Complex.arg q.1), abs_nonneg (Complex.arg q.1)]
    · rw [comp_apply, pinchCoords_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact coordPoint_coords j (abs_le_of_sq_le_sq (by nlinarith) (by norm_num))

end FoamCat.KirbyColour

end
