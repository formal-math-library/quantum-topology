/-
The bent line carried to the new tube of a surgery.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Bend
import Canon.DefectTQFT.Proofs.RT.Surgery.TubeTrade
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The bent line in the new tube

A line at the angle `π` across the axis of a tube is bent off the axis, and the exchange of the
circles reads the bent line in the coordinates `(u, a, b)` of the new tube of a surgery: `u` is
the angle of the point `x + i bendHeight R x` of the old disc and `(a, b)` is the point
`-|x + i bendHeight R x|` of the new disc.  So the arc runs from the angle `π` down to `0`, never
back, along a circle of radius `R` in the middle, where it is framed by the disc.

## Main definitions

* `DefectTQFT.FRS.arcPlace R`, `DefectTQFT.FRS.arcFraming R`: the arc and its framing.
* `DefectTQFT.FRS.tubePlace Sg`: the coordinates of the new tube.
* `DefectTQFT.FRS.piLine τ ρ A`: the ribbon on the line at the angle `π`.

## Main results

* `DefectTQFT.FRS.antitone_arcPlace_fst`, `DefectTQFT.FRS.deriv_arcPlace_fst_neg`: the angle of
  the arc falls.
* `DefectTQFT.FRS.exists_bentGraph`: a graph which is the line near the core has an equivalent one
  off the core, carried by the surgery to the part farther out and the bent arc.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Function Filter Real
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The bent line in the coordinates `(u, a, b)` of the new tube. -/
def arcPlace (R x : ℝ) : ℝ × ℝ × ℝ :=
  (Complex.arg ⟨x, bendHeight R x⟩, -‖(⟨x, bendHeight R x⟩ : ℂ)‖, 0)

/-- Its framing there. -/
def arcFraming (R x : ℝ) : ℝ × ℝ × ℝ :=
  let T := bendCutoff (x / R)
  let n := ‖(⟨x, bendHeight R x⟩ : ℂ)‖
  ((1 - T ^ 2) * x / n ^ 2, -((1 - T ^ 2) * bendHeight R x / n), -(n * T / R))

/-- The angle of `w`, which is smooth away from the lower half of the imaginary axis. -/
def arcAngle (w : ℂ) : ℝ :=
  π / 2 + Complex.arg (-Complex.I * w)

/-- The exchange of the circles in the coordinates of the two tubes. -/
def exchangePlace (q : ℝ × ℂ) : ℝ × ℝ × ℝ :=
  (arcAngle q.2, ‖q.2‖ * cos q.1, ‖q.2‖ * sin q.1)

variable {R ρ : ℝ}

theorem circleExp_arcAngle {w : ℂ} (hw : w ≠ 0) :
    Circle.exp (arcAngle w) = Circle.exp (Complex.arg w) := by
  have h1 := Complex.norm_mul_exp_arg_mul_I (-Complex.I * w)
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul] at h1
  refine Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)) ?_)
  simp only [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  rw [arcAngle, Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm, h1,
    show ((π / 2 : ℝ) : ℂ) = (π : ℂ) / 2 by push_cast; rfl, Complex.exp_pi_div_two_mul_I]
  simp [← mul_assoc]

theorem arcAngle_eq_arg {w : ℂ} (hw : w ≠ 0) (h : 0 ≤ w.im) :
    arcAngle w = Complex.arg w := by
  have h2 : |Complex.arg (-Complex.I * w)| ≤ π / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.2 (by simpa using h)
  have h3 := Complex.arg_nonneg_iff.2 h
  refine Circle.exp_injOn_Icc (a := 0) (b := π) (by linarith [pi_pos]) ?_
    ⟨h3, Complex.arg_le_pi w⟩ (circleExp_arcAngle hw)
  constructor <;> simp only [arcAngle] <;> linarith [abs_le.1 h2, pi_pos]

theorem contDiffAt_arcAngle {w : ℂ} (hw : -Complex.I * w ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ arcAngle w := by
  have h : ContDiffAt ℝ ∞ (fun z => Complex.log (-Complex.I * z)) w :=
    ((analyticAt_clog hw).restrictScalars (𝕜 := ℝ)).contDiffAt.comp w
      (contDiff_const.mul contDiff_id).contDiffAt
  exact contDiffAt_const.add ((Complex.imCLM.contDiff.contDiffAt.comp w h).congr_of_eventuallyEq
    (Eventually.of_forall fun z => (Complex.log_im _).symm))

theorem hasDerivAt_arcAngle {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t)
    (hw : -Complex.I * f t ∈ Complex.slitPlane) :
    HasDerivAt (fun t => arcAngle (f t)) ((f' / f t).im) t := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    ((hf.const_mul (-Complex.I)).clog_real hw)
  rw [mul_div_mul_left _ _ (neg_ne_zero.2 Complex.I_ne_zero)] at h
  exact (h.const_add (π / 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => by simp [arcAngle, Complex.log_im])

theorem contDiffAt_exchangePlace {q : ℝ × ℂ} (hw : -Complex.I * q.2 ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ exchangePlace q := by
  have h0 : q.2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hw (by rw [h, mul_zero])
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ‖q.2‖) q :=
    contDiffAt_snd.norm ℝ h0
  exact ((contDiffAt_arcAngle hw).comp q contDiffAt_snd).prodMk
    ((hn.mul (contDiff_cos.contDiffAt.comp q contDiffAt_fst)).prodMk
      (hn.mul (contDiff_sin.contDiffAt.comp q contDiffAt_fst)))

/-- The exchange of the circles, read through the coordinates. -/
theorem exchangeCircles_eq {q : ℝ × ℂ} (hw : q.2 ≠ 0) :
    Canon.exchangeCircles (Circle.exp q.1, q.2) =
      (Circle.exp (exchangePlace q).1, ⟨(exchangePlace q).2.1, (exchangePlace q).2.2⟩) := by
  refine Prod.ext (circleExp_arcAngle hw).symm ?_
  apply Complex.ext <;>
    simp [Canon.exchangeCircles, exchangePlace, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

/-- The bent line avoids the lower half of the imaginary axis. -/
theorem neg_I_mul_bendLine_mem (hR : 0 < R) (x : ℝ) :
    -Complex.I * (⟨x, bendHeight R x⟩ : ℂ) ∈ Complex.slitPlane := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine Or.inl ?_
    have h0 : bendCutoff 0 = 1 := bendCutoff_of_abs_le (by norm_num)
    simp [bendHeight, h0, hR]
  · exact Or.inr (by simp [hx])

theorem bendLine_ne_zero (hR : 0 < R) (x : ℝ) : (⟨x, bendHeight R x⟩ : ℂ) ≠ 0 := fun h =>
  Complex.slitPlane_ne_zero (neg_I_mul_bendLine_mem hR x) (by rw [h, mul_zero])

theorem arcPlace_eq (hR : 0 < R) (x : ℝ) :
    arcPlace R x = exchangePlace (π, ⟨x, bendHeight R x⟩) := by
  simp [arcPlace, exchangePlace, arcAngle_eq_arg (bendLine_ne_zero hR x) (bendHeight_mem hR x).1]

theorem contDiff_bendLine (hR : 0 < R) :
    ContDiff ℝ ∞ fun x => (⟨x, bendHeight R x⟩ : ℂ) := by
  have e : (fun x => (⟨x, bendHeight R x⟩ : ℂ)) =
      fun x : ℝ => (x : ℂ) + (bendHeight R x) • Complex.I :=
    funext fun x => by apply Complex.ext <;> simp
  rw [e]
  exact Complex.ofRealCLM.contDiff.add ((contDiff_bendHeight hR).smul contDiff_const)

theorem contDiff_arcPlace (hR : 0 < R) : ContDiff ℝ ∞ (arcPlace R) := by
  rw [funext (arcPlace_eq hR)]
  exact contDiff_iff_contDiffAt.2 fun x => (contDiffAt_exchangePlace
    (q := (π, ⟨x, bendHeight R x⟩)) (neg_I_mul_bendLine_mem hR x)).comp x
      (f := fun x => (π, (⟨x, bendHeight R x⟩ : ℂ)))
      (contDiffAt_const.prodMk (contDiff_bendLine hR).contDiffAt)

theorem norm_bendLine_of_le_abs (hR : 0 < R) {x : ℝ} (h : 4 / 5 * R ≤ |x|) :
    bendCutoff (x / R) = 0 ∧ bendHeight R x = 0 ∧ ‖(⟨x, bendHeight R x⟩ : ℂ)‖ = |x| := by
  have hT : bendCutoff (x / R) = 0 := bendCutoff_of_le_abs (by
    rw [abs_div, abs_of_pos hR, le_div_iff₀ hR]
    exact h)
  have hh : bendHeight R x = 0 := by simp [bendHeight, hT]
  refine ⟨hT, hh, ?_⟩
  rw [Complex.norm_eq_sqrt_sq_add_sq, hh, zero_pow two_ne_zero, add_zero, sqrt_sq_eq_abs]

theorem arcPlace_of_le (hR : 0 < R) {x : ℝ} (h : 4 / 5 * R ≤ x) :
    arcPlace R x = (0, -x, 0) ∧ arcFraming R x = (1 / x, 0, 0) := by
  have hx : 0 < x := (by positivity : (0 : ℝ) < 4 / 5 * R).trans_le h
  obtain ⟨hT, hh, hn⟩ := norm_bendLine_of_le_abs hR (h.trans (le_abs_self x))
  rw [abs_of_pos hx] at hn
  refine ⟨?_, ?_⟩
  · rw [arcPlace, hn, hh, show (⟨x, 0⟩ : ℂ) = (x : ℂ) from rfl,
      Complex.arg_ofReal_of_nonneg hx.le]
  · simp only [arcFraming, hn]
    simp [hh, hT]
    field_simp

theorem arcPlace_of_ge (hR : 0 < R) {x : ℝ} (h : x ≤ -(4 / 5 * R)) :
    arcPlace R x = (π, x, 0) ∧ arcFraming R x = (1 / x, 0, 0) := by
  have hx : x < 0 := h.trans_lt (neg_lt_zero.2 (by positivity))
  obtain ⟨hT, hh, hn⟩ := norm_bendLine_of_le_abs hR ((le_neg.1 h).trans (neg_le_abs x))
  rw [abs_of_neg hx] at hn
  refine ⟨?_, ?_⟩
  · rw [arcPlace, hn, hh, show (⟨x, 0⟩ : ℂ) = (x : ℂ) from rfl,
      Complex.arg_ofReal_of_neg hx, neg_neg]
  · simp only [arcFraming, hn]
    simp [hh, hT]
    field_simp

theorem norm_bendLine_middle (hR : 0 < R) {x : ℝ} (h : |x| ≤ 3 / 5 * R) :
    ‖(⟨x, bendHeight R x⟩ : ℂ)‖ = R := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, bendHeight_middle hR h,
    sq_sqrt (by nlinarith [sq_abs x, abs_nonneg x]), add_sub_cancel, sqrt_sq hR.le]

theorem arcPlace_middle (hR : 0 < R) {x : ℝ} (h : |x| ≤ 3 / 5 * R) :
    arcPlace R x = (arccos (x / R), -R, 0) ∧ arcFraming R x = (0, 0, -1) := by
  have hn := norm_bendLine_middle hR h
  have hT : bendCutoff (x / R) = 1 := bendCutoff_of_abs_le (by
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
    exact h)
  refine ⟨?_, ?_⟩
  · rw [arcPlace, Complex.arg_of_im_nonneg_of_ne_zero (bendHeight_mem hR x).1
      (bendLine_ne_zero hR x), hn]
  · simp [arcFraming, hn, hT, hR.ne']

theorem neg_arcPlace_snd_mem (hR : 0 < R) {x : ℝ} (h : |x| ≤ 4 / 5 * R) :
    -(arcPlace R x).2.1 ∈ Icc (3 / 5 * R) R := by
  simp only [arcPlace, neg_neg]
  refine ⟨le_norm_bendLine hR x, ?_⟩
  obtain ⟨hT0, hT1⟩ := bendCutoff_mem (x / R)
  have hq := sub_sq_mul_bendCutoff_pos hR x
  rw [Complex.norm_eq_sqrt_sq_add_sq, sqrt_le_left hR.le, bendHeight, mul_pow, sq_sqrt hq.le]
  set T := bendCutoff (x / R)
  have hx : x ^ 2 ≤ 16 / 25 * R ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  have hd : 1 - T ^ 3 ≤ 3 / 2 * (1 - T ^ 2) := by nlinarith [mul_nonneg hT0 (sub_nonneg.2 hT1)]
  have h2 : x ^ 2 * (1 - T ^ 3) ≤ 16 / 25 * R ^ 2 * (3 / 2 * (1 - T ^ 2)) :=
    mul_le_mul hx hd (by nlinarith [mul_nonneg hT0 hT0]) (by positivity)
  nlinarith [mul_nonneg (sq_nonneg R) (show 0 ≤ 1 - T ^ 2 by nlinarith)]

theorem mul_deriv_bendCutoff_nonpos (s : ℝ) : s * deriv bendCutoff s ≤ 0 := by
  have h : HasDerivAt bendCutoff
      (deriv smoothTransition ((16 / 25 - s ^ 2) * (25 / 7)) * (-(50 / 7) * s)) s := by
    refine HasDerivAt.comp s (h₂ := smoothTransition)
      ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt ?_
    exact (((hasDerivAt_pow 2 s).const_sub _).mul_const _).congr_deriv (by ring)
  rw [h.deriv]
  nlinarith [mul_nonneg (mul_self_nonneg s)
    (smoothTransition.monotone.deriv_nonneg (x := (16 / 25 - s ^ 2) * (25 / 7)))]

/-- The slope of the angle of the arc. -/
theorem exists_hasDerivAt_arcPlace_fst (hR : 0 < R) (x : ℝ) :
    ∃ d, HasDerivAt (fun x => (arcPlace R x).1) d x ∧ d ≤ 0 ∧
      (bendCutoff (x / R) ≠ 0 → d < 0) := by
  have hq := sub_sq_mul_bendCutoff_pos hR x
  set T := bendCutoff (x / R) with hTdef
  set T' := deriv bendCutoff (x / R) / R
  have hT : HasDerivAt (fun x => bendCutoff (x / R)) T' x :=
    ((contDiff_bendCutoff.differentiable (by simp) _).hasDerivAt.comp x
      ((hasDerivAt_id' x).div_const R)).congr_deriv (by simp [T', div_eq_mul_inv])
  set q := R ^ 2 - x ^ 2 * T
  have hh := hT.mul ((((hasDerivAt_pow 2 x).mul hT).const_sub (R ^ 2)).sqrt hq.ne')
  set h' := T' * √q + T * (-((2 : ℕ) * x ^ 1 * T + x ^ 2 * T') / (2 * √q))
  have hh' : HasDerivAt (bendHeight R) h' x := hh
  have hp : HasDerivAt (fun x => (⟨x, bendHeight R x⟩ : ℂ)) (1 + h' • Complex.I) x := by
    have e : (fun x => (⟨x, bendHeight R x⟩ : ℂ)) =
        fun x : ℝ => (x : ℂ) + (bendHeight R x) • Complex.I :=
      funext fun x => by apply Complex.ext <;> simp
    rw [e]
    exact ((hasDerivAt_id x).ofReal_comp.congr_deriv Complex.ofReal_one).add
      (hh'.smul_const Complex.I)
  set n2 := Complex.normSq ⟨x, bendHeight R x⟩
  have hn : 0 < n2 := Complex.normSq_pos.2 (bendLine_ne_zero hR x)
  have key : (x * h' - bendHeight R x) * √q =
      x * T' * (R ^ 2 - 3 / 2 * x ^ 2 * T) - T * R ^ 2 := by
    have hs := sq_sqrt hq.le
    have hs0 := (sqrt_pos.2 hq).ne'
    rw [show bendHeight R x = T * √q from rfl]
    simp only [h']
    field_simp
    rw [hs]
    simp only [q]
    push_cast
    ring
  have hxT : x * T' ≤ 0 := by
    have := mul_deriv_bendCutoff_nonpos (x / R)
    rw [show x * T' = x / R * deriv bendCutoff (x / R) by simp only [T']; ring]
    exact this
  have hpos : 0 ≤ R ^ 2 - 3 / 2 * x ^ 2 * T := by
    rcases le_or_gt |x| (4 / 5 * R) with hx | hx
    · nlinarith [sq_abs x, abs_nonneg x, (bendCutoff_mem (x / R)).1, (bendCutoff_mem (x / R)).2,
        mul_le_mul_of_nonneg_left (bendCutoff_mem (x / R)).2 (sq_nonneg x)]
    · simp only [hTdef, (norm_bendLine_of_le_abs hR hx.le).1]
      nlinarith
  have hTR : 0 ≤ T * R ^ 2 := mul_nonneg (bendCutoff_mem _).1 (sq_nonneg R)
  refine ⟨(x * h' - bendHeight R x) / n2, ?_, ?_, fun hT0 => ?_⟩
  · refine ((hasDerivAt_arcAngle hp (neg_I_mul_bendLine_mem hR x)).congr_deriv ?_
      ).congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp [arcPlace_eq hR, exchangePlace])
    simp [Complex.div_im, n2]
    ring
  · refine div_nonpos_of_nonpos_of_nonneg (le_of_mul_le_mul_right ?_ (sqrt_pos.2 hq)) hn.le
    rw [key, zero_mul]
    nlinarith
  · refine div_neg_of_neg_of_pos (lt_of_mul_lt_mul_right ?_ (sqrt_nonneg q)) hn
    rw [key, zero_mul]
    have : 0 < T * R ^ 2 := mul_pos ((bendCutoff_mem _).1.lt_of_ne' hT0) (pow_pos hR 2)
    nlinarith

/-- The angle falls, strictly between its two constant parts. -/
theorem antitone_arcPlace_fst (hR : 0 < R) : Antitone fun x => (arcPlace R x).1 := by
  refine antitone_of_deriv_nonpos (fun x => ?_) fun x => ?_
  · obtain ⟨d, hd, -⟩ := exists_hasDerivAt_arcPlace_fst hR x
    exact hd.differentiableAt
  · obtain ⟨d, hd, hd', -⟩ := exists_hasDerivAt_arcPlace_fst hR x
    rwa [hd.deriv]

theorem deriv_arcPlace_fst_neg (hR : 0 < R) {x : ℝ} (h : bendCutoff (x / R) ≠ 0) :
    deriv (fun x => (arcPlace R x).1) x < 0 := by
  obtain ⟨d, hd, -, hd'⟩ := exists_hasDerivAt_arcPlace_fst hR x
  rw [hd.deriv]
  exact hd' h

/-- The bend, then the exchange of the circles, in the coordinates of the two tubes. -/
def bendPlace (R ρ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  exchangePlace (bendCover R ρ (q.1, ⟨q.2.1, q.2.2⟩))

theorem contDiffAt_bendPlace (hR : 0 < R) (x : ℝ) :
    ContDiffAt ℝ ∞ (bendPlace R ρ) (π, x, 0) := by
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, (⟨q.2.1, q.2.2⟩ : ℂ)) :=
    contDiff_fst.prodMk ((Complex.equivRealProdCLM.symm.contDiff).comp contDiff_snd)
  have hm : -Complex.I * (bendCover R ρ (π, ⟨x, 0⟩)).2 ∈ Complex.slitPlane := by
    rw [bendCover_line]
    exact neg_I_mul_bendLine_mem hR x
  exact (contDiffAt_exchangePlace hm).comp (π, x, (0 : ℝ))
    ((contDiff_bendCover hR).comp hc).contDiffAt

/-- The tangent of the line goes to the tangent of the arc. -/
theorem fderiv_bendPlace_tangent (hR : 0 < R) (x : ℝ) :
    fderiv ℝ (bendPlace R ρ) (π, x, 0) (0, 1, 0) = deriv (arcPlace R) x := by
  have h := ((contDiffAt_bendPlace (ρ := ρ) hR x).differentiableAt (by simp)).hasFDerivAt
  refine ((h.comp_hasDerivAt x (f := fun s : ℝ => (π, s, (0 : ℝ)))
    ((hasDerivAt_const x π).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x 0)))
      ).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).deriv.symm
  simp [bendPlace, bendCover_line, arcPlace_eq hR]

/-- The framing of the line goes to the framing of the arc. -/
theorem fderiv_bendPlace_framing (hR : 0 < R) (hρ : 0 < ρ) (x : ℝ) :
    fderiv ℝ (bendPlace R ρ) (π, x, 0) (0, 0, 1) = arcFraming R x := by
  have h := ((contDiffAt_bendPlace (ρ := ρ) hR x).differentiableAt (by simp)).hasFDerivAt
  have h1 := h.comp_hasDerivAt (0 : ℝ) (f := fun t : ℝ => (π, x, t))
    ((hasDerivAt_const 0 π).prodMk ((hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0)))
  refine h1.unique ?_
  set T := bendCutoff (x / R) with hTdef
  set y : ℝ → ℝ := fun t => t + (bendHeight R x - R * T * sin (T / R * t)) with hy
  have he : (fun t : ℝ => bendPlace R ρ (π, x, t)) =ᶠ[𝓝 0]
      fun t => exchangePlace (π + T / R * t, ⟨x, y t⟩) :=
    (bendCover_line_eventually hρ x).fun_comp exchangePlace
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  have hs : HasDerivAt (fun t : ℝ => sin (T / R * t)) (T / R) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (T / R)).sin
  have hy' : HasDerivAt y (1 - T ^ 2) 0 := by
    refine ((hasDerivAt_id' (0 : ℝ)).add ((hs.const_mul (R * T)).const_sub _)).congr_deriv ?_
    field_simp
    ring
  have hy0 : y 0 = bendHeight R x := by simp [hy]
  have hw : HasDerivAt (fun t => (⟨x, y t⟩ : ℂ)) ((1 - T ^ 2) • Complex.I) 0 := by
    refine ((hy'.smul_const Complex.I).const_add (x : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    apply Complex.ext <;> simp
  have hθ : HasDerivAt (fun t : ℝ => π + T / R * t) (T / R) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (T / R)).const_add π
  have hn0 : x ^ 2 + y 0 ^ 2 ≠ 0 := by
    intro e
    refine bendLine_ne_zero hR x (Complex.ext ?_ ?_)
    · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (y 0), sq_nonneg x])
    · rw [← hy0]
      exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (y 0), sq_nonneg x])
  have hnorm : HasDerivAt (fun t => ‖(⟨x, y t⟩ : ℂ)‖)
      ((1 - T ^ 2) * bendHeight R x / ‖(⟨x, bendHeight R x⟩ : ℂ)‖) 0 := by
    simp only [Complex.norm_eq_sqrt_sq_add_sq]
    refine (((hy'.pow 2).const_add (x ^ 2)).sqrt hn0).congr_deriv ?_
    rw [← hy0]
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    field_simp
    ring
  have ha := hasDerivAt_arcAngle hw (by rw [hy0]; exact neg_I_mul_bendLine_mem hR x)
  refine (ha.prodMk ((hnorm.mul hθ.cos).prodMk (hnorm.mul hθ.sin))).congr_deriv ?_
  simp only [arcFraming, ← hTdef, hy0]
  refine Prod.ext ?_ (Prod.ext (by simp) (by simp; ring))
  rw [Complex.div_im, Complex.smul_re, Complex.smul_im]
  simp [Complex.sq_norm]

variable {C : Type u} [Category.{v} C]

/-- The image of pushed points is pushed by the composite. -/
theorem map_pushPoint_image {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] {j : X → Y} {φ : ℝ × ℝ × ℝ → X}
    {S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)}
    (hj : ∀ w ∈ S, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (φ w.1))
    (hφ : ∀ w ∈ S, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ w.1) :
    BordismFigure.map j (pushPoint φ '' S, ∅) = (pushPoint (j ∘ φ) '' S, ∅) := by
  refine Prod.ext ?_ (image_empty _)
  exact (image_image _ _ _).trans (image_congr fun w hw => map_pushPoint w (hj w hw) (hφ w hw))

variable [MonoidalCategory C] [RightRigidCategory C]
  {P Q : DecoratedSurface C} {W : BordismB P.surface Q.surface} {τ : Circle × ℂ → W.carrier}

/-- The coordinates of the new tube, an angle and a point of the disc. -/
def tubePlace (Sg : RT.TubeSurgery W τ) (p : ℝ × ℝ × ℝ) : Sg.manifold.carrier :=
  Sg.newTube (Circle.exp p.1, ⟨p.2.1, p.2.2⟩)

/-- The line at the angle `π` as a ribbon directed to decreasing `x`, framed by `i`. -/
def piLine (τ : Circle × ℂ → W.carrier) (ρ : ℝ) (A : C) :
    Set (Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  pushPoint (fun p : ℝ × ℝ × ℝ => τ (Circle.exp p.1, ⟨p.2.1, p.2.2⟩)) ''
    {z | ∃ x ∈ Icc (-ρ) ρ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = ((π, x, 0), (0, -a, 0), (0, c, b), A)}

/-- **The bent graph.**  A graph whose part within `ρ` of the core is the line at the angle `π`
has an equivalent one off the core, carried by the surgery to its part farther out and the bent
arc. -/
theorem exists_bentGraph (he : Topology.IsOpenEmbedding τ)
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ τ)
    (hint : ∀ p, (𝓡∂ (2 + 1)).IsInteriorPoint (τ p)) (Sg : RT.TubeSurgery W τ)
    (T : CobordismGraph (S := P) (S' := Q) W) {ρ : ℝ} (hρ : 0 < ρ) (A : C)
    (hline : {z ∈ T.figure.1 | z.1 ∈ τ '' (univ ×ˢ Metric.closedBall 0 ρ)} = piLine τ ρ A)
    (hcoupons : ∀ w ∈ T.figure.2, ∀ q, w.1 q ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ))
    (hends : Disjoint (τ '' (univ ×ˢ Metric.closedBall 0 ρ))
      (W.inEnd '' univ ∪ W.outEnd '' univ)) :
    ∃ R₀ > 0, ∀ R ∈ Ioc 0 R₀, ∀ n : ℤ,
      ∃ T₀ : CobordismGraph (S := P) (S' := Q) W,
        (⟨W, T, n⟩ : DecoratedCobordism P Q).IsDiffeomorphic ⟨W, T₀, n⟩ ∧
        Disjoint (Canon.coreCircle τ) T₀.support ∧
        T₀.figure.map Sg.carry =
          BordismFigure.map Sg.carry ({z ∈ T.figure.1 |
            z.1 ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ)}, T.figure.2) ⊔
          (pushPoint (tubePlace Sg) '' {z | ∃ x ∈ Icc (-ρ) ρ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ),
            ∃ c : ℝ, z = (arcPlace R x, (-a) • deriv (arcPlace R) x,
              b • arcFraming R x + c • deriv (arcPlace R) x, A)}, ∅) := by
  obtain ⟨R₀, hR₀, hR₀ρ, hsmall⟩ := exists_bendRadius hρ
  refine ⟨R₀, hR₀, fun R hR n => ?_⟩
  have hR' := hsmall R hR
  have hR0 : 0 < R := hR.1
  obtain ⟨H, hH, hHτ, hHoff⟩ := RT.exists_tubeDiffeo he hl hint (contMDiff_bend (ρ := ρ) hR0)
    (bijective_bend hR0 hρ hR') (bijective_mfderiv_bend hR0 hρ hR')
    (fun p hp => bend_eq_self hR0 (hR.2.trans hR₀ρ) hp)
  set K := τ '' (univ ×ˢ Metric.closedBall (0 : ℂ) ρ)
  have hK : IsClosed K :=
    ((isCompact_univ.prod (isCompact_closedBall 0 ρ)).image he.continuous).isClosed
  have hcK : Canon.coreCircle τ ⊆ K := by
    rintro _ ⟨z, rfl⟩
    exact ⟨(z, 0), ⟨mem_univ _, Metric.mem_closedBall_self hρ.le⟩, rfl⟩
  have hHid : ∀ x ∉ K, ∀ᶠ y in 𝓝 x, H y = y := fun x hx =>
    eventually_of_mem (hK.isOpen_compl.mem_nhds hx) hHoff
  let χ : ℝ × ℝ × ℝ → W.carrier := fun p => τ (Circle.exp p.1, ⟨p.2.1, p.2.2⟩)
  have hχ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ :=
    (hl.contMDiff.comp ((contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
      ((Complex.equivRealProdCLM.symm.contDiff).comp contDiff_snd).contMDiff)).mdifferentiable
        (by simp)
  -- the places of the line in the tube after the bend
  have hplace : ∀ q : ℝ × ℝ × ℝ, H (χ q) =
      τ (Circle.exp (bendCover R ρ (q.1, ⟨q.2.1, q.2.2⟩)).1,
        (bendCover R ρ (q.1, ⟨q.2.1, q.2.2⟩)).2) := fun q => by
    rw [hHτ]
    exact congrArg τ (cover_bendCover (R := R) (ρ := ρ) (q.1, ⟨q.2.1, q.2.2⟩)).symm
  have hoff : ∀ x : ℝ, H (χ (π, x, 0)) ∉ Canon.coreCircle τ := by
    rintro x ⟨z, hz⟩
    rw [hplace, bendCover_line] at hz
    exact bendLine_ne_zero hR0 x (congrArg Prod.snd (he.injective hz)).symm
  have hdH : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H := H.mdifferentiable (by simp)
  have hdc : ∀ {x}, x ∉ Canon.coreCircle τ →
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Sg.carry x := fun hx =>
    (Sg.isLocalDiffeomorphAt_carry _ hx).mdifferentiableAt (by simp)
  have hcarried : ∀ x : ℝ, (fun q => Sg.carry (H (χ q))) =ᶠ[𝓝 (π, x, 0)]
      fun q => tubePlace Sg (bendPlace R ρ q) := fun x => by
    have hc : ContinuousAt
        (fun q : ℝ × ℝ × ℝ => (bendCover R ρ (q.1, ⟨q.2.1, q.2.2⟩)).2) (π, x, 0) :=
      ((continuous_snd.comp (contDiff_bendCover hR0).continuous).comp
        (continuous_fst.prodMk ((Complex.equivRealProdCLM.symm.continuous).comp
          continuous_snd))).continuousAt
    have h0 : (bendCover R ρ (π, (⟨x, 0⟩ : ℂ))).2 ≠ 0 := by
      rw [bendCover_line]
      exact bendLine_ne_zero hR0 x
    filter_upwards [hc.eventually_ne h0] with q hq
    rw [hplace, Sg.carry_tube _ _ hq, exchangeCircles_eq hq]
    rfl
  have hpush : ∀ x : ℝ, ∀ a b c : ℝ,
      pushPoint (fun q => Sg.carry (H (χ q))) ((π, x, 0), (0, -a, 0), (0, c, b), A) =
        pushPoint (tubePlace Sg) (arcPlace R x, (-a) • deriv (arcPlace R) x,
          b • arcFraming R x + c • deriv (arcPlace R) x, A) := fun x a b c => by
    have hp : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) :=
      (Sg.isLocalDiffeomorph_newTube.contMDiff.comp
        ((contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
          ((Complex.equivRealProdCLM.symm.contDiff).comp contDiff_snd).contMDiff)).mdifferentiable
            (by simp)
    rw [pushPoint_congr _ (hcarried x)]
    refine (pushPoint_comp _ (hp _)
      ((contDiffAt_bendPlace hR0 x).differentiableAt (by simp))).trans ?_
    have e1 : bendPlace R ρ (π, x, 0) = arcPlace R x := by
      simp [bendPlace, bendCover_line, arcPlace_eq hR0]
    have e2 : ((0 : ℝ), -a, (0 : ℝ)) = (-a) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by simp
    have e3 : ((0 : ℝ), c, b) =
        b • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) + c • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by simp
    simp only [e1, e2, e3, map_add, map_smul, fderiv_bendPlace_tangent hR0 x,
      fderiv_bendPlace_framing hR0 hρ x]
  refine ⟨T.map H hH, DecoratedCobordism.isDiffeomorphic_map ⟨W, T, n⟩ H hH, ?_, ?_⟩
  · rw [T.support_map, disjoint_left]
    rintro y hy ⟨x, hx, rfl⟩
    by_cases hxK : x ∈ K
    · have h0 : x ∈ ⋃ h, T.chart h '' (T.diagram.support ∩ openCube) := by
        rcases hx with (hx | ⟨y, -, rfl⟩) | ⟨y, -, rfl⟩
        · exact hx
        · exact absurd (mem_image_of_mem _ (mem_univ y)) fun h =>
            disjoint_left.1 hends hxK (Or.inl h)
        · exact absurd (mem_image_of_mem _ (mem_univ y)) fun h =>
            disjoint_left.1 hends hxK (Or.inr h)
      rw [T.iUnion_chart_image_support_eq] at h0
      rcases h0 with ⟨z, hz, rfl⟩ | h0
      · obtain ⟨_, ⟨s, -, a, -, b, -, c, rfl⟩, rfl⟩ := hline.le ⟨hz, hxK⟩
        exact hoff s hy
      · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 h0
        exact hcoupons w hw q hxK
    · rw [hHoff x hxK] at hy
      exact hxK (hcK hy)
  · have hsplit : T.figure = (({z ∈ T.figure.1 | z.1 ∉ K}, T.figure.2) :
        BordismFigure C W.carrier) ⊔ (piLine τ ρ A, ∅) := by
      rw [← hline]
      refine Prod.ext (Set.ext fun z => ?_) (union_empty _).symm
      exact ⟨fun hz => (em (z.1 ∈ K)).elim (fun h => Or.inr ⟨hz, h⟩) fun h => Or.inl ⟨hz, h⟩,
        fun hz => hz.elim And.left And.left⟩
    rw [T.figure_map]
    conv_lhs => rw [hsplit, BordismFigure.map_sup, BordismFigure.map_sup]
    refine congrArg₂ (· ⊔ ·) ?_ ?_
    · rw [BordismFigure.map_congr (f := H) (g := id)
        (T := (({z ∈ T.figure.1 | z.1 ∉ K}, T.figure.2) : BordismFigure C W.carrier))
        (fun z (hz : z ∈ {z ∈ T.figure.1 | z.1 ∉ K}) => hHid z.1 hz.2)
        (fun w hw q => hHoff _ (hcoupons w hw q)), figure_map_id]
    · rw [piLine, map_pushPoint_image (fun w _ => hdH _) (fun w _ => hχ _),
        map_pushPoint_image ?_ (fun w _ => (hdH _).comp _ (hχ _))]
      swap
      · rintro _ ⟨x, -, a, -, b, -, c, rfl⟩
        exact hdc (hoff x)
      refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
      · rintro ⟨_, ⟨x, hx, a, ha, b, hb, c, rfl⟩, rfl⟩
        exact ⟨_, ⟨x, hx, a, ha, b, hb, c, rfl⟩, (hpush x a b c).symm⟩
      · rintro ⟨_, ⟨x, hx, a, ha, b, hb, c, rfl⟩, rfl⟩
        exact ⟨_, ⟨x, hx, a, ha, b, hb, c, rfl⟩, hpush x a b c⟩

end DefectTQFT.FRS

end
