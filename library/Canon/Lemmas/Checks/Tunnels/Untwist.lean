/-
Homeomorphisms which turn and stretch the discs about a line.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Canon.Lemmas.Knot.RectSurface.Framed.Angle
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Turning and stretching the discs about a line

A curve which leaves a line tangentially may wind around it infinitely often.  Near its starting
point it is the graph of a function `ζ` over the line, with `‖ζ s‖` small against `s`.  It becomes a
straight line if every disc about the line is turned and stretched.  This can be done by a
homeomorphism which fixes the line and is smooth off it.

## Main definitions and results

* `Checks.Tunnels.twist μ ϑ`: the map which turns and stretches the discs.
* `Checks.Tunnels.IsTwisting μ ϑ`: the conditions under which it is a homeomorphism, and a local
  diffeomorphism off the line.
* `Checks.Tunnels.exists_isTwisting`: the map which makes a given curve straight.
-/

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Checks.Tunnels

/-- The primitive of the smooth transition that vanishes on the negative numbers. -/
def ramp (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.smoothTransition t

/-- Its derivative is the smooth transition. -/
theorem hasDerivAt_ramp (x : ℝ) : HasDerivAt ramp (Real.smoothTransition x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    Real.smoothTransition.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    Real.smoothTransition.continuous.continuousAt

/-- It is smooth. -/
theorem contDiff_ramp : ContDiff ℝ ∞ ramp := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_ramp x).differentiableAt, ?_⟩
  rw [show deriv ramp = Real.smoothTransition from funext fun x => (hasDerivAt_ramp x).deriv]
  exact Real.smoothTransition.contDiff

/-- It vanishes on the negative numbers. -/
theorem ramp_of_nonpos {x : ℝ} (hx : x ≤ 0) : ramp x = 0 := by
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_ge hx] at ht
  exact Real.smoothTransition.zero_of_nonpos ht.2

/-- It increases, at most as fast as the identity. -/
theorem ramp_sub_mem {x y : ℝ} (h : x ≤ y) : ramp y - ramp x ∈ Icc 0 (y - x) := by
  have h1 : ramp y - ramp x = ∫ t in x..y, Real.smoothTransition t :=
    intervalIntegral.integral_interval_sub_left
      (Real.smoothTransition.continuous.intervalIntegrable _ _)
      (Real.smoothTransition.continuous.intervalIntegrable _ _)
  rw [h1]
  refine ⟨intervalIntegral.integral_nonneg h fun t _ => Real.smoothTransition.nonneg t, ?_⟩
  have h2 := intervalIntegral.integral_mono_on h
    (Real.smoothTransition.continuous.intervalIntegrable (μ := MeasureTheory.volume) x y)
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) x y)
    fun t _ => Real.smoothTransition.le_one t
  simpa using h2

/-- The map of `ℝ × ℂ` that turns and stretches the discs `{s} × ℂ`, `s > 0`, inside the circle of
radius `s`.  Far inside, the angles change by `-ϑ s` and the radii approach their `1 - μ s`-th
powers, up to a factor. -/
def twist (μ ϑ : ℝ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, p.2 * Complex.exp ((μ p.1 * ramp (Real.log (p.1 / ‖p.2‖)) : ℝ) -
    (ϑ p.1 * Real.smoothTransition (Real.log (p.1 / ‖p.2‖)) : ℝ) * Complex.I))

/-- The amounts of stretching and turning are smooth for positive arguments. -/
structure IsTwisting (μ ϑ : ℝ → ℝ) : Prop where
  contDiffOn_left : ContDiffOn ℝ ∞ μ (Ioi 0)
  contDiffOn_right : ContDiffOn ℝ ∞ ϑ (Ioi 0)
  mem : ∀ s, μ s ∈ Ico (0 : ℝ) 1
  left_eq_zero : ∀ s ≤ 0, μ s = 0
  right_eq_zero : ∀ s ≤ 0, ϑ s = 0

variable {μ ϑ : ℝ → ℝ} {p : ℝ × ℂ}

/-- The radius after the stretching. -/
theorem norm_twist (μ ϑ : ℝ → ℝ) (p : ℝ × ℂ) :
    ‖(twist μ ϑ p).2‖ = ‖p.2‖ * Real.exp (μ p.1 * ramp (Real.log (p.1 / ‖p.2‖))) := by
  rw [twist, norm_mul, Complex.norm_exp]
  simp

/-- Discs on which nothing happens. -/
theorem twist_of_eq_zero (hμ : μ p.1 = 0) (hϑ : ϑ p.1 = 0) : twist μ ϑ p = p := by
  simp [twist, hμ, hϑ]

namespace IsTwisting

variable (h : IsTwisting μ ϑ)
include h

/-- The map is the identity outside the circles. -/
theorem twist_of_le (hp : p.1 ≤ ‖p.2‖) : twist μ ϑ p = p := by
  rcases le_or_gt p.1 0 with h0 | h0
  · exact twist_of_eq_zero (h.left_eq_zero _ h0) (h.right_eq_zero _ h0)
  · have h1 : Real.log (p.1 / ‖p.2‖) ≤ 0 :=
      Real.log_nonpos (by positivity) (div_le_one_of_le₀ hp (norm_nonneg _))
    simp [twist, ramp_of_nonpos h1, Real.smoothTransition.zero_of_nonpos h1]

/-- The logarithm of the radius after the stretching. -/
theorem log_norm_twist (hp : p.2 ≠ 0) : Real.log ‖(twist μ ϑ p).2‖ =
    Real.log ‖p.2‖ + μ p.1 * ramp (Real.log p.1 - Real.log ‖p.2‖) := by
  have hp' : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.2 hp
  rw [norm_twist, Real.log_mul hp' (Real.exp_pos _).ne', Real.log_exp]
  rcases eq_or_ne p.1 0 with h0 | h0
  · simp [h.left_eq_zero _ h0.le]
  · rw [Real.log_div h0 hp']

/-- The circles are not left. -/
theorem norm_twist_le (p : ℝ × ℂ) : ‖(twist μ ϑ p).2‖ ≤ max p.1 ‖p.2‖ := by
  rcases le_or_gt p.1 ‖p.2‖ with hp | hp
  · rw [h.twist_of_le hp]
    exact le_max_right _ _
  rcases eq_or_ne p.2 0 with h0 | h0
  · simp [twist, h0]
  have h1 : 0 < ‖p.2‖ := norm_pos_iff.2 h0
  have h2 : (twist μ ϑ p).2 ≠ 0 := mul_ne_zero h0 (Complex.exp_ne_zero _)
  refine le_max_of_le_left ((Real.log_le_log_iff (norm_pos_iff.2 h2) (h1.trans hp)).1 ?_)
  rw [h.log_norm_twist h0]
  have h3 := ramp_sub_mem (sub_nonneg.2 (Real.log_le_log h1 hp.le))
  rw [ramp_of_nonpos le_rfl, sub_zero, sub_zero] at h3
  have h4 := h.mem p.1
  nlinarith [h3.1, h3.2, h4.1, h4.2]

/-- The radii increase. -/
theorem norm_twist_lt {s : ℝ} {w z : ℂ} (hw : w ≠ 0) (hwz : ‖w‖ < ‖z‖) :
    ‖(twist μ ϑ (s, w)).2‖ < ‖(twist μ ϑ (s, z)).2‖ := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hz : z ≠ 0 := norm_pos_iff.1 (hw'.trans hwz)
  have h1 : (twist μ ϑ (s, w)).2 ≠ 0 := mul_ne_zero hw (Complex.exp_ne_zero _)
  have h2 : (twist μ ϑ (s, z)).2 ≠ 0 := mul_ne_zero hz (Complex.exp_ne_zero _)
  refine (Real.log_lt_log_iff (norm_pos_iff.2 h1) (norm_pos_iff.2 h2)).1 ?_
  rw [h.log_norm_twist hw, h.log_norm_twist hz]
  have h3 := Real.log_lt_log hw' hwz
  have h4 := ramp_sub_mem (sub_le_sub_left h3.le (Real.log s))
  have h5 := h.mem s
  dsimp only
  nlinarith [h4.1, h4.2, h5.1, h5.2]

/-- The map is injective. -/
theorem injective_twist : Injective (twist μ ϑ) := by
  rintro ⟨s, w⟩ ⟨s', z⟩ he
  obtain rfl : s = s' := congrArg Prod.fst he
  have h2 : (twist μ ϑ (s, w)).2 = (twist μ ϑ (s, z)).2 := congrArg Prod.snd he
  have h0 : ∀ v : ℂ, (twist μ ϑ (s, v)).2 = 0 ↔ v = 0 := fun v =>
    ⟨fun h => (mul_eq_zero.1 h).resolve_right (Complex.exp_ne_zero _), fun h => by simp [twist, h]⟩
  rcases eq_or_ne w 0 with hw | hw
  · rw [hw, (h0 z).1 (h2 ▸ (h0 w).2 hw)]
  have hz : z ≠ 0 := fun hz => hw ((h0 w).1 (h2 ▸ (h0 z).2 hz))
  have hn : ‖w‖ = ‖z‖ := by
    rcases lt_trichotomy ‖w‖ ‖z‖ with h1 | h1 | h1
    · exact absurd (congrArg norm h2) (h.norm_twist_lt hw h1).ne
    · exact h1
    · exact absurd (congrArg norm h2) (h.norm_twist_lt hz h1).ne'
  simp only [twist, hn] at h2
  rw [mul_right_cancel₀ (Complex.exp_ne_zero _) h2]

/-- Off the axis the map is smooth. -/
theorem contDiffAt_twist (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ (twist μ ϑ) p := by
  rcases lt_or_ge p.1 ‖p.2‖ with h1 | h1
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_snd.norm).mem_nhds h1] with q hq
    exact h.twist_of_le (le_of_lt hq)
  have h2 : 0 < p.1 := (norm_pos_iff.2 hp).trans_le h1
  have hμ : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => μ q.1) p :=
    (h.contDiffOn_left.contDiffAt (Ioi_mem_nhds h2)).comp p contDiffAt_fst
  have hϑ : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ϑ q.1) p :=
    (h.contDiffOn_right.contDiffAt (Ioi_mem_nhds h2)).comp p contDiffAt_fst
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ‖q.2‖) p :=
    (contDiffAt_norm ℝ hp).comp p contDiffAt_snd
  have hl : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => Real.log (q.1 / ‖q.2‖)) p :=
    (contDiffAt_fst.div hn (norm_ne_zero_iff.2 hp)).log
      (div_ne_zero h2.ne' (norm_ne_zero_iff.2 hp))
  have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ =>
      ((μ q.1 * ramp (Real.log (q.1 / ‖q.2‖)) : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (hμ.mul (contDiff_ramp.contDiffAt.comp p hl))
  have h4 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ =>
      ((ϑ q.1 * Real.smoothTransition (Real.log (q.1 / ‖q.2‖)) : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (hϑ.mul (Real.smoothTransition.contDiff.contDiffAt.comp p hl))
  exact contDiffAt_fst.prodMk (contDiffAt_snd.mul (h3.sub (h4.mul contDiffAt_const)).cexp)

/-- Near the axis the radii are at most powers of the given ones. -/
theorem norm_twist_le_rpow {s m : ℝ} (hs : 0 < s) (hm : μ s ≤ m) {w : ℂ} (hw : ‖w‖ ≤ s) :
    ‖(twist μ ϑ (s, w)).2‖ ≤ ‖w‖ ^ (1 - m) * s ^ m := by
  rcases eq_or_ne w 0 with rfl | h0
  · simp only [twist, zero_mul, norm_zero]
    positivity
  have h1 : 0 < ‖w‖ := norm_pos_iff.2 h0
  have h2 : (twist μ ϑ (s, w)).2 ≠ 0 := mul_ne_zero h0 (Complex.exp_ne_zero _)
  refine (Real.log_le_log_iff (norm_pos_iff.2 h2) (by positivity)).1 ?_
  rw [h.log_norm_twist h0, Real.log_mul (by positivity) (by positivity), Real.log_rpow h1,
    Real.log_rpow hs]
  have h3 := sub_nonneg.2 (Real.log_le_log h1 hw)
  have h4 := ramp_sub_mem h3
  rw [ramp_of_nonpos le_rfl, sub_zero, sub_zero] at h4
  have h5 := h.mem s
  dsimp only
  nlinarith [h4.1, h4.2, h5.1, h5.2]

/-- The map is continuous. -/
theorem continuous_twist : Continuous (twist μ ϑ) := by
  refine continuous_iff_continuousAt.2 fun ⟨s, w⟩ => ?_
  rcases eq_or_ne w 0 with rfl | hw
  swap
  · exact (h.contDiffAt_twist hw).continuousAt
  refine continuousAt_fst.prodMk ?_
  have h0 : (twist μ ϑ (s, (0 : ℂ))).2 = 0 := by simp [twist]
  show Tendsto (fun p => (twist μ ϑ p).2) _ (𝓝 (twist μ ϑ (s, 0)).2)
  rw [h0, tendsto_zero_iff_norm_tendsto_zero]
  rcases le_or_gt s 0 with hs | hs
  · refine squeeze_zero (fun _ => norm_nonneg _) h.norm_twist_le ?_
    have h1 : Tendsto (fun p : ℝ × ℂ => max p.1 ‖p.2‖) (𝓝 (s, 0)) (𝓝 (max s ‖(0 : ℂ)‖)) :=
      (continuous_fst.max continuous_snd.norm).tendsto (s, (0 : ℂ))
    rwa [norm_zero, max_eq_right hs] at h1
  obtain ⟨m, hm, hm1⟩ := exists_between (h.mem s).2
  have h1 : Tendsto (fun p : ℝ × ℂ => ‖p.2‖ ^ (1 - m) * p.1 ^ m) (𝓝 (s, 0)) (𝓝 0) := by
    have h2 : ContinuousAt (fun p : ℝ × ℂ => ‖p.2‖ ^ (1 - m) * p.1 ^ m) (s, 0) :=
      (continuousAt_snd.norm.rpow_const (Or.inr (by linarith))).mul
        (continuousAt_fst.rpow_const (Or.inl hs.ne'))
    have h3 := h2.tendsto
    rwa [norm_zero, Real.zero_rpow (by linarith), zero_mul] at h3
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  have h4 : ContinuousAt μ s := (h.contDiffOn_left.contDiffAt (Ioi_mem_nhds hs)).continuousAt
  filter_upwards [(h4.comp (f := Prod.fst) (x := (s, (0 : ℂ))) continuousAt_fst).eventually
    (Iio_mem_nhds hm), continuousAt_fst.eventually (Ioi_mem_nhds hs),
    (isOpen_lt continuous_snd.norm continuous_fst).mem_nhds
      (show ‖((s, (0 : ℂ)) : ℝ × ℂ).2‖ < s by simpa using hs)] with p h5 h6 h7
  exact h.norm_twist_le_rpow h6 (le_of_lt h5) (le_of_lt h7)

/-- The map is surjective. -/
theorem surjective_twist : Surjective (twist μ ϑ) := by
  rintro ⟨s, v⟩
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨(s, 0), by simp [twist]⟩
  have h1 : Continuous fun x : ℝ => ‖(twist μ ϑ (s, (x : ℂ))).2‖ :=
    (continuous_snd.comp (h.continuous_twist.comp
      (continuous_const.prodMk Complex.continuous_ofReal))).norm
  have hM : 0 ≤ max s ‖v‖ := (norm_nonneg v).trans (le_max_right _ _)
  have h2 : twist μ ϑ (s, ((max s ‖v‖ : ℝ) : ℂ)) = (s, ((max s ‖v‖ : ℝ) : ℂ)) :=
    h.twist_of_le (by simp [abs_of_nonneg hM])
  obtain ⟨x, ⟨hx, -⟩, hxv⟩ := intermediate_value_Icc hM h1.continuousOn
    (show ‖v‖ ∈ Icc _ _ by
      refine ⟨by simp [twist], ?_⟩
      rw [h2, Complex.norm_real, Real.norm_of_nonneg hM]
      exact le_max_right _ _)
  set z := (twist μ ϑ (s, (x : ℂ))).2
  have hz : z ≠ 0 := norm_ne_zero_iff.1 (hxv.trans_ne (norm_ne_zero_iff.2 hv))
  have hn : ‖(x : ℂ) * (v / z)‖ = ‖(x : ℂ)‖ := by
    rw [norm_mul, norm_div, ← hxv, div_self (norm_ne_zero_iff.2 hz), mul_one]
  refine ⟨(s, x * (v / z)), Prod.ext rfl ?_⟩
  simp only [twist, hn]
  rw [mul_right_comm]
  exact mul_div_cancel₀ v hz

omit h in
/-- The derivative of the map in the direction of a disc. -/
theorem hasDerivAt_twist {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : w ≠ 0) (z : ℂ) :
    HasDerivAt (fun t : ℝ => (twist μ ϑ (s, w * (1 + t * z))).2)
      ((twist μ ϑ (s, w)).2 * (z - z.re *
        ((μ s * Real.smoothTransition (Real.log (s / ‖w‖)) : ℝ) -
          (ϑ s * deriv Real.smoothTransition (Real.log (s / ‖w‖)) : ℝ) * Complex.I))) 0 := by
  set q : ℝ → ℝ := fun t => (1 + t * z.re) ^ 2 + (t * z.im) ^ 2
  have hq0 : q 0 = 1 := by simp [q]
  have hq : HasDerivAt q (2 * z.re) 0 := by
    have h1 := ((((hasDerivAt_id (0 : ℝ)).mul_const z.re).const_add 1).fun_pow 2).add
      (((hasDerivAt_id (0 : ℝ)).mul_const z.im).fun_pow 2)
    refine h1.congr_deriv ?_
    simp
  set u : ℝ → ℝ := fun t => Real.log (s / ‖w‖) - 1 / 2 * Real.log (q t)
  have hu0 : u 0 = Real.log (s / ‖w‖) := by simp [u, hq0]
  have hu : HasDerivAt u (-z.re) 0 := by
    refine (((hq.log (by rw [hq0]; exact one_ne_zero)).const_mul (1 / 2)).const_sub
      _).congr_deriv ?_
    rw [hq0]
    ring
  have hlog : ∀ᶠ t : ℝ in 𝓝 0, Real.log (s / ‖w * (1 + t * z)‖) = u t := by
    filter_upwards [hq.continuousAt.eventually (Ioi_mem_nhds (show (0 : ℝ) < q 0 by simp [hq0]))]
      with t ht
    have h1 : ‖1 + (t : ℂ) * z‖ ^ 2 = q t := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [q]
      ring
    have h2 : 0 < ‖1 + (t : ℂ) * z‖ := norm_pos_iff.2 fun h0 => by
      rw [h0] at h1
      simp at h1
      exact ht.ne h1
    rw [norm_mul, ← div_div, Real.log_div (by positivity) h2.ne']
    simp only [u]
    rw [← h1, Real.log_pow]
    ring
  have h1 : HasDerivAt (fun t => ((μ s * ramp (u t) : ℝ) : ℂ))
      ((μ s * (Real.smoothTransition (Real.log (s / ‖w‖)) * -z.re) : ℝ) : ℂ) 0 := by
    have h3 : HasDerivAt ramp (Real.smoothTransition (Real.log (s / ‖w‖))) (u 0) := by
      rw [hu0]
      exact hasDerivAt_ramp _
    exact (HasDerivAt.const_mul (μ s) (h3.comp 0 hu)).ofReal_comp
  have h2 : HasDerivAt (fun t => ((ϑ s * Real.smoothTransition (u t) : ℝ) : ℂ))
      ((ϑ s * (deriv Real.smoothTransition (Real.log (s / ‖w‖)) * -z.re) : ℝ) : ℂ) 0 := by
    have h3 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (Real.log (s / ‖w‖))) (u 0) := by
      rw [hu0]
      exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    exact (HasDerivAt.const_mul (ϑ s) (h3.comp 0 hu)).ofReal_comp
  have h3 : HasDerivAt (fun t : ℝ => w * (1 + (t : ℂ) * z)) (w * z) 0 := by
    have h4 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const z).const_add 1).const_mul w
    simpa using h4
  refine ((h3.mul (h1.sub (h2.mul_const Complex.I)).cexp).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hlog] with t ht
    simp only [twist, ht]
    rfl
  · simp only [twist, Pi.sub_apply, hu0]
    push_cast
    ring

/-- Off the axis the map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_twist (hp : p.2 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (twist μ ϑ) p := by
  rcases lt_or_ge p.1 ‖p.2‖ with h1 | h1
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Diffeomorph.refl 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) ∞).isLocalDiffeomorph p) ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_snd.norm).mem_nhds h1] with q hq
    exact (h.twist_of_le (le_of_lt hq)).symm
  have h2 : 0 < p.1 := (norm_pos_iff.2 hp).trans_le h1
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp] with q hq
    exact (h.contDiffAt_twist hq).contMDiffAt
  rw [mfderiv_eq_fderiv]
  have hd : HasFDerivAt (twist μ ϑ) (fderiv ℝ (twist μ ϑ) p) p :=
    ((h.contDiffAt_twist hp).differentiableAt (by simp)).hasFDerivAt
  have hinj : Injective (fderiv ℝ (twist μ ϑ) p) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, v⟩ hav
    obtain rfl : a = 0 := by
      have h3 : HasFDerivAt Prod.fst ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp
        (fderiv ℝ (twist μ ϑ) p)) p := hd.fst
      have h4 := congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ => L (a, v)) (h3.unique hasFDerivAt_fst)
      simpa [hav] using h4.symm
    set z := v / p.2
    have hv : p.2 * z = v := mul_div_cancel₀ v hp
    have h3 : HasDerivAt (fun t : ℝ => ((p.1, p.2 * (1 + t * z)) : ℝ × ℂ)) (0, v) 0 := by
      refine HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) p.1) ?_
      have h4 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const z).const_add 1).const_mul p.2
      simpa [hv] using h4
    have h4 : HasDerivAt (fun t : ℝ => (twist μ ϑ (p.1, p.2 * (1 + t * z))).2) 0 0 := by
      have h5 : HasFDerivAt (twist μ ϑ) (fderiv ℝ (twist μ ϑ) p)
          ((fun t : ℝ => ((p.1, p.2 * (1 + t * z)) : ℝ × ℂ)) 0) := by simpa using hd
      have h6 := (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0
        (h5.comp_hasDerivAt 0 h3)
      rwa [hav, map_zero] at h6
    have h5 := (hasDerivAt_twist h2 hp z).unique h4
    have h6 : (twist μ ϑ (p.1, p.2)).2 ≠ 0 := mul_ne_zero hp (Complex.exp_ne_zero _)
    have h7 := sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left h6)
    have h8 : z.re * (1 - μ p.1 * Real.smoothTransition (Real.log (p.1 / ‖p.2‖))) = 0 := by
      have := congrArg Complex.re h7
      simp at this
      linarith
    have h9 : z.re = 0 := by
      refine (mul_eq_zero.1 h8).resolve_right (sub_pos.2 ?_).ne'
      have h10 := h.mem p.1
      have h11 := Real.smoothTransition.le_one (Real.log (p.1 / ‖p.2‖))
      have h12 := Real.smoothTransition.nonneg (Real.log (p.1 / ‖p.2‖))
      nlinarith [h10.1, h10.2]
    rw [h9] at h7
    rw [← hv, h7]
    simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (twist μ ϑ) p).toLinearMap)).1 hinj⟩

end IsTwisting

/-- From `1` on the ramp is at least the line of slope one. -/
theorem sub_one_le_ramp {x : ℝ} (hx : 1 ≤ x) : x - 1 ≤ ramp x := by
  have h1 : ramp x - ramp 1 = ∫ t in (1 : ℝ)..x, Real.smoothTransition t :=
    intervalIntegral.integral_interval_sub_left
      (Real.smoothTransition.continuous.intervalIntegrable _ _)
      (Real.smoothTransition.continuous.intervalIntegrable _ _)
  have h2 : ∫ t in (1 : ℝ)..x, Real.smoothTransition t = ∫ _t in (1 : ℝ)..x, (1 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hx] at ht
      exact Real.smoothTransition.one_of_one_le ht.1
  have h3 := (ramp_sub_mem zero_le_one).1
  rw [ramp_of_nonpos le_rfl, sub_zero] at h3
  rw [h2, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
  linarith

/-- **Straightening a curve around the axis.**  A curve in the discs which stays well inside the
circles becomes straight near the centre. -/
theorem exists_isTwisting {ζ : ℝ → ℂ} {η : ℝ} (hη : 0 < η)
    (hζ : ContDiffOn ℝ ∞ ζ (Ioo 0 (2 * η)))
    (h0 : ∀ s ∈ Ioo 0 (2 * η), ζ s ≠ 0 ∧ ‖ζ s‖ ≤ Real.exp (-2) * s) :
    ∃ μ ϑ : ℝ → ℝ, IsTwisting μ ϑ ∧ (∀ s, 2 * η ≤ s → μ s = 0 ∧ ϑ s = 0) ∧
      ∀ s ∈ Ioc 0 η, twist μ ϑ (s, ζ s) = (s, ((Real.exp (-2) * s : ℝ) : ℂ)) := by
  have hI : ∀ s ∈ Ioo 0 (2 * η), Ioo 0 (2 * η) ∈ 𝓝 s := fun s hs => isOpen_Ioo.mem_nhds hs
  -- the angle of the curve
  obtain ⟨θ, hθ, hθζ⟩ : ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioo 0 (2 * η)) ∧
      ∀ s ∈ Ioo 0 (2 * η), ζ s = ‖ζ s‖ * Complex.exp (θ s * Complex.I) := by
    set g : ℝ → ℝ := fun x => 2 * η / (1 + Real.exp (-x))
    have hg : ContDiff ℝ ∞ g := contDiff_const.div
      (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)) fun x => by positivity
    have hgI : ∀ x, g x ∈ Ioo 0 (2 * η) := fun x =>
      ⟨by positivity, div_lt_self (by positivity) (by linarith [Real.exp_pos (-x)])⟩
    obtain ⟨φ, hφ, hφζ⟩ := Knot.SpineModel.Framing.exists_contDiff_angle
      (hζ.comp_contDiff hg hgI) fun x => (h0 _ (hgI x)).1
    refine ⟨fun s => φ (Real.log (s / (2 * η - s))), fun s hs => ?_, fun s hs => ?_⟩
    · have h1 : 2 * η - s ≠ 0 := (sub_pos.2 hs.2).ne'
      exact (hφ.contDiffAt.comp s ((contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) h1).log
        (div_ne_zero hs.1.ne' h1))).contDiffWithinAt
    · have h1 : 0 < 2 * η - s := sub_pos.2 hs.2
      have h2 : g (Real.log (s / (2 * η - s))) = s := by
        have := hs.1
        simp only [g]
        rw [Real.exp_neg, Real.exp_log (div_pos hs.1 h1)]
        field_simp
        ring
      have h3 := hφζ (Real.log (s / (2 * η - s)))
      rwa [comp_apply, h2] at h3
  set m : ℝ → ℝ := fun s => Real.log (s / ‖ζ s‖)
  have hm : ∀ s ∈ Ioo 0 (2 * η), 2 ≤ m s := fun s hs => by
    obtain ⟨h1, h2⟩ := h0 s hs
    have h3 : 0 < ‖ζ s‖ := norm_pos_iff.2 h1
    rw [Real.le_log_iff_exp_le (div_pos hs.1 h3), le_div_iff₀ h3]
    rw [Real.exp_neg] at h2
    calc Real.exp 2 * ‖ζ s‖ ≤ Real.exp 2 * ((Real.exp 2)⁻¹ * s) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = s := mul_inv_cancel_left₀ (Real.exp_pos _).ne' _
  have hmr : ∀ s ∈ Ioo 0 (2 * η), m s - 1 ≤ ramp (m s) := fun s hs =>
    sub_one_le_ramp (by linarith [hm s hs])
  have hms : ∀ s ∈ Ioo 0 (2 * η), ContDiffAt ℝ ∞ m s := fun s hs => by
    have h1 : ContDiffAt ℝ ∞ (fun s => ‖ζ s‖) s :=
      (contDiffAt_norm ℝ (h0 s hs).1).comp s (hζ.contDiffAt (hI s hs))
    exact (contDiffAt_id.div h1 (norm_ne_zero_iff.2 (h0 s hs).1)).log
      (div_ne_zero hs.1.ne' (norm_ne_zero_iff.2 (h0 s hs).1))
  set κ : ℝ → ℝ := fun s => Real.smoothTransition (3 - 2 * s / η)
  have hκ : ContDiff ℝ ∞ κ := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const _))
  have hκ1 : ∀ s ≤ η, κ s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by
    have : 2 * s / η ≤ 2 := by rw [div_le_iff₀ hη]; linarith
    linarith)
  have hκ0 : ∀ s, 3 / 2 * η ≤ s → κ s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by
    have : 3 ≤ 2 * s / η := by rw [le_div_iff₀ hη]; linarith
    linarith)
  classical
  have hcut : ∀ f : ℝ → ℝ, (∀ s ∈ Ioo 0 (2 * η), ContDiffAt ℝ ∞ f s) →
      ContDiffOn ℝ ∞ (fun s => if s ∈ Ioo 0 (2 * η) then κ s * f s else 0) (Ioi 0) := by
    intro f hf s hs
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge s (2 * η) with h1 | h1
    · refine (hκ.contDiffAt.mul (hf s ⟨hs, h1⟩)).congr_of_eventuallyEq ?_
      filter_upwards [hI s ⟨hs, h1⟩] with x hx
      rw [if_pos hx]
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show 3 / 2 * η < s by linarith)] with x hx
      rw [hκ0 x (le_of_lt hx), zero_mul, ite_self]
  refine ⟨fun s => if s ∈ Ioo 0 (2 * η) then κ s * ((m s - 2) / ramp (m s)) else 0,
    fun s => if s ∈ Ioo 0 (2 * η) then κ s * θ s else 0,
    ⟨hcut _ fun s hs => ?_, hcut _ fun s hs => hθ.contDiffAt (hI s hs), fun s => ?_,
      fun s hs => if_neg fun h => hs.not_gt h.1, fun s hs => if_neg fun h => hs.not_gt h.1⟩,
    fun s hs => ⟨if_neg fun h => hs.not_gt h.2, if_neg fun h => hs.not_gt h.2⟩, fun s hs => ?_⟩
  · refine ((hms s hs).sub contDiffAt_const).div (contDiff_ramp.contDiffAt.comp s (hms s hs)) ?_
    linarith [hm s hs, hmr s hs]
  · split_ifs with hs
    · have h1 := hm s hs
      have h2 := hmr s hs
      have h3 : 0 < ramp (m s) := by linarith
      have h4 : (m s - 2) / ramp (m s) < 1 := by rw [div_lt_one h3]; linarith
      have h5 : 0 ≤ (m s - 2) / ramp (m s) := div_nonneg (by linarith) h3.le
      exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) h5, (mul_le_of_le_one_left h5
        (Real.smoothTransition.le_one _)).trans_lt h4⟩
    · exact ⟨le_rfl, one_pos⟩
  · have hs' : s ∈ Ioo 0 (2 * η) := ⟨hs.1, by linarith [hs.2]⟩
    have h1 := hm s hs'
    have h3 : ramp (m s) ≠ 0 := by linarith [hmr s hs']
    have h4 : 0 < ‖ζ s‖ := norm_pos_iff.2 (h0 s hs').1
    refine Prod.ext rfl ?_
    simp only [twist, if_pos hs', hκ1 s hs.2, one_mul]
    rw [show Real.log (s / ‖ζ s‖) = m s from rfl, div_mul_cancel₀ _ h3,
      Real.smoothTransition.one_of_one_le (by linarith), mul_one, Complex.exp_sub,
      ← Complex.ofReal_exp, Real.exp_sub, Real.exp_log (div_pos hs.1 h4)]
    nth_rw 1 [hθζ s hs']
    rw [Real.exp_neg]
    push_cast
    have h5 := Complex.exp_ne_zero (θ s * Complex.I)
    have h6 : (‖ζ s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h4.ne'
    field_simp

end Checks.Tunnels

end
