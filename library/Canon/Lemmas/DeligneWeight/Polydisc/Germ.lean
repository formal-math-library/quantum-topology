/-
Closed forms near a point of coordinate hyperplanes.
-/
import Canon.Lemmas.DeligneWeight.Polydisc.Punctured
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex

/-!
# Closed forms near a point of coordinate hyperplanes

Near a point `x` of `ℂ^d` and off the hyperplanes `z_i = 0` for `i ∈ T`, a closed smooth form of
positive degree is a logarithmic form with constant coefficients, in the coordinates that vanish at
`x`, plus the exterior derivative of a smooth form.  These coefficients are unique.  A closed form
of degree zero is constant.

## Main results

* `FurtherNotions.DeligneWeight.exists_eventually_eq_constLogForm_add`
* `FurtherNotions.DeligneWeight.exists_eventually_eq_const`
* `FurtherNotions.DeligneWeight.eq_zero_of_eventually_constLogForm_eq`
-/

open Set Filter Metric
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d k n : ℕ} {S T : Finset (Fin d)} {x : Fin d → ℂ} {r : ℝ}

/-- The punctured polydisc is connected. -/
theorem isPreconnected_puncturedPolydisc (hS : ∀ i ∈ S, x i = 0) :
    IsPreconnected (puncturedPolydisc S x r) := by
  rcases le_or_gt r 0 with hr | hr
  · have h : puncturedPolydisc S x r = ∅ := by
      simp [puncturedPolydisc, ball_eq_empty.2 hr]
    rw [h]
    exact isPreconnected_empty
  set C : Set (Fin d → ℂ) :=
    univ.pi fun i => if i ∈ S then {w | w.re < Real.log r} else ball (x i) r
  have hC : Convex ℝ C := convex_pi fun i _ => by
    by_cases hi : i ∈ S
    · simpa only [hi, if_true] using convex_halfSpace_re_lt _
    · simpa only [hi, if_false] using convex_ball _ _
  have h : puncturedPolydisc S x r =
      (fun w i => if i ∈ S then Complex.exp (w i) else w i) '' C := by
    ext z
    constructor
    · rintro ⟨hz, hz0⟩
      rw [mem_ball, dist_pi_lt_iff hr] at hz
      refine ⟨fun i => if i ∈ S then Complex.log (z i) else z i, fun i _ => ?_, funext fun i => ?_⟩
      · by_cases hi : i ∈ S
        · have h1 := hz i
          rw [hS i hi, dist_zero_right] at h1
          simpa [hi, Complex.log_re] using Real.log_lt_log (norm_pos_iff.2 (hz0 i hi)) h1
        · simpa [hi] using hz i
      · by_cases hi : i ∈ S
        · simp [hi, Complex.exp_log (hz0 i hi)]
        · simp [hi]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(dist_pi_lt_iff hr).2 fun i => ?_, fun i hi => by simp [hi]⟩
      have h1 := hw i (mem_univ i)
      by_cases hi : i ∈ S
      · simp only [hi, if_true, mem_ofPred_eq] at h1 ⊢
        rw [hS i hi, dist_zero_right, Complex.norm_exp]
        exact (Real.exp_lt_exp.2 h1).trans_eq (Real.exp_log hr)
      · simpa only [hi, if_false, mem_ball] using h1
  rw [h]
  refine hC.isPreconnected.image _ (Continuous.continuousOn (continuous_pi fun i => ?_))
  split_ifs
  · exact Complex.continuous_exp.comp (continuous_apply i)
  · exact continuous_apply i

/-- A closed form of degree zero on the punctured polydisc is constant. -/
theorem exists_eq_const (hS : ∀ i ∈ S, x i = 0)
    {β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ}
    (hβ : ContDiffOn ℝ ∞ β (puncturedPolydisc S x r))
    (hd : ∀ z ∈ puncturedPolydisc S x r, extDeriv β z = 0) :
    ∃ f : (Fin d → ℂ) [⋀^Fin 0]→L[ℂ] ℂ,
      ∀ z ∈ puncturedPolydisc S x r, β z = constLogForm S f z := by
  have hU : IsOpen (puncturedPolydisc S x r) := isOpen_puncturedPolydisc
  have hdiff : ∀ z ∈ puncturedPolydisc S x r, DifferentiableAt ℝ β z := fun z hz =>
    (hβ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  obtain ⟨a, ha⟩ := hU.exists_is_const_of_fderiv_eq_zero (f := fun z => β z 0)
    (isPreconnected_puncturedPolydisc hS) (fun z hz => ((ContinuousAlternatingMap.apply ℝ
      (Fin d → ℂ) ℂ 0).differentiableAt.comp z (hdiff z hz)).differentiableWithinAt) fun z hz => by
    ext v
    have h1 := extDeriv_apply (hdiff z hz) fun _ => v
    rw [hd z hz, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
      Subsingleton.elim (Fin.removeNth 0 fun _ => v) 0] at h1
    exact h1.symm
  refine ⟨ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin d → ℂ) (Fin 0) a, fun z hz => ?_⟩
  ext v
  rw [Subsingleton.elim v 0]
  exact ha z hz

/-- Near a point `x`, the hyperplanes through `x` are those that matter. -/
theorem exists_puncturedPolydisc_subset (T : Finset (Fin d)) {x : Fin d → ℂ}
    {p : (Fin d → ℂ) → Prop} (hp : ∀ᶠ z in 𝓝 x, (∀ i ∈ T, z i ≠ 0) → p z) :
    ∃ r > 0, ∀ z ∈ puncturedPolydisc (T.filter fun i => x i = 0) x r, (∀ i ∈ T, z i ≠ 0) ∧ p z := by
  have h1 : ∀ᶠ z in 𝓝 x, ∀ i ∈ T, x i ≠ 0 → z i ≠ 0 := (Finset.eventually_all T).2 fun i _ => by
    by_cases hi : x i = 0
    · exact Eventually.of_forall fun z h => absurd hi h
    · exact ((continuous_apply i).continuousAt.eventually_ne hi).mono fun z h _ => h
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (hp.and h1)
  refine ⟨r, hr, fun z hz => ?_⟩
  have h2 : ∀ i ∈ T, z i ≠ 0 := fun i hi => by
    by_cases hx : x i = 0
    · exact hz.2 i (Finset.mem_filter.2 ⟨hi, hx⟩)
    · exact (h z hz.1).2 i hi hx
  exact ⟨h2, (h z hz.1).1 h2⟩

/-- Further hyperplanes do not matter for a logarithmic form with constant coefficients. -/
theorem constLogForm_eq_of_subset (hST : S ⊆ T) {f : (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ}
    (hf : f.compContinuousLinearMap (coordinates S) = f) (z : Fin d → ℂ) :
    constLogForm S f z = constLogForm T f z := by
  ext v
  rw [constLogForm_apply, constLogForm_apply, ← hf]
  refine congrArg f (funext fun j => funext fun i => ?_)
  show coordinates S _ i = coordinates S _ i
  rw [coordinates_apply, coordinates_apply]
  split_ifs with hi
  · simp [frame_apply, hi, hST hi]
  · rfl

/-- **Closed forms near a point** `x`, off the hyperplanes `z_i = 0` for `i ∈ T`: up to the exterior
derivative of a smooth form, a closed smooth form of positive degree is a logarithmic form with
constant coefficients. -/
theorem exists_eventually_eq_constLogForm_add (T : Finset (Fin d)) {x : Fin d → ℂ}
    {β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ}
    (hβ : ∀ᶠ z in 𝓝 x, (∀ i ∈ T, z i ≠ 0) → ContDiffAt ℝ ∞ β z ∧ extDeriv β z = 0) :
    ∃ f : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℂ] ℂ,
      f.compContinuousLinearMap (coordinates (T.filter fun i => x i = 0)) = f ∧
      ∃ η : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ, ∀ᶠ z in 𝓝 x, (∀ i ∈ T, z i ≠ 0) →
        ContDiffAt ℝ ∞ η z ∧ β z = constLogForm T f z + extDeriv η z := by
  obtain ⟨r, hr, h⟩ := exists_puncturedPolydisc_subset T hβ
  obtain ⟨f, hf, η, hη, hfη⟩ := exists_eq_constLogForm_add
    (fun i hi => (Finset.mem_filter.1 hi).2) hr (fun z hz => (h z hz).2.1.contDiffWithinAt)
    fun z hz => (h z hz).2.2
  refine ⟨f, hf, η, ?_⟩
  filter_upwards [ball_mem_nhds x hr] with z hz h0
  have hzU : z ∈ puncturedPolydisc (T.filter fun i => x i = 0) x r :=
    ⟨hz, fun i hi => h0 i (Finset.mem_filter.1 hi).1⟩
  exact ⟨hη.contDiffAt (isOpen_puncturedPolydisc.mem_nhds hzU),
    (hfη z hzU).trans (by rw [constLogForm_eq_of_subset (Finset.filter_subset _ _) hf])⟩

/-- Near a point, a closed smooth form of degree zero off the hyperplanes is constant. -/
theorem exists_eventually_eq_const (T : Finset (Fin d)) {x : Fin d → ℂ}
    {β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ}
    (hβ : ∀ᶠ z in 𝓝 x, (∀ i ∈ T, z i ≠ 0) → ContDiffAt ℝ ∞ β z ∧ extDeriv β z = 0) :
    ∃ f : (Fin d → ℂ) [⋀^Fin 0]→L[ℂ] ℂ,
      ∀ᶠ z in 𝓝 x, (∀ i ∈ T, z i ≠ 0) → β z = constLogForm T f z := by
  obtain ⟨r, hr, h⟩ := exists_puncturedPolydisc_subset T hβ
  obtain ⟨f, hf⟩ := exists_eq_const (fun i hi => (Finset.mem_filter.1 hi).2)
    (fun z hz => (h z hz).2.1.contDiffWithinAt) fun z hz => (h z hz).2.2
  refine ⟨f, ?_⟩
  filter_upwards [ball_mem_nhds x hr] with z hz h0
  refine (hf z ⟨hz, fun i hi => h0 i (Finset.mem_filter.1 hi).1⟩).trans ?_
  ext v
  exact congrArg f (Subsingleton.elim _ _)

/-- Near a point, a logarithmic form of positive degree with constant coefficients in the
coordinates that vanish there is zero if it is the exterior derivative of a smooth form off the
hyperplanes. -/
theorem eq_zero_of_eventually_constLogForm_eq (T : Finset (Fin d)) {x : Fin d → ℂ}
    {f : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℂ] ℂ}
    (hf : f.compContinuousLinearMap (coordinates (T.filter fun i => x i = 0)) = f)
    {η : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (hη : ∀ᶠ z in 𝓝 x, (∀ i ∈ T, z i ≠ 0) →
      ContDiffAt ℝ ∞ η z ∧ constLogForm T f z = extDeriv η z) : f = 0 := by
  obtain ⟨r, hr, h⟩ := exists_puncturedPolydisc_subset T hη
  refine eq_zero_of_constLogForm_eq_extDeriv (fun i hi => (Finset.mem_filter.1 hi).2) k ?_ hf
    (fun z hz => (h z hz).2.1.contDiffWithinAt)
    fun z hz => (constLogForm_eq_of_subset (Finset.filter_subset _ _) hf z).trans (h z hz).2.2
  refine ⟨fun i => if x i = 0 then ((r / 2 : ℝ) : ℂ) else x i, (dist_pi_lt_iff hr).2 fun i => ?_,
    fun i hi => ?_⟩
  · by_cases hi : x i = 0
    · simpa [hi, abs_of_pos hr] using half_lt_self hr
    · simpa [hi] using hr
  · simpa [(Finset.mem_filter.1 hi).2] using hr.ne'

end FurtherNotions.DeligneWeight
