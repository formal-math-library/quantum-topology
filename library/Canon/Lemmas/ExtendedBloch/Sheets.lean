import Canon.Lemmas.ExtendedBloch.Reflection
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import Mathlib.Topology.Algebra.Module.Basic

/-!
# The Rogers dilogarithm on all sheets

On the curve `exp a + exp b = 1` in `ℂ × ℂ` the expression
`Li₂(exp a) + a log (1 - exp a) - a b / 2 - π² / 6`, defined for `exp a` off the cut `[1, ∞)`,
continues to a continuous function with values in `ℂ / 4π²ℤ`, as both logarithms change by even
multiples of `πi` only. Near the cut it is given by the reflection `(a, b) ↦ (b, a)`, up to the
constant `-π² / 6`.

## Main results

* `RogersSheets.value_add_periods`: the effect of a change of logarithms.
* `RogersSheets.continuousOn_value`: continuity on the curve.
* `RogersSheets.exists_hasDerivAt_lift`: the differential `(a db - b da) / 2`.
-/

noncomputable section

open Filter Topology Set Complex
open scoped Real

namespace RogersSheets

/-- The subgroup `4π²ℤ` of `ℂ`. -/
abbrev periods : AddSubgroup ℂ :=
  AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)

/-- The subgroup `4π²ℤ` is discrete, so closed. -/
theorem isClosed_periods : IsClosed (periods : Set ℂ) := by
  have : DiscreteTopology periods := inferInstance
  exact AddSubgroup.isClosed_of_discrete

/-- The quotient `ℂ / 4π²ℤ` is Hausdorff. -/
theorem t2Space_quotient : T2Space (ℂ ⧸ periods) := by
  have : IsClosed (periods : Set ℂ) := isClosed_periods
  infer_instance

/-- Two numbers differing by a multiple of `4π²` have the same class. -/
theorem mk_eq_mk {u v : ℂ} (k : ℤ) (h : u - v = k * (4 * (π : ℂ) ^ 2)) :
    ((u : ℂ ⧸ periods)) = (v : ℂ ⧸ periods) := by
  rw [QuotientAddGroup.eq]
  exact AddSubgroup.mem_zmultiples_iff.2
    ⟨-k, by rw [zsmul_eq_mul, Int.cast_neg]; linear_combination h⟩

/-- The Rogers dilogarithm in the two logarithms, where `exp w.1` is off the cut. -/
def sheet (w : ℂ × ℂ) : ℂ :=
  dilog (exp w.1) + w.1 * log (1 - exp w.1) - w.1 * w.2 / 2 - (π : ℂ) ^ 2 / 6

open scoped Classical in
/-- A representative of the Rogers dilogarithm at every point of the curve. -/
def lift (w : ℂ × ℂ) : ℂ :=
  if 1 - exp w.1 ∈ slitPlane then sheet w else -((π : ℂ) ^ 2 / 6) - sheet w.swap

/-- The Rogers dilogarithm at every point of the curve, modulo `4π²`. -/
def value (w : ℂ × ℂ) : ℂ ⧸ periods :=
  (lift w : ℂ ⧸ periods)

/-- The curve `exp a + exp b = 1`. -/
def curve : Set (ℂ × ℂ) :=
  {w | exp w.1 + exp w.2 = 1}

/-- Changing both logarithms by periods keeps a point on the curve. -/
theorem add_periods_mem_curve {w : ℂ × ℂ} (hw : w ∈ curve) (p q : ℤ) :
    (w.1 + p * (2 * π * I), w.2 + q * (2 * π * I)) ∈ curve := by
  simpa [curve, exp_add, exp_int_mul_two_pi_mul_I] using hw

/-- On the curve `exp b` is `1 - exp a`. -/
theorem exp_snd_eq {w : ℂ × ℂ} (hw : w ∈ curve) : exp w.2 = 1 - exp w.1 :=
  eq_sub_of_add_eq' hw

/-- The change of the sheet under a change of both logarithms by periods. -/
theorem sheet_add_periods {w : ℂ × ℂ} (hw : w ∈ curve) (p q : ℤ) :
    (sheet (w.1 + p * (2 * π * I), w.2 + q * (2 * π * I)) : ℂ ⧸ periods) =
      ((sheet w + π * I * (p * w.2 - q * w.1) + 2 * (p * q) * π ^ 2 : ℂ) : ℂ ⧸ periods) := by
  have hne : 1 - exp w.1 ≠ 0 := exp_snd_eq hw ▸ exp_ne_zero _
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((exp_snd_eq hw).trans (exp_log hne).symm)
  refine mk_eq_mk (n * p) ?_
  simp only [sheet, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  push_cast
  rw [hn]
  linear_combination (-(4 * n * p * (π : ℂ) ^ 2) - 2 * p * q * (π : ℂ) ^ 2) * I_sq

/-- The two sheets agree between the cuts, up to the constant `-π² / 6`. -/
theorem sheet_add_sheet_swap {w : ℂ × ℂ} (hw : w ∈ curve) (ha : exp w.1 ∈ slitPlane)
    (hb : 1 - exp w.1 ∈ slitPlane) :
    ((sheet w + sheet w.swap : ℂ) : ℂ ⧸ periods) = ((-((π : ℂ) ^ 2 / 6) : ℂ) : ℂ ⧸ periods) := by
  obtain ⟨p, hp⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero w.1)).symm
  obtain ⟨q, hq⟩ := exp_eq_exp_iff_exists_int.1
    ((exp_snd_eq hw).trans (exp_log (slitPlane_ne_zero hb)).symm)
  set u : ℂ × ℂ := (log (exp w.1), log (1 - exp w.1)) with hu
  have huc : u ∈ curve := by
    simp [curve, hu, exp_log (exp_ne_zero w.1), exp_log (slitPlane_ne_zero hb)]
  have huc' : u.swap ∈ curve := (add_comm _ _).trans huc
  have hwu : w = (u.1 + p * (2 * π * I), u.2 + q * (2 * π * I)) := Prod.ext hp hq
  have h1 := sheet_add_periods huc p q
  have h2 := sheet_add_periods huc' q p
  simp only [Prod.fst_swap, Prod.snd_swap] at h2
  have hs : sheet u + sheet u.swap = -((π : ℂ) ^ 2 / 6) := by
    rw [← principal_add_principal_one_sub ha hb]
    simp only [sheet, principal, hu, Prod.swap, exp_log (exp_ne_zero w.1),
      exp_log (slitPlane_ne_zero hb), sub_sub_cancel]
    ring
  rw [QuotientAddGroup.mk_add]
  rw [hwu]
  simp only [Prod.swap_prod_mk]
  rw [h1, h2, ← QuotientAddGroup.mk_add, ← hs]
  refine mk_eq_mk (p * q) ?_
  push_cast
  ring

/-- Off the cut the value is the class of the sheet. -/
theorem value_eq_sheet {w : ℂ × ℂ} (hb : 1 - exp w.1 ∈ slitPlane) :
    value w = (sheet w : ℂ ⧸ periods) := by
  rw [value, lift, if_pos hb]

/-- Off the reflected cut the value is the class of the reflected sheet. -/
theorem value_eq_sheet_swap {w : ℂ × ℂ} (hw : w ∈ curve) (ha : exp w.1 ∈ slitPlane) :
    value w = ((-((π : ℂ) ^ 2 / 6) - sheet w.swap : ℂ) : ℂ ⧸ periods) := by
  by_cases hb : 1 - exp w.1 ∈ slitPlane
  · rw [value_eq_sheet hb, QuotientAddGroup.mk_sub, ← sheet_add_sheet_swap hw ha hb,
      QuotientAddGroup.mk_add, add_sub_cancel_right]
  · rw [value, lift, if_neg hb]

/-- One of the two charts covers each point of the curve. -/
theorem mem_slitPlane_or (z : ℂ) : 1 - z ∈ slitPlane ∨ z ∈ slitPlane := by
  rcases le_or_gt z.re 0 with h | h
  · exact Or.inl (mem_slitPlane_iff.2 (Or.inl (by simp only [sub_re, one_re]; linarith)))
  · exact Or.inr (mem_slitPlane_iff.2 (Or.inl h))

/-- The transformation of the value under a change of both logarithms by periods. -/
theorem value_add_periods {w : ℂ × ℂ} (hw : w ∈ curve) (p q : ℤ) :
    value (w.1 + p * (2 * π * I), w.2 + q * (2 * π * I)) =
      value w +
        ((π * I * (p * w.2 - q * w.1) + 2 * (p * q) * π ^ 2 : ℂ) : ℂ ⧸ periods) := by
  have hexp : exp (w.1 + p * (2 * π * I)) = exp w.1 := by
    rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rcases mem_slitPlane_or (exp w.1) with h | h
  · rw [value_eq_sheet h, value_eq_sheet (by rwa [hexp]), sheet_add_periods hw, add_assoc,
      QuotientAddGroup.mk_add]
  · have hw' : w.swap ∈ curve := (add_comm _ _).trans hw
    have hs := sheet_add_periods hw' q p
    simp only [Prod.fst_swap, Prod.snd_swap] at hs
    rw [value_eq_sheet_swap hw h, value_eq_sheet_swap (add_periods_mem_curve hw p q)
      (by rwa [hexp]),
      Prod.swap_prod_mk, QuotientAddGroup.mk_sub, hs, ← QuotientAddGroup.mk_sub,
      ← QuotientAddGroup.mk_add]
    refine mk_eq_mk (-(p * q)) ?_
    push_cast
    ring

/-- The sheet is continuous off the cut. -/
theorem continuousAt_sheet {w : ℂ × ℂ} (hb : 1 - exp w.1 ∈ slitPlane) : ContinuousAt sheet w := by
  have hd : ContinuousAt (fun v : ℂ × ℂ => dilog (exp v.1)) w :=
    ContinuousAt.comp (g := dilog) (differentiableAt_dilog hb).continuousAt
      (by fun_prop : Continuous fun v : ℂ × ℂ => exp v.1).continuousAt
  have hl : ContinuousAt (fun v : ℂ × ℂ => log (1 - exp v.1)) w :=
    (by fun_prop : Continuous fun v : ℂ × ℂ => 1 - exp v.1).continuousAt.clog hb
  exact ((hd.add (continuous_fst.continuousAt.mul hl)).sub
    ((continuous_fst.continuousAt.mul continuous_snd.continuousAt).div_const 2)).sub
    continuousAt_const

/-- The value is continuous on the curve. -/
theorem continuousOn_value : ContinuousOn value curve := by
  intro w hw
  rcases mem_slitPlane_or (exp w.1) with h | h
  · have hev : ∀ᶠ v in 𝓝[curve] w, value v = (sheet v : ℂ ⧸ periods) := by
      filter_upwards [nhdsWithin_le_nhds ((by fun_prop : Continuous fun v : ℂ × ℂ =>
        1 - exp v.1).continuousAt (isOpen_slitPlane.mem_nhds h))] with v hv
      exact value_eq_sheet hv
    exact ((continuous_quotient_mk'.continuousAt.comp
      (continuousAt_sheet h)).continuousWithinAt).congr_of_eventuallyEq hev (value_eq_sheet h)
  · have hev : ∀ᶠ v in 𝓝[curve] w,
        value v = ((-((π : ℂ) ^ 2 / 6) - sheet v.swap : ℂ) : ℂ ⧸ periods) := by
      filter_upwards [nhdsWithin_le_nhds ((by fun_prop : Continuous fun v : ℂ × ℂ =>
        exp v.1).continuousAt (isOpen_slitPlane.mem_nhds h)), self_mem_nhdsWithin] with v hv hvc
      exact value_eq_sheet_swap hvc hv
    have hswap : 1 - exp w.swap.1 ∈ slitPlane := by
      rwa [Prod.fst_swap, exp_snd_eq hw, sub_sub_cancel]
    have hc : ContinuousAt (fun v : ℂ × ℂ => -((π : ℂ) ^ 2 / 6) - sheet v.swap) w :=
      continuousAt_const.sub
        (ContinuousAt.comp (g := sheet) (continuousAt_sheet hswap) continuous_swap.continuousAt)
    exact ((continuous_quotient_mk'.continuousAt.comp hc).continuousWithinAt).congr_of_eventuallyEq
      hev (value_eq_sheet_swap hw h)

/-- Along a differentiable curve of logarithms the sheet has derivative `(a b' - b a') / 2`. -/
theorem hasDerivAt_sheet {a b : ℂ → ℂ} {a' b' s : ℂ} (ha : HasDerivAt a a' s)
    (hb : HasDerivAt b b' s) (hev : ∀ᶠ t in 𝓝 s, exp (a t) + exp (b t) = 1)
    (hs : 1 - exp (a s) ∈ slitPlane) :
    HasDerivAt (fun t => sheet (a t, b t)) ((a s * b' - b s * a') / 2) s := by
  have he := ha.cexp
  have hd := (hasDerivAt_dilog_of_one_sub_mem_slitPlane (exp_ne_zero (a s)) hs).comp s he
  have hl := (he.const_sub 1).clog hs
  have heq : -(exp (a s) * a') = exp (b s) * b' :=
    (he.const_sub 1).unique (hb.cexp.congr_of_eventuallyEq
      (hev.mono fun t ht => (eq_sub_of_add_eq' ht).symm))
  have hb' : exp (b s) = 1 - exp (a s) := eq_sub_of_add_eq' hev.self_of_nhds
  refine (((hd.add (ha.mul hl)).sub ((ha.mul hb).div_const 2)).sub_const
    ((π : ℂ) ^ 2 / 6)).congr_deriv ?_
  have hne : 1 - exp (a s) ≠ 0 := slitPlane_ne_zero hs
  rw [heq, hb']
  have := exp_ne_zero (a s)
  field_simp
  ring

/-- Along a differentiable curve of logarithms the value has locally a lift to `ℂ` whose
derivative is `(a b' - b a') / 2`. -/
theorem exists_hasDerivAt_lift {a b : ℂ → ℂ} {s : ℂ} {U : Set ℂ} (hU : IsOpen U) (hs : s ∈ U)
    (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U)
    (hab : ∀ t ∈ U, exp (a t) + exp (b t) = 1) :
    ∃ f : ℂ → ℂ, ∀ᶠ t in 𝓝 s, value (a t, b t) = (f t : ℂ ⧸ periods) ∧
      HasDerivAt f ((a t * deriv b t - b t * deriv a t) / 2) t := by
  have hA : ∀ t ∈ U, HasDerivAt a (deriv a t) t := fun t ht =>
    (ha.differentiableAt (hU.mem_nhds ht)).hasDerivAt
  have hB : ∀ t ∈ U, HasDerivAt b (deriv b t) t := fun t ht =>
    (hb.differentiableAt (hU.mem_nhds ht)).hasDerivAt
  have hce : ContinuousAt (fun t => exp (a t)) s := (hA s hs).cexp.continuousAt
  rcases mem_slitPlane_or (exp (a s)) with h | h
  · refine ⟨fun t => sheet (a t, b t), ?_⟩
    filter_upwards [hU.mem_nhds hs,
      (continuousAt_const.sub hce).preimage_mem_nhds (isOpen_slitPlane.mem_nhds h)] with t ht htz
    exact ⟨value_eq_sheet htz, hasDerivAt_sheet (hA t ht) (hB t ht)
      (eventually_of_mem (hU.mem_nhds ht) hab) htz⟩
  · refine ⟨fun t => -((π : ℂ) ^ 2 / 6) - sheet (b t, a t), ?_⟩
    filter_upwards [hU.mem_nhds hs,
      hce.preimage_mem_nhds (isOpen_slitPlane.mem_nhds h)] with t ht (htz : exp (a t) ∈ slitPlane)
    refine ⟨value_eq_sheet_swap (w := (a t, b t)) (hab t ht) htz, ?_⟩
    have hsw : 1 - exp (b t) ∈ slitPlane := by
      rwa [eq_sub_of_add_eq' (hab t ht), sub_sub_cancel]
    exact ((hasDerivAt_sheet (hB t ht) (hA t ht) (eventually_of_mem (hU.mem_nhds ht)
      fun u hu => (add_comm _ _).trans (hab u hu)) hsw).const_sub _).congr_deriv (by ring)

end RogersSheets

end
