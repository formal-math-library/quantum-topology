/-
The closures of the two diagrams on two strands, as bands in the plane.
-/
import Canon.Lemmas.Export.Skein.BoxClosure.Bands
import Canon.Lemmas.Export.Skein.BoxClosure.Stadium

/-!
# The closures of the two diagrams on two strands

Two concentric circles in the plane run straight up through the box of
`Canon/Lemmas/Export/Skein/BoxClosure/Bands.lean`: they are the closure of two vertical strands.
The exponential of a stadium round `π i` coincides with them in the left half-plane and turns
back inside the box: it is the closure of a cup under a cap.

## Main definitions

* `Export.BoxClosure.strands ε`: the two bands of the first closure, of half-width `ε`.
* `Export.BoxClosure.turn ε`: the band of the second closure.
-/

noncomputable section

open Complex Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

namespace Export.BoxClosure

/-- The point of the unit circle at time `s`. -/
def unit (s : ℝ) : ℂ :=
  exp (((2 * Real.pi * s : ℝ) : ℂ) * I)

theorem norm_unit (s : ℝ) : ‖unit s‖ = 1 :=
  norm_exp_ofReal_mul_I _

theorem unit_eq_iff {s s' : ℝ} : unit s = unit s' ↔ ∃ k : ℤ, s' = s + k := by
  rw [unit, unit, exp_eq_exp_iff_exists_int]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, mul_left_cancel₀ hpi ?_⟩
    have := congrArg im hn
    simp at this
    push_cast
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    push_cast
    ring

/-- Every direction is a point of the unit circle. -/
theorem exists_unit_eq {e : ℂ} (he : ‖e‖ = 1) : ∃ s, unit s = e := by
  refine ⟨arg e / (2 * Real.pi), ?_⟩
  have h := norm_mul_exp_arg_mul_I e
  rw [he, ofReal_one, one_mul] at h
  rw [unit, mul_div_cancel₀ _ (by positivity), h]

/-- The real part of the logarithm of the left and of the right circle. -/
def side (i : Fin 2) : ℝ :=
  ![-(13 / 10), 13 / 10] i

/-- The logarithms of the two vertical strands. -/
def strandLog (ε : ℝ) (i : Fin 2) (p : ℝ × ℝ) : ℂ :=
  ((side i - ε * p.2 : ℝ) : ℂ) + ((2 * Real.pi * p.1 : ℝ) : ℂ) * I

theorem re_strandLog (ε : ℝ) (i : Fin 2) (p : ℝ × ℝ) :
    (strandLog ε i p).re = side i - ε * p.2 := by
  rw [strandLog, ← mk_eq_add_mul_I]

theorem im_strandLog (ε : ℝ) (i : Fin 2) (p : ℝ × ℝ) :
    (strandLog ε i p).im = 2 * Real.pi * p.1 := by
  rw [strandLog, ← mk_eq_add_mul_I]

/-- The bands round two concentric circles. -/
def strands (ε : ℝ) (i : Fin 2) (p : ℝ × ℝ) : Space :=
  plane (exp (strandLog ε i p))

/-- The logarithm of the closure of a cup and a cap. -/
def turnLog (ε : ℝ) (p : ℝ × ℝ) : ℂ :=
  stadium (13 / 10 - ε * p.2) (unit p.1) + Real.pi * I

/-- The band round the exponential of a stadium. -/
def turn (ε : ℝ) (_ : Fin 1) (p : ℝ × ℝ) : Space :=
  plane (exp (turnLog ε p))

theorem contDiff_strandLog (ε : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (strandLog ε i) :=
  (ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_snd))).add
    ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const)

theorem contDiff_unit : ContDiff ℝ ∞ unit :=
  ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

theorem contDiff_turnLog (ε : ℝ) : ContDiff ℝ ∞ (turnLog ε) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => unit p.1 := contDiff_unit.comp contDiff_fst
  exact ((ofRealCLM.contDiff.comp ((contDiff_const.sub (contDiff_const.mul contDiff_snd)).div
    (contDiff_shape.comp (reCLM.contDiff.comp h)) fun p => (shape_pos _).ne')).mul h).add
    contDiff_const

theorem jacobian_strandLog {ε : ℝ} (hε : 0 < ε) (i : Fin 2) (p : ℝ × ℝ) :
    0 < (conj (fderiv ℝ (strandLog ε i) p (1, 0)) * fderiv ℝ (strandLog ε i) p (0, 1)).im := by
  have h : HasFDerivAt (strandLog ε i)
      (ofRealCLM ∘L (-(ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        I • (ofRealCLM ∘L ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ))) p := by
    refine ((ofRealCLM.hasFDerivAt.comp p ((hasFDerivAt_snd.const_mul ε).const_sub (side i))).add
      ((ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_fst.const_mul (2 * Real.pi))).mul_const I)
      ).congr_fderiv ?_
    ext <;> simp
  rw [h.fderiv]
  simp
  positivity

theorem hasDerivAt_unit (s : ℝ) : HasDerivAt unit (unit s * (2 * Real.pi * I)) s := by
  have h := (((hasDerivAt_id s).const_mul (2 * Real.pi)).ofReal_comp.mul_const I).cexp
  refine h.congr_deriv ?_
  simp [unit]

theorem jacobian_turnLog {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    0 < (conj (fderiv ℝ (turnLog ε) p (1, 0)) * fderiv ℝ (turnLog ε) p (0, 1)).im := by
  obtain ⟨s, t⟩ := p
  have hd := ((contDiff_turnLog ε).differentiable (by simp) (s, t)).hasFDerivAt
  have hq : Differentiable ℝ fun u : ℝ => (13 / 10 - ε * t) / shape (unit u).re :=
    (contDiff_const.div (contDiff_shape.comp (reCLM.contDiff.comp contDiff_unit))
      fun u => (shape_pos _).ne').differentiable (n := ∞) (by simp)
  set c := deriv (fun u : ℝ => (13 / 10 - ε * t) / shape (unit u).re) s
  set q := (13 / 10 - ε * t) / shape (unit s).re with hqs
  have h1 : fderiv ℝ (turnLog ε) (s, t) (1, 0) = (c + q * (2 * Real.pi * I)) * unit s := by
    refine (hd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).unique ?_
    have h := ((hq s).hasDerivAt.ofReal_comp.mul (hasDerivAt_unit s)).add_const (Real.pi * I)
    refine h.congr_deriv ?_
    ring
  have h2 : fderiv ℝ (turnLog ε) (s, t) (0, 1) = ((-ε / shape (unit s).re : ℝ) : ℂ) * unit s := by
    refine (hd.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).unique ?_
    have h := (((((hasDerivAt_id t).const_mul ε).const_sub (13 / 10)).div_const
      (shape (unit s).re)).ofReal_comp.mul_const (unit s)).add_const (Real.pi * I)
    refine h.congr_deriv ?_
    simp
  have h3 : conj (unit s) * unit s = 1 := by
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, norm_unit]
    norm_num
  have h4 : conj ((c + q * (2 * Real.pi * I)) * unit s) *
      (((-ε / shape (unit s).re : ℝ) : ℂ) * unit s) =
      conj (c + q * (2 * Real.pi * I)) * ((-ε / shape (unit s).re : ℝ) : ℂ) := by
    rw [map_mul]
    linear_combination (conj (c + q * (2 * Real.pi * I)) * ((-ε / shape (unit s).re : ℝ) : ℂ)) * h3
  have hq0 : 0 < q := div_pos (by nlinarith [(abs_le.1 hp).2]) (shape_pos _)
  have hs := shape_pos (unit s).re
  rw [h1, h2, h4, im_mul_ofReal]
  simp
  exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by linarith) hs)

theorem isBandFamily_strands {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    Skein.IsBandFamily (𝓡 3) (strands ε) := by
  refine isBandFamily_plane (f := fun i p => exp (strandLog ε i p))
    (fun i => (contDiff_strandLog ε i).cexp) (fun i s t => ?_)
    (fun i s t _ => jacobian_exp_pos ((contDiff_strandLog ε i).differentiable (by simp) _)
      (jacobian_strandLog hε i _)) fun i j s t s' t' ht ht' h => ?_
  · refine exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    simp only [strandLog]
    push_cast
    ring
  · obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
    have hre : side i - ε * t = side j - ε * t' := by simpa [strandLog] using congrArg re hn
    have him : 2 * Real.pi * s = 2 * Real.pi * s' + n * (2 * Real.pi) := by
      simpa [strandLog] using congrArg im hn
    rw [abs_le] at ht ht'
    have hij : i = j := by
      fin_cases i <;> fin_cases j <;> simp [side] at hre ⊢ <;> nlinarith
    subst hij
    refine ⟨rfl, mul_left_cancel₀ hε.ne' (by linarith), -n, ?_⟩
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    refine mul_left_cancel₀ hpi ?_
    push_cast
    linarith

theorem isBandFamily_turn {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    Skein.IsBandFamily (𝓡 3) (turn ε) := by
  refine isBandFamily_plane (f := fun _ p => exp (turnLog ε p))
    (fun i => (contDiff_turnLog ε).cexp) (fun i s t => ?_)
    (fun i s t ht => jacobian_exp_pos ((contDiff_turnLog ε).differentiable (by simp) _)
      (jacobian_turnLog hε hε1 ht)) fun i j s t s' t' ht ht' h => ?_
  · simp only [turnLog]
    rw [(unit_eq_iff.2 ⟨-1, by simp⟩ : unit (s + 1) = unit s)]
  · have hr : ∀ u : ℝ, |u| ≤ 1 → 0 < 13 / 10 - ε * u ∧ 13 / 10 - ε * u ≤ 7 / 5 := fun u hu => by
      rw [abs_le] at hu
      constructor <;> nlinarith
    have him : ∀ u v : ℝ, |u| ≤ 1 → |(stadium (13 / 10 - ε * u) (unit v)).im| ≤ 14 / 5 :=
      fun u v hu => (abs_im_le_norm _).trans ((norm_stadium_le (hr u hu).1.le (norm_unit v)).trans
        (by linarith [(hr u hu).2]))
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
    have h1 := abs_le.1 (him t s ht)
    have h2 := abs_le.1 (him t' s' ht')
    have h3 : (stadium (13 / 10 - ε * t) (unit s)).im =
        (stadium (13 / 10 - ε * t') (unit s')).im + n * (2 * Real.pi) := by
      have := congrArg im hn
      simp [turnLog] at this
      linarith
    have hpi := Real.pi_gt_three
    have hn0 : n = 0 := by
      have h4 : (n : ℝ) < 1 := by nlinarith
      have h5 : (-1 : ℝ) < n := by nlinarith
      have h6 : n < 1 := by exact_mod_cast h4
      have h7 : -1 < n := by exact_mod_cast h5
      omega
    have h8 : stadium (13 / 10 - ε * t) (unit s) = stadium (13 / 10 - ε * t') (unit s') := by
      rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn
      exact add_right_cancel hn
    obtain ⟨h9, h10⟩ := stadium_injective (hr t ht).1 (hr t' ht').1 (norm_unit s) (norm_unit s') h8
    exact ⟨Subsingleton.elim i j, mul_left_cancel₀ hε.ne' (by linarith), unit_eq_iff.1 h10⟩

/-- The imaginary part of a point of a stadium in the closure. -/
theorem abs_im_stadium_le {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (ht : |t| ≤ 1) (s : ℝ) :
    |(stadium (13 / 10 - ε * t) (unit s)).im| ≤ 14 / 5 := by
  rw [abs_le] at ht
  refine (abs_im_le_norm _).trans ((norm_stadium_le (by nlinarith) (norm_unit s)).trans ?_)
  nlinarith

/-- In the left half-plane the two closures have the same lines. -/
theorem exists_strandLog_iff {ε τ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (hτ : τ ≤ 1) {w : ℂ}
    (hw : w.re < 0) :
    (∃ i s t, |t| = τ ∧ exp (strandLog ε i (s, t)) = w) ↔
      ∃ s t, |t| = τ ∧ exp (turnLog ε (s, t)) = w := by
  constructor
  · rintro ⟨i, s, t, ht, h⟩
    have ht1 := abs_le.1 (ht.trans_le hτ)
    have hre : (log (-w)).re = side i - ε * t := by
      rw [log_re, norm_neg, ← h, norm_exp, Real.log_exp]
      simp [strandLog]
    have him : |(log (-w)).im| ≤ Real.pi / 2 := by
      rw [log_im, abs_arg_le_pi_div_two_iff, neg_re]
      linarith
    have hexp : exp (log (-w)) = -w := exp_log fun h0 => by
      rw [neg_eq_zero] at h0
      rw [h0, zero_re] at hw
      exact lt_irrefl 0 hw
    have key : ∃ t', |t'| = τ ∧ |(log (-w)).re| = 13 / 10 - ε * t' := by
      rw [hre]
      fin_cases i
      · refine ⟨-t, by rwa [abs_neg], ?_⟩
        show |-(13 / 10) - ε * t| = _
        rw [abs_of_nonpos (by nlinarith)]
        ring
      · refine ⟨t, ht, ?_⟩
        show |13 / 10 - ε * t| = _
        exact abs_of_nonneg (by nlinarith)
    obtain ⟨t', ht', hr⟩ := key
    have ht1' := abs_le.1 (ht'.trans_le hτ)
    have hne : log (-w) ≠ 0 := fun h0 => by
      rw [h0, zero_re, abs_zero] at hr
      nlinarith
    obtain ⟨s', hs'⟩ := exists_unit_eq (e := log (-w) / ‖log (-w)‖) (by
      rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hne)])
    refine ⟨s', t', ht', ?_⟩
    rw [turnLog, hs', stadium_div_norm (by nlinarith) hr him, exp_add, hexp, exp_pi_mul_I]
    ring
  · rintro ⟨s, t, ht, h⟩
    have ht1 := abs_le.1 (ht.trans_le hτ)
    have hlt := abs_le.1 (abs_im_stadium_le hε hε1 (ht.trans_le hτ) s)
    set z := stadium (13 / 10 - ε * t) (unit s) with hz
    have hpi := Real.pi_gt_three
    have hwz : exp z = -w := by
      rw [← h, turnLog, exp_add, exp_pi_mul_I]
      ring
    have him : |z.im| ≤ Real.pi / 2 := by
      rw [← log_exp (x := z) (by linarith) (by linarith), log_im, abs_arg_le_pi_div_two_iff, hwz,
        neg_re]
      linarith
    have hr := re_stadium_eq (r := 13 / 10 - ε * t) (by nlinarith) (norm_unit s) him
    have key : ∀ (i : Fin 2) (t' : ℝ), |t'| = τ → z.re = side i - ε * t' →
        ∃ i s t, |t| = τ ∧ exp (strandLog ε i (s, t)) = w := fun i t' ht' h' => by
      refine ⟨i, (z.im + Real.pi) / (2 * Real.pi), t', ht', ?_⟩
      rw [strandLog, ← h', mul_div_cancel₀ _ (by positivity), ← h, turnLog, ← hz]
      congr 1
      apply Complex.ext <;> simp
    rcases abs_choice z.re with h0 | h0
    · exact key 1 t ht (by rw [← h0, hr]; rfl)
    · refine key 0 (-t) (by rwa [abs_neg]) ?_
      rw [← neg_neg z.re, ← h0, hr]
      show _ = -(13 / 10) - ε * -t
      ring

end Export.BoxClosure
