/-
Elliptic functions with poles at the periods only.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusState.Laurent
import Canon.Lemmas.FloerAnalysis.MINUS.PairCoordinate
import Canon.Lemmas.FurtherNotions.OddTheta

/-!
# Elliptic functions with poles at the periods only

The logarithmic derivative `ζ` of the odd theta function of the square lattice has the period `1`,
decreases by `2πi` under the shift by `i`, and has a simple pole at each period. An elliptic
function whose poles are periods is a constant plus a linear combination of the derivatives of `ζ`.

## Main definitions

* `ComplementaryLemmas.TorusState.thetaLogDeriv`: the function `ζ`.

## Main results

* `ComplementaryLemmas.TorusState.exists_eq_add_sum`: the classification.
-/

open Complex Filter Metric FurtherNotions.OddTheta Set TopologicalRecursion.SquareTorusCurve
open scoped Real Topology

noncomputable section

namespace ComplementaryLemmas.TorusState

/-- The logarithmic derivative of the odd theta function. -/
def thetaLogDeriv : ℂ → ℂ := logDeriv oddTheta

/-- The periods are the only zeros of the odd theta function. -/
theorem oddTheta_ne_zero {z : ℂ} (hz : z ∉ periods.lattice) : oddTheta z ≠ 0 := by
  obtain ⟨h0, J, J', -, -, -, -, hJ⟩ := exists_eq_mul_exp
  have h1 : Function.Periodic (fun z => oddTheta z = 0) 1 := fun z => by
    simp only [oddTheta_add_one, neg_eq_zero]
  have h2 : Function.Periodic (fun z => oddTheta z = 0) I := fun z => by
    simp only [oddTheta_add_I, neg_eq_zero, mul_eq_zero, factor, Complex.exp_ne_zero, false_or]
  have h3 := ((h1.int_mul (round z.re)).add_period (h2.int_mul (round z.im)))
  set w := z - ((round z.re : ℂ) + round z.im * I) with hw
  have h4 : w ≠ 0 := fun h => hz (by
    rw [sub_eq_zero.1 h]
    exact int_add_int_mem_lattice _ _)
  have h5 : w ∈ ball (0 : ℂ) 1 := by
    have h6 := abs_sub_round z.re
    have h7 := abs_sub_round z.im
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    have h8 : w.re = z.re - round z.re := by simp [hw]
    have h9 : w.im = z.im - round z.im := by simp [hw]
    rw [h8, h9]
    nlinarith [abs_le.1 h6, abs_le.1 h7]
  have h6 : oddTheta w ≠ 0 := by
    rw [hJ w h5]
    exact mul_ne_zero (mul_ne_zero h0 h4) (Complex.exp_ne_zero _)
  have h7 := h3 w
  simp only [mul_one] at h7
  rw [hw, sub_add_cancel, ← hw] at h7
  exact fun h => h6 (h7 ▸ h)

/-- The function `ζ` is analytic off the periods. -/
theorem analyticAt_thetaLogDeriv {z : ℂ} (hz : z ∉ periods.lattice) :
    AnalyticAt ℂ thetaLogDeriv z :=
  (differentiable_deriv.analyticAt z).div (differentiable_oddTheta.analyticAt z)
    (oddTheta_ne_zero hz)

/-- It has the period `1`. -/
theorem thetaLogDeriv_add_one (z : ℂ) : thetaLogDeriv (z + 1) = thetaLogDeriv z := by
  rw [thetaLogDeriv, logDeriv_apply, logDeriv_apply, deriv_add_one oddTheta_add_one,
    oddTheta_add_one, neg_div_neg_eq]

/-- It decreases by `2πi` under the shift by `i`. -/
theorem thetaLogDeriv_add_I {z : ℂ} (hz : z ∉ periods.lattice) :
    thetaLogDeriv (z + I) = thetaLogDeriv z - 2 * π * I := by
  have h1 := oddTheta_ne_zero hz
  have h2 : factor z ≠ 0 := Complex.exp_ne_zero _
  rw [thetaLogDeriv, logDeriv_apply, logDeriv_apply, deriv_oddTheta_add_I, oddTheta_add_I]
  field_simp

/-- It is odd. -/
theorem thetaLogDeriv_neg (z : ℂ) : thetaLogDeriv (-z) = -thetaLogDeriv z := by
  have h1 : deriv oddTheta (-z) = deriv oddTheta z := by
    have h2 := deriv_comp_neg oddTheta z
    rw [funext oddTheta_neg, deriv.fun_neg] at h2
    exact (neg_inj.1 h2).symm
  rw [thetaLogDeriv, logDeriv_apply, logDeriv_apply, h1, oddTheta_neg, div_neg]

/-- The pole at `0`. -/
theorem exists_thetaLogDeriv_eq : ∃ p : ℂ → ℂ, AnalyticAt ℂ p 0 ∧
    ∀ᶠ z in 𝓝[≠] 0, thetaLogDeriv z = z⁻¹ + p z := by
  obtain ⟨h0, J, J', -, hJ, hJ', -, hθ⟩ := exists_eq_mul_exp
  have hb := isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)
  refine ⟨fun z => -J' z, DifferentiableOn.analyticAt (s := ball 0 1) (fun z hz =>
    (hJ' z hz).neg.differentiableAt.differentiableWithinAt) hb, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with z hz hz0
  replace hz0 : z ≠ 0 := hz0
  have h1 : oddTheta =ᶠ[𝓝 z] fun z => deriv oddTheta 0 * z * Complex.exp (-J z) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hθ w hw
  have h2 : HasDerivAt (fun z => deriv oddTheta 0 * z * Complex.exp (-J z))
      (deriv oddTheta 0 * 1 * Complex.exp (-J z) +
        deriv oddTheta 0 * z * (Complex.exp (-J z) * -J' z)) z :=
    ((hasDerivAt_id z).const_mul _).mul (hJ z hz).neg.cexp
  rw [thetaLogDeriv, logDeriv_apply, h1.deriv_eq, h2.deriv, h1.self_of_nhds]
  have h3 := Complex.exp_ne_zero (-J z)
  field_simp

/-- A shift by a period preserves the complement of the lattice. -/
theorem add_mem_iff {s : ℂ} (hs : s ∈ periods.lattice) {z : ℂ} :
    z + s ∈ periods.lattice ↔ z ∈ periods.lattice :=
  periods.lattice.add_mem_iff_left hs

/-- `1` is a period. -/
theorem one_mem : (1 : ℂ) ∈ periods.lattice := periods.ω₁_mem_lattice

/-- `i` is a period. -/
theorem I_mem : I ∈ periods.lattice := periods.ω₂_mem_lattice

/-- The derivative of a quasi-periodic function is periodic. -/
theorem deriv_add {g : ℂ → ℂ} {s a : ℂ} (h : ∀ z ∉ periods.lattice, g (z + s) = g z + a) {z : ℂ}
    (hz : z ∉ periods.lattice) : deriv g (z + s) = deriv g z := by
  have h1 : (fun z => g (z + s)) =ᶠ[𝓝 z] fun z => g z + a := by
    filter_upwards [periods.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw using h w hw
  rw [← deriv_comp_add_const, h1.deriv_eq, deriv_add_const]

/-- **Liouville's theorem** for a quasi-periodic function without poles. -/
theorem eq_affine {g : ℂ → ℂ} {a b : ℂ} (h1 : ∀ z ∉ periods.lattice, g (z + 1) = g z + a)
    (hI : ∀ z ∉ periods.lattice, g (z + I) = g z + b)
    (ha : ∀ z ∉ periods.lattice, AnalyticAt ℂ g z) (h0 : ∃ p, AnalyticAt ℂ p 0 ∧ g =ᶠ[𝓝[≠] 0] p) :
    b = a * I ∧ ∃ d, ∀ z ∉ periods.lattice, g z = a * z + d := by
  classical
  -- the derivative, made periodic
  let G : ℂ → ℂ := fun z => if z ∈ periods.lattice then 0 else deriv g z
  have hG : ∀ {s c : ℂ}, s ∈ periods.lattice → (∀ z ∉ periods.lattice, g (z + s) = g z + c) →
      Function.Periodic G s := fun {s c} hs h z => by
    simp only [G, add_mem_iff hs]
    split_ifs with hz
    · rfl
    · exact deriv_add h hz
  have hper : ∀ x, ∀ l ∈ periods.lattice, G (x + l) = G x := by
    intro x l hl
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hl
    exact ((hG one_mem h1).int_mul m).add_period ((hG I_mem hI).int_mul n) x
  have hGe : ∀ x, G =ᶠ[𝓝[≠] x] deriv g := fun x => by
    filter_upwards [FloerAnalysis.PairFunction.eventually_notMem_lattice x] with z hz
      using if_neg hz
  obtain ⟨C, hC⟩ := FloerAnalysis.PairFunction.exists_eq_of_periodic_of_extends hper fun x => by
    by_cases hx : x ∈ periods.lattice
    · obtain ⟨p, hp, he⟩ := h0
      have ht : Tendsto (fun z => z - x) (𝓝[≠] x) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto' x _
          (by simp)).mono_left nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ x) using sub_ne_zero.2 hz⟩
      refine ⟨fun z => deriv p (z - x),
        AnalyticAt.fun_comp (by simpa using hp.deriv) (by fun_prop), ?_⟩
      filter_upwards [ht.eventually ((hGe 0).trans he.nhdsNE_deriv)] with z hz
      rw [← hz, ← hper (z - x) x hx, sub_add_cancel]
    · exact ⟨deriv g, (ha x hx).deriv, hGe x⟩
  have hd : ∀ z ∉ periods.lattice, deriv g z = C := fun z hz => hC z _ (ha z hz).deriv (hGe z)
  -- the function itself
  obtain ⟨d, hgd⟩ : ∃ d, ∀ z ∉ periods.lattice, g z = C * z + d := by
    have hh : (1 / 2 : ℂ) ∉ periods.lattice := periods.ω₁_div_two_notMem_lattice
    refine ⟨g (1 / 2) - C * (1 / 2), fun z hz => ?_⟩
    have h2 : ∀ z ∉ periods.lattice, HasDerivAt (fun z => g z - C * z) 0 z := fun z hz => by
      have h3 := (ha z hz).differentiableAt.hasDerivAt.sub ((hasDerivAt_id z).const_mul C)
      rw [hd z hz, mul_one, sub_self] at h3
      exact h3
    have h3 := periods.isClosed_lattice.isOpen_compl.is_const_of_deriv_eq_zero
      isPreconnected_compl_lattice (fun z hz => (h2 z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (h2 z hz).deriv) hz hh
    linear_combination h3
  have hh : (1 / 2 : ℂ) ∉ periods.lattice := periods.ω₁_div_two_notMem_lattice
  have h2 := h1 _ hh
  have h3 := hI _ hh
  rw [hgd _ hh, hgd _ ((add_mem_iff one_mem).not.2 hh)] at h2
  rw [hgd _ hh, hgd _ ((add_mem_iff I_mem).not.2 hh)] at h3
  have h4 : C = a := by linear_combination h2
  subst h4
  exact ⟨by linear_combination -h3, d, hgd⟩

/-- The iterated derivatives of `ζ` are periodic, except for `ζ` itself. -/
theorem iterate_deriv_add {s a : ℂ}
    (h : ∀ z ∉ periods.lattice, thetaLogDeriv (z + s) = thetaLogDeriv z + a) (k : ℕ) :
    ∀ z ∉ periods.lattice,
      deriv^[k + 1] thetaLogDeriv (z + s) = deriv^[k + 1] thetaLogDeriv z := by
  induction k with
  | zero => exact fun z hz => deriv_add h hz
  | succ k ih =>
    intro z hz
    rw [Function.iterate_succ_apply']
    exact deriv_add (a := 0) (fun z hz => by rw [ih z hz, add_zero]) hz

/-- The iterated derivatives of `ζ` are analytic off the periods. -/
theorem analyticAt_iterate_deriv {z : ℂ} (hz : z ∉ periods.lattice) (k : ℕ) :
    AnalyticAt ℂ (deriv^[k] thetaLogDeriv) z := by
  induction k with
  | zero => exact analyticAt_thetaLogDeriv hz
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.deriv

/-- The expansion of `ζ` in a multiple of the coordinate: a simple pole and odd powers. -/
theorem exists_hasLaurentSeriesAt_thetaLogDeriv {c : ℂ} (hc : c ≠ 0) : ∃ F : LaurentSeries ℂ,
    HasLaurentSeriesAt (fun w => thetaLogDeriv (c * w)) F 0 ∧ F.coeff (-1) = c⁻¹ ∧
      (∀ n : ℤ, n < -1 → F.coeff n = 0) ∧ ∀ n : ℤ, Even n → F.coeff n = 0 := by
  obtain ⟨p, hp, he⟩ := exists_thetaLogDeriv_eq
  have h1 : AnalyticAt ℂ (fun w => (w - 0) ^ 0 • p (c * w)) 0 := by
    simp only [pow_zero, one_smul]
    exact AnalyticAt.fun_comp (by simpa using hp) (by fun_prop)
  obtain ⟨P, hP, hP0⟩ := Laurent.exists_hasLaurentSeriesAt_of_analyticAt h1
  have ht : Tendsto (fun w : ℂ => c * w) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).mono_left
      nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0) using mul_ne_zero hc hw⟩
  have hF : HasLaurentSeriesAt (fun w => thetaLogDeriv (c * w))
      (HahnSeries.single (-1) c⁻¹ + P) 0 :=
    Laurent.congr (Laurent.add (Laurent.hasLaurentSeriesAt_single (-1) c⁻¹) hP) (by
      filter_upwards [ht.eventually he] with w hw
      rw [hw, sub_zero, zpow_neg_one, mul_inv])
  refine ⟨_, hF, ?_, fun n hn => ?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_add, HahnSeries.coeff_single_same, hP0 _ (by norm_num), add_zero]
  · rw [HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne (by omega), hP0 _ (by push_cast; omega),
      add_zero]
  · have h2 := Laurent.eq_of_hasLaurentSeriesAt (Laurent.hasLaurentSeriesAt_neg hF)
      (Laurent.smul (-1) hF) (Eventually.of_forall fun w => by
        simp only [mul_neg, thetaLogDeriv_neg, neg_one_mul])
    have h3 := congrArg (fun F => HahnSeries.coeff F n) h2
    replace h3 : (-1 : ℂ) ^ n * HahnSeries.coeff (HahnSeries.single (-1) c⁻¹ + P) n =
      -1 * HahnSeries.coeff (HahnSeries.single (-1) c⁻¹ + P) n := h3
    rw [hn.neg_one_zpow] at h3
    linear_combination h3 / 2

/-- **Elliptic functions whose poles are periods** are a constant plus a combination of the
derivatives of `ζ`. -/
theorem exists_eq_add_sum {f : ℂ → ℂ} (h1 : ∀ z ∉ periods.lattice, f (z + 1) = f z)
    (hI : ∀ z ∉ periods.lattice, f (z + I) = f z) (ha : ∀ z ∉ periods.lattice, AnalyticAt ℂ f z)
    (hm : MeromorphicAt f 0) : ∃ (d : ℂ) (N : ℕ) (c : ℕ → ℂ), ∀ z ∉ periods.lattice,
      f z = d + ∑ k ∈ Finset.range (N + 1), c k * deriv^[k + 1] thetaLogDeriv z := by
  obtain ⟨F, hF⟩ := Laurent.exists_hasLaurentSeriesAt hm
  obtain ⟨N, hN⟩ := Laurent.exists_coeff_eq_zero F
  obtain ⟨Z, hZ, hZ1, hZ0, -⟩ := exists_hasLaurentSeriesAt_thetaLogDeriv one_ne_zero
  simp only [one_mul, inv_one] at hZ hZ1
  let c : ℕ → ℂ := fun k => F.coeff (-(k : ℤ) - 1) / ((-1) ^ k * k.factorial)
  -- the difference has no poles
  let g : ℂ → ℂ := fun z => f z + ∑ k ∈ Finset.range (N + 2), -c k * deriv^[k] thetaLogDeriv z
  have hg : HasLaurentSeriesAt g
      (F + ∑ k ∈ Finset.range (N + 2), -c k • (LaurentSeries.derivative ℂ)^[k] Z) 0 :=
    Laurent.add hF (Laurent.sum _ fun k _ =>
      Laurent.smul _ (Laurent.hasLaurentSeriesAt_iterate hZ k))
  have h0 := Laurent.exists_analyticAt hg fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    rw [HahnSeries.coeff_add, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, Laurent.coeff_iterate_derivative_neg hZ0, hZ1, mul_one,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
    have h2 : ((-1) ^ m * m.factorial : ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero m (neg_ne_zero.2 one_ne_zero))
        (Nat.cast_ne_zero.2 m.factorial_ne_zero)
    split_ifs with h
    · rw [neg_mul, div_mul_cancel₀ _ h2, add_neg_cancel]
    · rw [hN _ (by omega), add_zero]
  have hs : ∀ {s a : ℂ}, (∀ z ∉ periods.lattice, f (z + s) = f z) →
      (∀ z ∉ periods.lattice, thetaLogDeriv (z + s) = thetaLogDeriv z + a) →
        ∀ z ∉ periods.lattice, g (z + s) = g z + -c 0 * a := fun h2 h3 z hz => by
    simp only [g, Finset.sum_range_succ' _ (N + 1), iterate_deriv_add h3 _ z hz,
      Function.iterate_zero, id, h2 z hz, h3 z hz]
    ring
  obtain ⟨h2, d, hd⟩ := eq_affine (hs h1 (a := 0) fun z _ => by
    rw [thetaLogDeriv_add_one, add_zero]) (hs hI (a := -(2 * π * I)) fun z hz => by
      rw [thetaLogDeriv_add_I hz, sub_eq_add_neg]) (fun z hz => by
      have := ha z hz
      have := analyticAt_iterate_deriv hz
      fun_prop) h0
  have hc0 : c 0 = 0 := by
    have h3 : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    simpa [h3] using h2
  refine ⟨d, N, fun k => c (k + 1), fun z hz => ?_⟩
  have h3 := hd z hz
  simp only [g, Finset.sum_range_succ' _ (N + 1), hc0, neg_zero, zero_mul, add_zero, zero_add,
    neg_mul, Finset.sum_neg_distrib] at h3
  linear_combination h3

/-- Shifts by multiples of a period. -/
theorem add_int_mul {f : ℂ → ℂ} {s a : ℂ} (hs : s ∈ periods.lattice)
    (h : ∀ z ∉ periods.lattice, f (z + s) = f z + a) (n : ℤ) :
    ∀ z ∉ periods.lattice, f (z + n * s) = f z + n * a := by
  have hn : ∀ (n : ℤ) {z : ℂ}, z ∉ periods.lattice → z + n * s ∉ periods.lattice := fun n z hz =>
    (add_mem_iff (by simpa using periods.lattice.smul_mem n hs)).not.2 hz
  induction n with
  | zero => simp
  | succ n ih =>
    intro z hz
    have h1 := h _ (hn n hz)
    rw [ih z hz] at h1
    push_cast at h1 ⊢
    rw [add_mul, one_mul, ← add_assoc, h1]
    ring
  | pred n ih =>
    intro z hz
    have h1 := h _ (hn (-n - 1) hz)
    have h2 := ih z hz
    push_cast at h1 h2 ⊢
    rw [show z + (-(n : ℂ) - 1) * s + s = z + -n * s by ring, h2] at h1
    linear_combination -h1

/-- The function `ζ` after the shift by any period. -/
theorem thetaLogDeriv_add_int {z : ℂ} (hz : z ∉ periods.lattice) (m n : ℤ) :
    thetaLogDeriv (z + (m + n * I)) = thetaLogDeriv z - 2 * π * I * n := by
  have h1 := add_int_mul (f := thetaLogDeriv) one_mem (a := 0)
    (fun z _ => by rw [thetaLogDeriv_add_one, add_zero]) m z hz
  have h2 := add_int_mul (f := thetaLogDeriv) I_mem (a := -(2 * π * I))
    (fun z hz => by rw [thetaLogDeriv_add_I hz, sub_eq_add_neg]) n (z + m * 1)
    ((add_mem_iff (by simpa using periods.lattice.smul_mem m one_mem)).not.2 hz)
  rw [h1, mul_one] at h2
  rw [← add_assoc, h2]
  ring

end ComplementaryLemmas.TorusState

end
