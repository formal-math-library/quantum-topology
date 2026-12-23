import Canon.KnotResurgence.Asymptotics
import Canon.ColoredJones.OfLink.Sanity
import Canon.Kashaev.OfLink.Sanity
import Canon.Lemmas.ColoredJones.DeformedRoot
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.KnotResurgence.FigureEightExpansion
import Canon.Lemmas.KnotResurgence.FigureEightKashaev
import Canon.Lemmas.KnotResurgence.TrivialConnection

/-!
# Tests: the trivial connection and the asymptotics of the Kashaev invariant

* the series of the trivial connection exists for every knot, is unique and is the row of degree
  `0` of the Melvin–Morton expansion; it is `1` for the unknot and not `0`, begins `1 - h²` for
  the figure-eight knot, and tells the trefoils apart in the coefficient `∓2` of `h³`;
* a sequence `N^(3/2) exp (N V/2π i) (2 + 3/N)` has the series `2 + 3 X`; series are unique;
* the figure-eight knot has a series, with exponent `6 Λ(π/3) i` and constant term `3^(-1/4)`;
* the exponent of a knot is determined exactly modulo `4π²`, and the growth is
  `log ‖⟨K⟩_N‖ = N Im V/2π + (3/2) log N + log ‖a₀‖ + o(1)`; so for the figure-eight knot `Im V`
  is the volume `2.0298…`, and the unknot, with `⟨K⟩_N = 1`, has no series at all;
* the invariants of the figure-eight knot are Kashaev's sums.
-/

noncomputable section

open scoped Manifold Real Nat

open Filter LaurentPolynomial

namespace KnotResurgence.AsymptoticsSanity

open ColoredJones

/-! ### The trivial connection -/

theorem isTrivialConnectionSeries_unique
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {f g : PowerSeries ℂ} (hf : IsTrivialConnectionSeries K f)
    (hg : IsTrivialConnectionSeries K g) : f = g := by
  ext k
  obtain ⟨P, hP0, hP⟩ := hf k
  obtain ⟨Q, hQ0, hQ⟩ := hg k
  have h : P = Q := Polynomial.eq_of_infinite_eval_eq P Q
    (Set.infinite_of_injective_forall_mem (f := fun N : ℕ => ((N + 1 : ℕ) : ℂ))
      (fun a b hab => by simpa using hab)
      fun N => by simp only [Set.mem_ofPred_eq]; rw [hP _ (by omega), hQ _ (by omega)])
  rw [hP0, hQ0, h]

theorem isTrivialConnectionSeries_unknot :
    IsTrivialConnectionSeries Knot.unknot.toSphere 1 := fun k => by
  refine ⟨Polynomial.C (if k = 0 then 1 else 0), by rcases k with - | k <;> simp,
    fun N hN => ?_⟩
  rw [OfLinkSanity.ofLink_unknot N hN, show (1 : ℤ[T;T⁻¹]) = C 1 * T 0 by simp,
    ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  rcases k with - | k <;> simp

theorem not_isTrivialConnectionSeries_unknot_zero :
    ¬ IsTrivialConnectionSeries Knot.unknot.toSphere 0 := fun h => by
  simpa using congrArg (PowerSeries.coeff 0)
    (isTrivialConnectionSeries_unique h isTrivialConnectionSeries_unknot)

/-- The `h`-adic coefficient of the definition as a moment. -/
theorem sum_quarter (P : ℤ[T;T⁻¹]) (k : ℕ) :
    (P.coeff.sum fun i c => (c : ℂ) * ((i : ℂ) / 4) ^ k / (k ! : ℂ)) =
      ((4 : ℂ) ^ k * (k ! : ℂ))⁻¹ * P.coeff.sum fun i c => (c : ℂ) * (i : ℂ) ^ k := by
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [div_pow]
  field_simp

theorem exists_isTrivialConnectionSeries_figureEight :
    ∃ f, IsTrivialConnectionSeries Knot.figureEight.toSphere f := by
  choose P hP using exists_polynomial_moment_figureEight
  refine ⟨PowerSeries.mk fun k => ((4 : ℂ) ^ k * (k ! : ℂ))⁻¹ * (P k).eval 0, fun k =>
    ⟨Polynomial.C ((4 : ℂ) ^ k * (k ! : ℂ))⁻¹ * P k, by simp, fun N hN => ?_⟩⟩
  rw [Polynomial.eval_mul, Polynomial.eval_C, hP k N hN, sum_quarter]

/-- The coefficient of `h²` is the value at colour `0` of `N² - 1`. -/
theorem coeff_two_figureEight {f : PowerSeries ℂ}
    (hf : IsTrivialConnectionSeries Knot.figureEight.toSphere f) :
    PowerSeries.coeff 2 f = -1 := by
  obtain ⟨P, hP0, hP⟩ := hf 2
  have h : P = Polynomial.X ^ 2 - 1 := Polynomial.eq_of_infinite_eval_eq _ _
    (Set.infinite_of_injective_forall_mem (f := fun N : ℕ => ((N + 1 : ℕ) : ℂ))
      (fun a b hab => by simpa using hab) fun N => by
        simp only [Set.mem_ofPred_eq]
        rw [hP _ (by omega), sum_quarter, moment_two_figureEight _ (by omega)]
        simp [Nat.factorial]
        ring)
  simp [hP0, h]

theorem coeff_zero_figureEight {f : PowerSeries ℂ}
    (hf : IsTrivialConnectionSeries Knot.figureEight.toSphere f) :
    PowerSeries.coeff 0 f = 1 := by
  obtain ⟨P, hP0, hP⟩ := hf 0
  have h : P = 1 := Polynomial.eq_of_infinite_eval_eq _ _
    (Set.infinite_of_injective_forall_mem (f := fun N : ℕ => ((N + 1 : ℕ) : ℂ))
      (fun a b hab => by simpa using hab) fun N => by
        simp only [Set.mem_ofPred_eq]
        rw [hP _ (by omega), sum_quarter, moment_figureEight_eq]
        simp only [Nat.zero_div, zero_add, Finset.sum_range_one, Finset.prod_range_zero,
          if_pos (show 0 < N + 1 by omega)]
        rw [show (1 : ℤ[T;T⁻¹]) = C 1 * T 0 by simp, ← single_eq_C_mul_T,
          AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
        simp)
  simp [hP0, h]

/-- Every knot has exactly one series, the row of degree `0` in the colour of the Melvin–Morton
expansion read at `q = e^h`. -/
theorem isTrivialConnectionSeries_iff
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {f : PowerSeries ℂ} :
    IsTrivialConnectionSeries K f ↔ ∀ k, PowerSeries.coeff k f =
      ((∑ n ∈ Finset.range (k + 1), MelvinMorton.reducedExpansionCoeff K 0 n *
        PowerSeries.coeff k ((PowerSeries.exp ℚ - 1) ^ n) : ℚ) : ℂ) := by
  refine ⟨fun h k => ?_, fun h => ?_⟩
  · rw [h.eq (isTrivialConnectionSeries_trivialConnectionSum K), trivialConnectionSum,
      PowerSeries.coeff_mk]
  · have e : f = trivialConnectionSum K := by
      ext k
      rw [h k, trivialConnectionSum, PowerSeries.coeff_mk]
    exact e ▸ isTrivialConnectionSeries_trivialConnectionSum K

/-- The right-handed trefoil begins `1 + h² - 2h³`, its mirror image `1 + h² + 2h³`. -/
theorem coeff_trefoils {f g : PowerSeries ℂ}
    (hf : IsTrivialConnectionSeries Knot.rightTrefoil.toSphere f)
    (hg : IsTrivialConnectionSeries Knot.leftTrefoil.toSphere g) :
    PowerSeries.coeff 2 f = 1 ∧ PowerSeries.coeff 3 f = -2 ∧
      PowerSeries.coeff 2 g = 1 ∧ PowerSeries.coeff 3 g = 2 := by
  have key : ∀ x ∈ [(Knot.rightTrefoil.toSphere, 2, (1 : ℂ)), (Knot.rightTrefoil.toSphere, 3, -2),
      (Knot.leftTrefoil.toSphere, 2, 1), (Knot.leftTrefoil.toSphere, 3, 2)],
      ∀ h, IsTrivialConnectionSeries x.1 h → PowerSeries.coeff x.2.1 h = x.2.2 := by
    intro x hx h hh
    obtain ⟨P, hP0, hP⟩ := exists_momentPolynomial_trefoils x hx
    obtain ⟨Q, hQ0, hQ⟩ := hh x.2.1
    have e : P = Q := Polynomial.eq_of_infinite_eval_eq P Q
      (Set.infinite_of_injective_forall_mem (f := fun N : ℕ => ((N + 1 : ℕ) : ℂ))
        (fun a b hab => by simpa using hab)
        fun N => by simp only [Set.mem_ofPred_eq]; rw [hP _ (by omega), hQ _ (by omega)])
    rw [hQ0, ← e, hP0]
  exact ⟨key (Knot.rightTrefoil.toSphere, 2, 1) (by simp) f hf,
    key (Knot.rightTrefoil.toSphere, 3, -2) (by simp) f hf,
    key (Knot.leftTrefoil.toSphere, 2, 1) (by simp) g hg,
    key (Knot.leftTrefoil.toSphere, 3, 2) (by simp) g hg⟩

/-- The two trefoils share no series. -/
theorem not_isTrivialConnectionSeries_rightTrefoil {g : PowerSeries ℂ}
    (hg : IsTrivialConnectionSeries Knot.leftTrefoil.toSphere g) :
    ¬ IsTrivialConnectionSeries Knot.rightTrefoil.toSphere g := fun h => by
  obtain ⟨-, h3, -, h3'⟩ := coeff_trefoils h hg
  rw [h3] at h3'
  norm_num at h3'

/-! ### The asymptotics of the Kashaev invariant -/

open Kashaev (HasExponentialExpansion)

theorem eq_zero_of_isBigO {c : ℂ} (k : ℕ)
    (h : (fun N : ℕ => c * ((N : ℂ)⁻¹) ^ k) =O[atTop] fun N : ℕ => ((N : ℝ)⁻¹) ^ (k + 1)) :
    c = 0 := by
  obtain ⟨C, hC⟩ := h.bound
  have h2 : ∀ᶠ N : ℕ in atTop, ‖c‖ ≤ C * (N : ℝ)⁻¹ := by
    filter_upwards [hC, eventually_gt_atTop 0] with N hN hpos
    have hp : (0 : ℝ) < ((N : ℝ)⁻¹) ^ k := by positivity
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast, norm_pow, norm_inv, Real.norm_natCast,
      pow_succ', ← mul_assoc] at hN
    exact le_of_mul_le_mul_right hN hp
  have h3 : Tendsto (fun N : ℕ => C * (N : ℝ)⁻¹) atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_nhds_zero_nat.const_mul C
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds h3 h2)

/-- A sequence has one series at most at a given exponent. -/
theorem hasExponentialExpansion_unique {a : ℕ → ℂ} {V : ℂ} {f g : PowerSeries ℂ}
    (hf : HasExponentialExpansion a V f) (hg : HasExponentialExpansion a V g) : f = g := by
  ext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    refine sub_eq_zero.mp (eq_zero_of_isBigO k (((hg.2 (k + 1)).sub (hf.2 (k + 1))).congr_left ?_))
    intro N
    have hsum : ∑ j ∈ Finset.range k, PowerSeries.coeff j f * ((N : ℂ)⁻¹) ^ j =
        ∑ j ∈ Finset.range k, PowerSeries.coeff j g * ((N : ℂ)⁻¹) ^ j :=
      Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj)]
    simp only [Finset.sum_range_succ, hsum]
    ring

/-- At a given exponent a knot has one series at most. -/
theorem hasAsymptoticSeries_unique
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {V : ℂ}
    {f g : PowerSeries ℂ} (hf : Kashaev.HasAsymptoticSeries K V f)
    (hg : Kashaev.HasAsymptoticSeries K V g) : f = g :=
  hasExponentialExpansion_unique hf hg

/-- The notion is the expansion of the sequence `N ↦ ⟨K⟩_N`. -/
theorem hasAsymptoticSeries_iff
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (V : ℂ)
    (f : PowerSeries ℂ) :
    Kashaev.HasAsymptoticSeries K V f ↔ HasExponentialExpansion (Kashaev.ofLink K) V f :=
  Iff.rfl

/-- The normalisation is not `0`. -/
theorem normalization_ne_zero (V : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℂ) ^ (3 / 2 : ℂ) * Complex.exp (N * V / (2 * π * Complex.I)) ≠ 0 :=
  mul_ne_zero (by
    have : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp [Complex.cpow_eq_zero_iff, this]) (Complex.exp_ne_zero _)

/-- The sequence `N^(3/2) exp (N V / (2 π i)) (2 + 3/N)` has the series `2 + 3 X`. -/
theorem hasExponentialExpansion_model (V : ℂ) :
    HasExponentialExpansion (fun N : ℕ => (N : ℂ) ^ (3 / 2 : ℂ) *
        Complex.exp (N * V / (2 * π * Complex.I)) * (2 + 3 * (N : ℂ)⁻¹)) V
      (PowerSeries.C 2 + PowerSeries.C 3 * PowerSeries.X) := by
  refine ⟨by simp, fun M => ?_⟩
  have hrem : (fun N : ℕ => (2 + 3 * (N : ℂ)⁻¹) - ∑ k ∈ Finset.range M,
      PowerSeries.coeff k (PowerSeries.C 2 + PowerSeries.C 3 * PowerSeries.X) *
        ((N : ℂ)⁻¹) ^ k) =O[atTop] fun N : ℕ => ((N : ℝ)⁻¹) ^ M := by
    refine Asymptotics.IsBigO.of_bound 5 ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hinv : ((N : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
    rcases M with - | - | M
    · simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, norm_one, mul_one]
      refine (norm_add_le _ _).trans ?_
      norm_num [norm_mul, norm_inv]
      linarith
    · simp [norm_inv]
      nlinarith [inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) N)]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_eq_zero fun j _ => by simp [PowerSeries.coeff_X]]
      simp
      rw [show (2 : ℂ) + 3 * (N : ℂ)⁻¹ - (3 * (N : ℂ)⁻¹ + 2) = 0 by ring, norm_zero]
      positivity
  refine hrem.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [mul_div_cancel_left₀ _ (normalization_ne_zero V hN)]

/-- The exponent counts modulo `4π²`. -/
theorem hasAsymptoticSeries_add_period
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (V : ℂ)
    (f : PowerSeries ℂ) :
    Kashaev.HasAsymptoticSeries K (V + 4 * π ^ 2) f ↔ Kashaev.HasAsymptoticSeries K V f := by
  have h : ∀ N : ℕ, Complex.exp (N * (V + 4 * π ^ 2) / (2 * π * Complex.I)) =
      Complex.exp (N * V / (2 * π * Complex.I)) := fun N => by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-N, ?_⟩
    push_cast
    field_simp
    linear_combination (4 * (N : ℂ) * π ^ 2) * Complex.I_sq
  simp only [Kashaev.HasAsymptoticSeries, HasExponentialExpansion, h]

/-- The modulus of the normalisation. -/
theorem norm_normalization (V : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    ‖(N : ℂ) ^ (3 / 2 : ℂ) * Complex.exp (N * V / (2 * π * Complex.I))‖ =
      (N : ℝ) ^ (3 / 2 : ℝ) * Real.exp (N * V.im / (2 * π)) := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (N : ℂ) * V / (2 * π * Complex.I) =
      ((N / (2 * π) : ℝ) : ℂ) * (-Complex.I * V) := by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
    linear_combination (N : ℂ) * V * Complex.I_sq
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
    Complex.ofReal_natCast, e, Complex.norm_exp, Complex.re_ofReal_mul]
  norm_num
  ring_nf
  simp

/-- The quotient by the normalisation tends to the constant term. -/
theorem tendsto_quotient {a : ℕ → ℂ} {V : ℂ} {f : PowerSeries ℂ}
    (hf : HasExponentialExpansion a V f) :
    Tendsto (fun N : ℕ => a N / ((N : ℂ) ^ (3 / 2 : ℂ) *
      Complex.exp (N * V / (2 * π * Complex.I)))) atTop (nhds (PowerSeries.coeff 0 f)) := by
  have ht := ((hf.2 1).trans_tendsto (show Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) ^ 1) atTop (nhds 0) by
    simpa using tendsto_inv_atTop_nhds_zero_nat)).add_const (PowerSeries.coeff 0 f)
  rw [zero_add] at ht
  simpa only [Finset.sum_range_one, pow_zero, mul_one, sub_add_cancel] using ht

/-- The growth is `N^(3/2) exp (N Im V/2π)`. -/
theorem tendsto_log_sub {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {V : ℂ} {f : PowerSeries ℂ} (hf : Kashaev.HasAsymptoticSeries K V f) :
    Tendsto (fun N : ℕ => Real.log ‖Kashaev.ofLink K N‖ - V.im / (2 * π) * N -
      3 / 2 * Real.log N) atTop (nhds (Real.log ‖PowerSeries.coeff 0 f‖)) := by
  have h0 := hf.1
  have ht := tendsto_quotient hf
  refine (ht.norm.log (norm_ne_zero_iff.2 h0)).congr' ?_
  filter_upwards [eventually_ge_atTop 1, ht.eventually_ne h0] with N hN hne
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hK : Kashaev.ofLink K N ≠ 0 := fun h => hne (by simp [h])
  rw [norm_div, norm_normalization V hN, Real.log_div (norm_ne_zero_iff.2 hK) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_rpow hpos, Real.log_exp]
  ring

/-- So `log ‖⟨K⟩_N‖ / N` tends to `Im V/2π`. -/
theorem tendsto_log_div {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {V : ℂ} {f : PowerSeries ℂ} (hf : Kashaev.HasAsymptoticSeries K V f) :
    Tendsto (fun N : ℕ => Real.log ‖Kashaev.ofLink K N‖ / N) atTop (nhds (V.im / (2 * π))) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N / N) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
  have h1 := (((tendsto_log_sub hf).div_atTop tendsto_natCast_atTop_atTop).add
    (hlog.const_mul (3 / 2))).add_const (V.im / (2 * π))
  rw [mul_zero, zero_add, zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp
  ring

/-- A knot determines the exponent modulo `4π²`. -/
theorem hasAsymptoticSeries_exponent_unique
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {V W : ℂ}
    {f g : PowerSeries ℂ} (hf : Kashaev.HasAsymptoticSeries K V f)
    (hg : Kashaev.HasAsymptoticSeries K W g) : ∃ m : ℤ, W - V = m * (4 * π ^ 2) := by
  set w := Complex.exp ((W - V) / (2 * π * Complex.I))
  have hg0 := hg.1
  have hw : Tendsto (fun N : ℕ => w ^ N) atTop
      (nhds (PowerSeries.coeff 0 f / PowerSeries.coeff 0 g)) := by
    refine ((tendsto_quotient hf).div (tendsto_quotient hg) hg0).congr' ?_
    filter_upwards [eventually_ge_atTop 1, (tendsto_quotient hg).eventually_ne hg0] with N hN hne
    have hK : Kashaev.ofLink K N ≠ 0 := fun h => hne (by simp [h])
    have e : w ^ N = Complex.exp (N * W / (2 * π * Complex.I)) /
        Complex.exp (N * V / (2 * π * Complex.I)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_sub]
      ring_nf
    have hc := normalization_ne_zero V hN
    have hd := normalization_ne_zero W hN
    rw [e, Pi.div_apply]
    field_simp
    exact div_self (left_ne_zero_of_mul hc)
  have h1 : w = 1 := by
    have h2 := (hw.comp (tendsto_add_atTop_nat 1)).congr fun N => pow_succ w N
    have h3 := tendsto_nhds_unique h2 (hw.mul_const w)
    exact (mul_eq_left₀ (div_ne_zero hf.1 hg0)).1 h3.symm
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨-m, ?_⟩
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp at hm
  push_cast
  linear_combination hm + 4 * (m : ℂ) * (π : ℂ) ^ 2 * Complex.I_sq

/-- The volume conjecture for the figure-eight knot, for Kashaev's invariant. -/
theorem tendsto_log_figureEight :
    (∀ᶠ N : ℕ in atTop, Kashaev.ofLink Knot.figureEight.toSphere N ≠ 0) ∧
      Tendsto (fun N : ℕ => Real.log ‖Kashaev.ofLink Knot.figureEight.toSphere N‖ / N) atTop
        (nhds (6 * Hyperbolic.lobachevsky (π / 3) / (2 * π))) := by
  obtain ⟨h1, h2⟩ := ColoredJones.eventually_ne_zero_and_tendsto_ofLink_figureEight_one
    (Knot.Link.IsotopicB.refl Knot.figureEight.toSphere)
  constructor
  · filter_upwards [h1, eventually_ge_atTop 1] with N h hN
    rwa [Kashaev.OfLinkSanity.ofLink_eq_eval₂_coloredJones (by omega)]
  · refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Kashaev.OfLinkSanity.ofLink_eq_eval₂_coloredJones (by omega)]

/-- The figure-eight knot: every series has `Im V` equal to the volume. -/
theorem im_eq_volume_figureEight {V : ℂ} {f : PowerSeries ℂ}
    (hf : Kashaev.HasAsymptoticSeries Knot.figureEight.toSphere V f) :
    V.im = 6 * Hyperbolic.lobachevsky (π / 3) := by
  have h := tendsto_nhds_unique (tendsto_log_div hf) tendsto_log_figureEight.2
  rwa [div_left_inj' (by positivity : (2 * π : ℝ) ≠ 0)] at h

/-- A real example: the invariants of the figure-eight knot are Kashaev's sums, and they have an
asymptotic series. They grow like `3^(-1/4) N^(3/2) exp (N v/2π)`, where `v` is the volume of the
complement. -/
theorem exists_hasAsymptoticSeries_figureEight :
    (∀ N : ℕ, N ≠ 0 → Kashaev.ofLink Knot.figureEight.toSphere N =
      ∑ k ∈ Finset.range N, ∏ i ∈ Finset.range k,
        ((Complex.normSq (1 - Complex.exp (2 * π * Complex.I / N) ^ (i + 1)) : ℝ) : ℂ)) ∧
      ∃ f : PowerSeries ℂ, PowerSeries.coeff 0 f = ((3 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) ∧
        Kashaev.HasAsymptoticSeries Knot.figureEight.toSphere
          ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) * Complex.I) f := by
  refine ⟨fun _ hN => Kashaev.OfLinkSanity.ofLink_figureEight hN, ?_⟩
  obtain ⟨f, h0, hf⟩ := FurtherNotions.FigureEight.exists_powerSeries_kashaev
  refine ⟨f, h0, by rw [h0]; exact Complex.ofReal_ne_zero.2 (by positivity), fun M => ?_⟩
  refine (hf _ (Knot.Link.IsotopicB.refl _) M).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Kashaev.OfLinkSanity.ofLink_eq_eval₂_coloredJones (by omega)]

/-- The invariants of the figure-eight knot are Kashaev's sums `∑_{k < N} ∏_{i = 1}^{k} |1 - q^i|²`
at `q = exp (2πi/N)`, and they have a series with the constant term `3^(-1/4)`. -/
theorem ofLink_figureEight_and_exists_hasAsymptoticSeries :
    (∀ N : ℕ, N ≠ 0 → Kashaev.ofLink Knot.figureEight.toSphere N =
      ∑ k ∈ Finset.range N, ∏ i ∈ Finset.range k,
        ((Complex.normSq (1 - Complex.exp (2 * π * Complex.I / N) ^ (i + 1)) : ℝ) : ℂ)) ∧
      ∃ f : PowerSeries ℂ, PowerSeries.coeff 0 f = ((3 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) ∧
        Kashaev.HasAsymptoticSeries Knot.figureEight.toSphere
          ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) * Complex.I) f :=
  exists_hasAsymptoticSeries_figureEight

/-- The figure-eight knot has no series at a real exponent, or above the volume. -/
theorem not_hasAsymptoticSeries_figureEight :
    ∀ a : ℝ, (a = 0 ∨ 6 * Hyperbolic.lobachevsky (π / 3) < a) → ∀ f,
      ¬ Kashaev.HasAsymptoticSeries Knot.figureEight.toSphere (a * Complex.I) f := by
  intro a ha f hf
  have h := im_eq_volume_figureEight hf
  have := Hyperbolic.six_mul_lobachevsky_pi_div_three_bounds.1
  simp at h
  rcases ha with rfl | ha <;> linarith

/-- The unknot, whose invariants are all `1`, has no series at any exponent. -/
theorem not_hasAsymptoticSeries_unknot :
    (∀ N : ℕ, 1 ≤ N → Kashaev.ofLink Knot.unknot.toSphere N = 1) ∧
      ∀ V f, ¬ Kashaev.HasAsymptoticSeries Knot.unknot.toSphere V f := by
  have h1 : ∀ N : ℕ, 1 ≤ N → Kashaev.ofLink Knot.unknot.toSphere N = 1 :=
    fun N hN => Kashaev.OfLinkSanity.ofLink_unknot (by omega)
  refine ⟨h1, fun V f hf => ?_⟩
  have hz : Tendsto (fun N : ℕ => Real.log ‖Kashaev.ofLink Knot.unknot.toSphere N‖ / N) atTop
      (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp [h1 N hN]
  have him : V.im = 0 := by
    have := tendsto_nhds_unique (tendsto_log_div hf) hz
    simpa [Real.pi_ne_zero] using this
  have h2 : Tendsto (fun N : ℕ => -(3 / 2 * Real.log N)) atTop
      (nhds (Real.log ‖PowerSeries.coeff 0 f‖)) := by
    refine (tendsto_log_sub hf).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp [h1 N hN, him]
  exact not_tendsto_nhds_of_tendsto_atBot (tendsto_neg_atTop_atBot.comp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 3 / 2))) _ h2

end KnotResurgence.AsymptoticsSanity

end
