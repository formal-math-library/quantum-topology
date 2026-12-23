import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The unramified intertwining integral of `SL(2, ℚ_p)`

The spherical function of an unramified principal series of `SL(2, ℚ_p)`, integrated over the lower
unipotent matrices, is a quotient of two Euler factors (Gindikin and Karpelevich).

## Main results

* `ComplementaryLemmas.UnramifiedIntegral.measure_ball`: the Haar measure of the balls of `ℚ_p`.
* `ComplementaryLemmas.UnramifiedIntegral.sphericalFunction_mul`: the values of the spherical function.
* `ComplementaryLemmas.UnramifiedIntegral.integral_spherical`: the integral of the spherical function.
-/

open MeasureTheory Metric

namespace ComplementaryLemmas.UnramifiedIntegral

/-- The Euler factor `(1 - p ^ (-(s + ν)))⁻¹`: the unramified L-function of the character
`a ↦ ‖a‖ ^ ν` of the torus of `SL(2, ℚ_p)`. -/
noncomputable def eulerFactor (p : ℕ) (ν : Unit → ℂ) (s : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-(s + ν ())))⁻¹

variable {p : ℕ} [hp : Fact p.Prime]

/-- The translate by `i / p ^ (n + 1)` of the ball of radius `p ^ n`. -/
def coset (n : ℕ) (i : Fin p) : Set ℚ_[p] :=
  closedBall (((i : ℕ) : ℚ_[p]) / (p : ℚ_[p]) ^ (n + 1)) ((p : ℝ) ^ n)

/-- A point lies in the translate if `p ^ (n + 1)` times it is `i` modulo `p`. -/
theorem mem_coset_iff (n : ℕ) (i : Fin p) (x : ℚ_[p]) :
    x ∈ coset n i ↔ ‖x * (p : ℚ_[p]) ^ (n + 1) - ((i : ℕ) : ℚ_[p])‖ < 1 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := mod_cast hp.out.ne_zero
  have hp1 : (0 : ℝ) < p := mod_cast hp.out.pos
  have h : x - ((i : ℕ) : ℚ_[p]) / (p : ℚ_[p]) ^ (n + 1) =
      (x * (p : ℚ_[p]) ^ (n + 1) - ((i : ℕ) : ℚ_[p])) / (p : ℚ_[p]) ^ (n + 1) := by
    rw [sub_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hp0)]
  rw [coset, mem_closedBall_iff_norm, h, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul,
    pow_succ' (p : ℝ), ← mul_assoc, mul_le_iff_le_one_left (pow_pos hp1 n), ← le_div_iff₀ hp1,
    one_div]
  have := Padic.norm_le_pow_iff_norm_lt_pow_add_one
    (x * (p : ℚ_[p]) ^ (n + 1) - ((i : ℕ) : ℚ_[p])) (-1)
  simpa using this

/-- The ball of radius `p ^ (n + 1)` is the union of the `p` translates. -/
theorem iUnion_coset (n : ℕ) :
    ⋃ i, coset n i = closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (n + 1)) := by
  have hp1 : (0 : ℝ) < p := mod_cast hp.out.pos
  have hn (x : ℚ_[p]) : ‖x * (p : ℚ_[p]) ^ (n + 1)‖ ≤ 1 ↔ ‖x‖ ≤ (p : ℝ) ^ (n + 1) := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos hp1 _)]
  ext x
  rw [Set.mem_iUnion, mem_closedBall_zero_iff, ← hn]
  constructor
  · rintro ⟨i, hi⟩
    rw [mem_coset_iff] at hi
    have := Padic.nonarchimedean (x * (p : ℚ_[p]) ^ (n + 1) - ((i : ℕ) : ℚ_[p])) ((i : ℕ) : ℚ_[p])
    rw [sub_add_cancel] at this
    exact this.trans (max_le hi.le (mod_cast Padic.norm_int_le_one (p := p) (i : ℕ)))
  · intro hx
    obtain ⟨i, hi, hxi⟩ := PadicInt.exists_mem_range (p := p) ⟨_, hx⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [mem_coset_iff]
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
      ← PadicInt.norm_lt_one_iff_dvd] at hxi
    exact hxi

/-- The translates are disjoint. -/
theorem pairwise_disjoint_coset (n : ℕ) :
    Pairwise (Function.onFun Disjoint (coset (p := p) n)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hi hj
  rw [mem_coset_iff] at hi hj
  refine hij (Fin.ext ?_)
  have h1 : ‖(((i : ℤ) - (j : ℤ) : ℤ) : ℚ_[p])‖ < 1 := by
    have h2 := Padic.nonarchimedean (x * (p : ℚ_[p]) ^ (n + 1) - ((j : ℕ) : ℚ_[p]))
      (-(x * (p : ℚ_[p]) ^ (n + 1) - ((i : ℕ) : ℚ_[p])))
    rw [norm_neg] at h2
    have h3 : x * (p : ℚ_[p]) ^ (n + 1) - ((j : ℕ) : ℚ_[p]) +
        -(x * (p : ℚ_[p]) ^ (n + 1) - ((i : ℕ) : ℚ_[p])) = (((i : ℤ) - (j : ℤ) : ℤ) : ℚ_[p]) := by
      push_cast
      ring
    rw [h3] at h2
    exact h2.trans_lt (max_lt hj hi)
  rw [Padic.norm_intCast_lt_one_iff] at h1
  have h4 := i.2
  have h5 := j.2
  have h6 := Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- The ball of radius `p ^ n`. -/
def ball (n : ℕ) : Set ℚ_[p] := closedBall 0 ((p : ℝ) ^ n)

/-- The balls grow. -/
theorem monotone_ball : Monotone (ball (p := p)) := fun _ _ h =>
  closedBall_subset_closedBall (pow_le_pow_right₀ (mod_cast hp.out.one_le) h)

/-- The balls cover `ℚ_p`. -/
theorem iUnion_ball : ⋃ n, ball (p := p) n = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ (show (1 : ℝ) < p from mod_cast hp.out.one_lt)
  exact Set.mem_iUnion.2 ⟨n, mem_closedBall_zero_iff.2 hn.le⟩

/-- The sphere of radius `p ^ (n + 1)` as the difference of two balls. -/
theorem disjointed_ball_succ (n : ℕ) :
    disjointed (ball (p := p)) (n + 1) = ball (n + 1) \ ball n :=
  monotone_ball.disjointed_succ (not_isMax n)

/-- The function that is `1` on the `p`-adic integers and `‖x‖ ^ (-(ν + 1))` off them. -/
noncomputable def kernel (ν : ℂ) (x : ℚ_[p]) : ℂ :=
  if ‖x‖ ≤ 1 then 1 else (‖x‖ : ℂ) ^ (-(ν + 1))

omit hp in
/-- A complex power of a power of `p`. -/
theorem pow_cpow (n : ℕ) (s : ℂ) : (((p : ℝ) ^ n : ℝ) : ℂ) ^ s = ((p : ℂ) ^ s) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Complex.natCast_mul_natCast_cpow (p ^ n) p s
    push_cast at this ih ⊢
    rw [pow_succ, this, ih, pow_succ]

/-- On the sphere of radius `p ^ n` the function is the `n`-th power of `p ^ (-(ν + 1))`. -/
theorem kernel_of_mem (ν : ℂ) (n : ℕ) {x : ℚ_[p]} (hx : x ∈ disjointed ball n) :
    kernel ν x = ((p : ℂ) ^ (-(ν + 1))) ^ n := by
  cases n with
  | zero =>
    rw [disjointed_zero, ball, pow_zero, mem_closedBall_zero_iff] at hx
    rw [kernel, if_pos hx, pow_zero]
  | succ n =>
    rw [disjointed_ball_succ, ball, ball, Set.mem_sdiff, mem_closedBall_zero_iff,
      mem_closedBall_zero_iff] at hx
    have h1 : ‖x‖ = (p : ℝ) ^ (n + 1) := by
      refine hx.1.antisymm (not_lt.1 fun h => hx.2 ?_)
      have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one x n).2 (mod_cast h)
      exact_mod_cast this
    have h2 : ¬ ‖x‖ ≤ 1 := by
      rw [h1]
      exact not_le.2 (one_lt_pow₀ (mod_cast hp.out.one_lt) n.succ_ne_zero)
    rw [kernel, if_neg h2, h1, pow_cpow]

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] {μ : Measure ℚ_[p]} [μ.IsAddHaarMeasure]

/-- The ball of radius `p ^ n` has the measure `p ^ n` for the Haar measure of total mass `1` on
the `p`-adic integers. -/
theorem measure_ball (h1 : μ (closedBall 0 1) = 1) (n : ℕ) : μ (ball n) = (p : ENNReal) ^ n := by
  induction n with
  | zero => simpa [ball] using h1
  | succ n ih =>
    rw [ball, ← iUnion_coset, measure_iUnion (pairwise_disjoint_coset n) fun i =>
      measurableSet_closedBall, tsum_fintype, Finset.sum_congr rfl fun i _ =>
        show μ (coset n i) = (p : ENNReal) ^ n by
          rw [coset, ← ih, Measure.addHaar_closedBall_center, ball]]
    simp [pow_succ']

/-- There is a Haar measure of total mass `1` on the `p`-adic integers. -/
theorem exists_measure :
    ∃ μ : Measure ℚ_[p], μ.IsAddHaarMeasure ∧ μ (closedBall 0 1) = 1 := by
  let K : TopologicalSpace.PositiveCompacts ℚ_[p] :=
    ⟨⟨closedBall 0 1, isCompact_closedBall 0 1⟩, by
      exact ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 one_pos)⟩⟩
  exact ⟨Measure.addHaarMeasure K, inferInstance, Measure.addHaarMeasure_self⟩

/-- The measure of a sphere. -/
theorem measureReal_disjointed (h1 : μ (closedBall 0 1) = 1) (n : ℕ) :
    μ.real (disjointed ball (n + 1)) = (p : ℝ) ^ (n + 1) - (p : ℝ) ^ n := by
  rw [disjointed_ball_succ, measureReal_sdiff (monotone_ball n.le_succ) measurableSet_closedBall
    (by rw [measure_ball h1]; exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top p))]
  simp [Measure.real, measure_ball h1]

/-- The integral of `kernel ν` over `ℚ_p` is the quotient of the Euler factors `(1 - p ^ (-s))⁻¹` at
`s = ν` and `s = ν + 1`. -/
theorem integral_kernel (h1 : μ (closedBall 0 1) = 1) {ν : ℂ} (hν : 0 < ν.re) :
    ∫ x, kernel ν x ∂μ = (1 - (p : ℂ) ^ (-(ν + 1))) / (1 - (p : ℂ) ^ (-ν)) := by
  have hp0 : (p : ℂ) ≠ 0 := mod_cast hp.out.ne_zero
  have hm (n : ℕ) : MeasurableSet (disjointed (ball (p := p)) n) :=
    MeasurableSet.disjointed (fun _ => measurableSet_closedBall) n
  have hd := disjoint_disjointed (ball (p := p))
  have htop (n : ℕ) : μ (disjointed ball n) ≠ ⊤ := by
    refine ((measure_mono (disjointed_subset ball n)).trans_lt ?_).ne
    rw [measure_ball h1]
    exact (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)).lt_top
  have hint (n : ℕ) : IntegrableOn (kernel ν) (disjointed ball n) μ :=
    (integrableOn_const (C := ((p : ℂ) ^ (-(ν + 1))) ^ n) (htop n)).congr_fun
      (fun x hx => (kernel_of_mem ν n hx).symm) (hm n)
  have hval (n : ℕ) : ∫ x in disjointed ball n, kernel ν x ∂μ =
      (μ.real (disjointed ball n) : ℂ) * ((p : ℂ) ^ (-(ν + 1))) ^ n := by
    rw [setIntegral_congr_fun (hm n) fun x hx => kernel_of_mem ν n hx, setIntegral_const]
    rfl
  have hz : (p : ℂ) * (p : ℂ) ^ (-(ν + 1)) = (p : ℂ) ^ (-ν) := by
    rw [neg_add, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]
    field_simp
  have hz1 : ‖(p : ℂ) ^ (-ν)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.out.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast hp.out.one_lt) (by simpa using hν)
  set w : ℂ := (p : ℂ) ^ (-(ν + 1)) with hw
  set z : ℂ := (p : ℂ) ^ (-ν) with hz'
  have hs (n : ℕ) : (μ.real (disjointed ball (n + 1)) : ℂ) * w ^ (n + 1) = (z - w) * z ^ n := by
    rw [measureReal_disjointed h1, ← hz]
    push_cast
    ring
  have hsum : HasSum (fun n => (μ.real (disjointed ball n) : ℂ) * w ^ n) ((1 - w) / (1 - z)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [hs]
    have h0 : μ.real (disjointed (ball (p := p)) 0) = 1 := by
      simp [disjointed_zero, Measure.real, measure_ball h1]
    have hz2 : (1 - z) ≠ 0 := sub_ne_zero.2 fun h => by simp [← h] at hz1
    have h3 : (1 - w) / (1 - z) - ∑ i ∈ Finset.range 1,
        (μ.real (disjointed (ball (p := p)) i) : ℂ) * w ^ i = (z - w) * (1 - z)⁻¹ := by
      simp only [Finset.range_one, Finset.sum_singleton, h0, Complex.ofReal_one]
      field_simp
      ring
    rw [h3]
    exact (hasSum_geometric_of_norm_lt_one hz1).mul_left (z - w)
  have hU : ⋃ n, disjointed (ball (p := p)) n = Set.univ := iUnion_disjointed.trans iUnion_ball
  rw [← setIntegral_univ, ← hU, integral_iUnion hm hd, tsum_congr hval]
  · exact hsum.tsum_eq
  · refine integrableOn_iUnion_of_summable_integral_norm hint ?_
    have hn (n : ℕ) : ∫ x in disjointed ball n, ‖kernel ν x‖ ∂μ =
        ‖(μ.real (disjointed ball n) : ℂ) * w ^ n‖ := by
      rw [setIntegral_congr_fun (hm n) fun x hx => congrArg norm (kernel_of_mem ν n hx),
        setIntegral_const, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
      rfl
    simp only [hn]
    exact hsum.summable.norm

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
/-- The spherical function `φ` on `SL(2, ℚ_p)`, with the value `‖a‖ ^ (ν + 1)` at the product of
`!![a, b; 0, a⁻¹]` and an integral matrix, is `kernel ν` on the lower unipotent matrices. -/
theorem spherical {ν : ℂ} {φ : Matrix (Fin 2) (Fin 2) ℚ_[p] → ℂ}
    (hφ : ∀ (a b : ℚ_[p]) (k : Matrix (Fin 2) (Fin 2) ℤ_[p]), a ≠ 0 → k.det = 1 →
      φ (!![a, b; 0, a⁻¹] * k.map PadicInt.Coe.ringHom) = (‖a‖ : ℂ) ^ (ν + 1)) (x : ℚ_[p]) :
    φ !![1, 0; x, 1] = kernel ν x := by
  rw [kernel]
  split_ifs with hx
  · obtain ⟨y, rfl⟩ : ∃ y : ℤ_[p], (y : ℚ_[p]) = x := ⟨⟨x, hx⟩, rfl⟩
    have hc : PadicInt.Coe.ringHom y = (y : ℚ_[p]) := rfl
    have h : !![1, 0; (y : ℚ_[p]), 1] = !![1, 0; 0, (1 : ℚ_[p])⁻¹] *
        (!![1, 0; y, 1]).map PadicInt.Coe.ringHom := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc]
    rw [h, hφ _ _ _ one_ne_zero (by simp [Matrix.det_fin_two])]
    simp
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨y, hy⟩ : ∃ y : ℤ_[p], (y : ℚ_[p]) = x⁻¹ := by
      refine ⟨⟨x⁻¹, ?_⟩, rfl⟩
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (not_le.1 hx).le
    have hc : PadicInt.Coe.ringHom y = x⁻¹ := hy
    have h : !![1, 0; x, 1] = !![x⁻¹, 1; 0, x⁻¹⁻¹] *
        (!![0, -1; 1, y]).map PadicInt.Coe.ringHom := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx0, hc]
    rw [h, hφ _ _ _ (inv_ne_zero hx0) (by simp [Matrix.det_fin_two]), norm_inv, Complex.ofReal_inv,
      Complex.inv_cpow, Complex.cpow_neg]
    rw [Complex.arg_ofReal_of_nonneg (norm_nonneg x)]
    exact Real.pi_ne_zero.symm

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
/-- The bottom row of an integral matrix of determinant `1` has an entry of norm `1`. -/
theorem max_norm_bottom_row (k : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hk : k.det = 1) :
    max ‖(k 1 0 : ℚ_[p])‖ ‖(k 1 1 : ℚ_[p])‖ = 1 := by
  refine le_antisymm (max_le (k 1 0).2 (k 1 1).2) (not_lt.1 fun h => ?_)
  rw [max_lt_iff] at h
  have h0 : (k 1 0) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]
    exact h.1
  have h1 : (k 1 1) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]
    exact h.2
  refine (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top ?_
  rw [← hk, Matrix.det_fin_two]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h0)

/-- The spherical function, in terms of the bottom row of a matrix. -/
noncomputable def sphericalFunction (ν : ℂ) (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) : ℂ :=
  ((max ‖g 1 0‖ ‖g 1 1‖ : ℝ) : ℂ) ^ (-(ν + 1))

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
/-- The value of the spherical function at the product of `!![a, b; 0, a⁻¹]` and an integral
matrix. -/
theorem sphericalFunction_mul (ν : ℂ) (a b : ℚ_[p]) (k : Matrix (Fin 2) (Fin 2) ℤ_[p])
    (_ : a ≠ 0) (hk : k.det = 1) :
    sphericalFunction ν (!![a, b; 0, a⁻¹] * k.map PadicInt.Coe.ringHom) = (‖a‖ : ℂ) ^ (ν + 1) := by
  have h (j : Fin 2) : ‖(!![a, b; 0, a⁻¹] * k.map PadicInt.Coe.ringHom) 1 j‖ =
      ‖a‖⁻¹ * ‖(k 1 j : ℚ_[p])‖ := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add,
      norm_mul, norm_inv, Matrix.map_apply]
    rfl
  rw [sphericalFunction, h, h, ← mul_max_of_nonneg _ _ (inv_nonneg.2 (norm_nonneg a)),
    max_norm_bottom_row k hk, mul_one, Complex.ofReal_inv, Complex.inv_cpow, Complex.cpow_neg,
    inv_inv]
  rw [Complex.arg_ofReal_of_nonneg (norm_nonneg a)]
  exact Real.pi_ne_zero.symm

/-- **The unramified intertwining integral**: the integral of the spherical function over the lower
unipotent matrices is the quotient of the Euler factors at `0` and `1`. -/
theorem integral_spherical (h1 : μ (closedBall 0 1) = 1) {ν : ℂ} (hν : 0 < ν.re)
    {φ : Matrix (Fin 2) (Fin 2) ℚ_[p] → ℂ}
    (hφ : ∀ (a b : ℚ_[p]) (k : Matrix (Fin 2) (Fin 2) ℤ_[p]), a ≠ 0 → k.det = 1 →
      φ (!![a, b; 0, a⁻¹] * k.map PadicInt.Coe.ringHom) = (‖a‖ : ℂ) ^ (ν + 1)) :
    ∫ x, φ !![1, 0; x, 1] ∂μ =
      eulerFactor p (fun _ => ν) 0 * (eulerFactor p (fun _ => ν) 1)⁻¹ := by
  simp only [spherical hφ, integral_kernel h1 hν, eulerFactor, zero_add, inv_inv, add_comm 1 ν]
  rw [div_eq_mul_inv, mul_comm]

end ComplementaryLemmas.UnramifiedIntegral
