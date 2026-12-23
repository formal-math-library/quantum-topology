/-
The moments of the integrand and the weight system of `sl_2`.
-/
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.IntegrandEval
import Canon.Lemmas.Jacobi.SO3PolynomialProduct
import Canon.Lemmas.LieSuper.SlTwoEpsilon
import Canon.Lemmas.LieSuper.SlTwoTrace.Gaussian
import Canon.Lemmas.LieSuper.SlTwoTrace.Trace
import Canon.Lemmas.WRT.FormalGaussTransport
import Canon.Lemmas.WRT.GaussianShift.Moments

/-!
# Gaussian moments of traces of spins and Gaussian integrals of diagrams

A series of polynomials whose values at odd dimensions are traces of the weights of a Gaussian
series of open diagrams has for its formal Gaussian moments the weight system of `sl_2` on the
formal Gaussian integral of that series.

Route: the alternating shift turns the traces into orbit averages, the strut exponential leaves
the orbit average as a Gaussian in the radii, and the moments of an orbit average are Wick
pairings.

## Main definitions and results

* `OhtsukiGauss.traceSeries`, `OhtsukiGauss.averageSeries`
* `OhtsukiGauss.coeff_moments_radial`
-/

noncomputable section

open Finset MvPolynomial Jacobi FormalGauss SlTwoTrace
open scoped PowerSeries

namespace OhtsukiGauss

variable {m : ℕ}

/-- The polynomials in the dimensions of the traces of a series of open diagrams. -/
def traceSeries (G : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds m))) :
    PowerSeries (MvPolynomial (Colour m) ℂ) :=
  PowerSeries.mk fun d => C ((-2 : ℂ) ^ d) *
    spinTracePolynomial (so3Polynomial ℂ m (GradedCompletion.component _ d G))

/-- The orbit averages of the polynomials of a series of open diagrams. -/
def averageSeries (G : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds m))) :
    PowerSeries (MvPolynomial (Colour m) ℂ) :=
  PowerSeries.mk fun d => C ((-2 : ℂ) ^ d) *
    orbitAverage (so3Polynomial ℂ m (GradedCompletion.component _ d G))

/-- Orbit averages of powers of a sum of squared lengths. -/
theorem orbitAverage_pow_mul (w : Colour m → ℂ) (i : ℕ)
    (f : MvPolynomial (Colour m × Fin 3) ℂ) :
    orbitAverage ((∑ x, C (w x) * ∑ a, X (x, a) ^ 2) ^ i * f) =
      (∑ x, C (w x * -(1 / 4)) * X x ^ 2) ^ i * orbitAverage f := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_assoc, ih, pow_succ, mul_assoc]
    congr 1
    rw [sum_mul, map_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_assoc, ← smul_eq_C_mul, map_smul, orbitAverage_sum_sq_mul, smul_eq_C_mul, map_mul]
    ring

/-- The polynomial of the quadratic of a diagonal matrix. -/
theorem so3Polynomial_quadratic_diagonal (v : Colour m → ℂ) :
    so3Polynomial ℂ m ((2 : ℂ)⁻¹ • ∑ x, ∑ y, Matrix.diagonal v x y • colouredStrut ℂ x y) =
      ∑ x, C ((2 : ℂ)⁻¹ * v x) * ∑ a, X (x, a) ^ 2 := by
  simp only [map_smul, map_sum, so3Polynomial_colouredStrut, smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single x (fun y _ hy => by simp [Matrix.diagonal_apply_ne' _ hy]) (by simp),
    Matrix.diagonal_apply_eq]
  simp only [smul_eq_C_mul, mul_sum, sq, map_mul, mul_assoc]

theorem so3Polynomial_pow (z : TangleSpace ℂ (colourKinds m)) (i : ℕ) :
    so3Polynomial ℂ m (z ^ i) = so3Polynomial ℂ m z ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, so3Polynomial_one]
  | succ i ih => rw [pow_succ, pow_succ, so3Polynomial_mul, ih]

/-- **The strut exponential leaves the orbit average as a Gaussian in the radii.** -/
theorem expQuadratic_mul_averageSeries (g : Colour m → ℂ)
    (G : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds m))) :
    expQuadratic (fun x => -2 / g x) * averageSeries G =
      averageSeries (gaussianPerturbation (Matrix.diagonal g) G) := by
  ext1 d
  have hneg : (-Matrix.diagonal g : Matrix (Colour m) (Colour m) ℂ) =
      Matrix.diagonal fun x => -g x := Matrix.diagonal_neg g
  rw [PowerSeries.coeff_mul, averageSeries, averageSeries, PowerSeries.coeff_mk,
    gaussianPerturbation, GradedCompletion.component_mul, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun ij hij => ?_
  rw [PowerSeries.coeff_mk, quadraticExp, GradedCompletion.component_exp_ofHomogeneous_one,
    so3Polynomial_mul, map_smul, so3Polynomial_pow, hneg, so3Polynomial_quadratic_diagonal,
    smul_mul_assoc, map_smul, orbitAverage_pow_mul, expQuadratic, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  rw [← hij, pow_add, map_mul, smul_eq_C_mul, IsScalarTower.algebraMap_apply ℚ ℂ
    (MvPolynomial (Colour m) ℂ), MvPolynomial.algebraMap_eq]
  have hsum : (∑ x, C (1 / (2 * (-2 / g x))) * X x ^ 2 : MvPolynomial (Colour m) ℂ) ^ ij.1 =
      C ((-2 : ℂ) ^ ij.1) * (∑ x, C ((2 : ℂ)⁻¹ * -g x * -(1 / 4)) * X x ^ 2) ^ ij.1 := by
    rw [map_pow, ← mul_pow, mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, ← map_mul]
    congr 2
    rcases eq_or_ne (g x) 0 with h | h
    · simp [h]
    · field_simp
      ring
  rw [hsum, one_div]
  ring_nf

/-- A combination of diagrams of degree `d` without strut components has a polynomial of degree
at most `3 d / 2`. -/
theorem degree_le_of_coeff_so3Polynomial {d : ℕ} {z : TangleSpace ℂ (colourKinds m)}
    (hz : z ∈ strutFreePart ℂ m) (hd : z ∈ TangleSpace.degreePart ℂ (colourKinds m) d)
    {e : Colour m × Fin 3 →₀ ℕ} (he : (so3Polynomial ℂ m z).coeff e ≠ 0) :
    2 * e.degree ≤ 3 * d := by
  classical
  rw [← TangleSpace.degreeComponent_of_mem ℂ (colourKinds m) hd] at he
  clear hd
  by_contra hlt
  refine he ?_
  clear he
  induction hz using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    rw [TangleSpace.degreeComponent_of]
    split_ifs with h
    swap
    · simp
    have hhom : (so3Polynomial ℂ m (TangleSpace.of ℂ (colourKinds m) D)).IsHomogeneous
        (Fintype.card D.L) := by
      rw [so3Polynomial_of]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun c _ => ?_
      refine (MvPolynomial.homogeneousSubmodule _ _ _).smul_mem _ ?_
      simpa using MvPolynomial.IsHomogeneous.prod univ (fun l => MvPolynomial.X (D.site l, c l))
        (fun _ => 1) fun l _ => MvPolynomial.isHomogeneous_X ℂ _
    by_contra hne
    have hL : e.degree = Fintype.card D.L := by
      have := hhom hne
      simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using this
    have h3 : Fintype.card D.L ≤ 3 * Fintype.card D.V := by
      choose q hq using hD
      have hinj : Function.Injective q := fun a b hab => by
        have := hq a
        rw [hab, ← hq b] at this
        exact Sum.inr_injective (D.graph.pair.injective this)
      have := Fintype.card_le_of_injective q hinj
      simpa [Fintype.card_prod, mul_comm] using this
    obtain ⟨r, hr⟩ : 2 ∣ Fintype.card D.V + Fintype.card D.L := by
      have h2 : D.graph.pair ^ 2 = 1 := Equiv.ext fun x => by
        rw [pow_two, Equiv.Perm.mul_apply, D.graph.pair_pair, Equiv.Perm.one_apply]
      have hs : D.graph.pair.support = univ :=
        eq_univ_iff_forall.mpr fun x => Equiv.Perm.mem_support.mpr (D.graph.pair_ne x)
      have h := Equiv.Perm.two_dvd_card_support h2
      rw [hs, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
      obtain ⟨r, hr⟩ := h
      exact ⟨r - Fintype.card D.V, by omega⟩
    rw [TangleDiagram.degree] at h
    omega

/-- The orbit average keeps the degree. -/
theorem exists_of_coeff_orbitAverage_ne_zero {f : MvPolynomial (Colour m × Fin 3) ℂ}
    {e : Colour m →₀ ℕ} (he : (orbitAverage f).coeff e ≠ 0) :
    ∃ e', f.coeff e' ≠ 0 ∧ e'.degree = e.degree := by
  rw [f.as_sum, map_sum, MvPolynomial.coeff_sum] at he
  obtain ⟨e', he', hne⟩ := exists_ne_zero_of_sum_ne_zero he
  rw [orbitAverage_monomial, MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with h
  · refine ⟨e', mem_support_iff.1 he', ?_⟩
    rw [← h, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_prod_type]
    rfl
  · exact absurd rfl hne

/-- The orbit average commutes with taking a homogeneous part. -/
theorem coeff_orbitAverage_homogeneousComponent (f : MvPolynomial (Colour m × Fin 3) ℂ) (k : ℕ)
    (e : Colour m →₀ ℕ) :
    (orbitAverage (homogeneousComponent k f)).coeff e =
      if e.degree = k then (orbitAverage f).coeff e else 0 := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial u r =>
    have hu : (radialExponent u).degree = u.degree := by
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_prod_type]
      rfl
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial (σ := Colour m × Fin 3) r rfl),
      orbitAverage_monomial, MvPolynomial.coeff_monomial]
    by_cases h : radialExponent u = e
    · subst h
      rw [hu]
      by_cases hk : k = u.degree
      · rw [if_pos hk, if_pos hk.symm, orbitAverage_monomial, MvPolynomial.coeff_monomial]
      · rw [if_neg hk, if_neg (Ne.symm hk), map_zero, MvPolynomial.coeff_zero]
    · rw [if_neg h]
      by_cases hk : k = u.degree
      · simp [hk, orbitAverage_monomial, h]
      · simp [hk]

variable (g : Colour m → ℂ) {G : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds m))}

/-- **The moments of the orbit averages of the perturbation of a Gaussian series are the weight
system of `sl_2` on its Gaussian integral.** -/
theorem coeff_moments_radial (hg : ∀ x, g x ≠ 0) (hG : IsGaussian (Matrix.diagonal g) G) :
    IsSummable (PowerSeries.X ^ m * (PowerSeries.C (∏ x, X x ^ 2) *
        averageSeries (gaussianPerturbation (Matrix.diagonal g) G))) ∧
      moments (fun x => -2 / g x) (PowerSeries.X ^ m * (PowerSeries.C (∏ x, X x ^ 2) *
          averageSeries (gaussianPerturbation (Matrix.diagonal g) G))) =
        PowerSeries.C (∏ x, -2 / g x) *
          slWeightSeries ℂ 2 (gaussianIntegral (Matrix.diagonal g) G) := by
  classical
  set P := gaussianPerturbation (Matrix.diagonal g) G with hP
  set f : ℕ → MvPolynomial (Colour m × Fin 3) ℂ := fun d =>
    so3Polynomial ℂ m (GradedCompletion.component _ d P) with hf
  set two : Colour m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 2 with htwo
  set S := PowerSeries.X ^ m * (PowerSeries.C (∏ x, X x ^ 2) * averageSeries P) with hS
  have hdeg : two.degree = 2 * m := by simp [htwo, Finsupp.degree_eq_sum, mul_comm]
  have hmon : (∏ x, X x ^ 2 : MvPolynomial (Colour m) ℂ) = monomial two 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    simp [htwo]
  have hcoef : ∀ D e, (PowerSeries.coeff D S).coeff e = if m ≤ D ∧ two ≤ e then
      (-2 : ℂ) ^ (D - m) * (orbitAverage (f (D - m))).coeff (e - two) else 0 := fun D e => by
    rw [hS, PowerSeries.coeff_X_pow_mul']
    by_cases hD : m ≤ D
    · rw [if_pos hD, PowerSeries.coeff_C_mul, hmon, averageSeries, PowerSeries.coeff_mk,
        coeff_monomial_mul', one_mul, MvPolynomial.coeff_C_mul]
      simp [hD, hf]
    · simp [hD]
  have hbound : ∀ d e, (orbitAverage (f d)).coeff e ≠ 0 → 2 * e.degree ≤ 3 * d := fun d e he => by
    obtain ⟨e', he', hd⟩ := exists_of_coeff_orbitAverage_ne_zero he
    exact hd ▸ degree_le_of_coeff_so3Polynomial (hG.2 d) (GradedCompletion.component_mem _ _) he'
  have hsupp : ∀ D e, (PowerSeries.coeff D S).coeff e ≠ 0 → m ≤ D ∧ two ≤ e ∧
      (orbitAverage (f (D - m))).coeff (e - two) ≠ 0 ∧ e.degree = (e - two).degree + 2 * m :=
    fun D e he => by
    rw [hcoef] at he
    split_ifs at he with h
    · refine ⟨h.1, h.2, right_ne_zero_of_mul he, ?_⟩
      conv_lhs => rw [← tsub_add_cancel_of_le h.2]
      rw [map_add, hdeg]
    · exact absurd rfl he
  have hle : ∀ N e, (PowerSeries.coeff (N + e.degree / 2) S).coeff e ≠ 0 →
      (e - two).degree ≤ 6 * N ∧ e.degree ≤ 6 * N + 2 * m := fun N e he => by
    obtain ⟨h1, -, h3, h4⟩ := hsupp _ e he
    have := hbound _ _ h3
    omega
  have hsum : IsSummable S := ⟨fun D e he => by
    obtain ⟨h1, -, h3, h4⟩ := hsupp _ e he
    have := hbound _ _ h3
    omega, fun N => ⟨6 * N + 2 * m, fun e he => (hle N e he).2⟩⟩
  refine ⟨hsum, ?_⟩
  ext N
  rw [coeff_moments_eq (D := 6 * N + 2 * m) fun e he => (hle N e he).2, PowerSeries.coeff_C_mul,
    coeff_slWeightSeries_two_gaussianIntegral _ _ hG, mul_sum, mul_sum]
  calc _ = ∑ e ∈ exponents (Colour m) (6 * N), pairing (fun x => -2 / g x) (e + two) *
        ((-2 : ℂ) ^ (N + e.degree / 2) * (orbitAverage (f (N + e.degree / 2))).coeff e) := by
        rw [← sum_filter_of_ne (p := fun e => two ≤ e) fun e _ hne =>
          (hsupp _ e (right_ne_zero_of_mul hne)).2.1]
        refine (sum_nbij (fun e => e + two) (fun e he => ?_)
          (fun a _ b _ h => add_right_cancel h) (fun e he => ?_) fun e _ => ?_).symm
        · have := mem_exponents.1 he
          simp only [mem_filter, mem_exponents, map_add, hdeg]
          exact ⟨by omega, le_add_self⟩
        · simp only [coe_filter, Set.mem_ofPred_eq, mem_exponents] at he
          have h2 : (e - two) + two = e := tsub_add_cancel_of_le he.2
          refine ⟨e - two, ?_, h2⟩
          have := congrArg Finsupp.degree h2
          simp only [map_add, hdeg] at this
          simp only [mem_coe, mem_exponents]
          omega
        · rw [hcoef, map_add, hdeg, show N + (e.degree + 2 * m) / 2 = N + e.degree / 2 + m by omega,
            if_pos ⟨le_add_self, le_add_self⟩, Nat.add_sub_cancel, add_tsub_cancel_right]
    _ = ∑ e ∈ exponents (Colour m) (6 * N), ∑ d ∈ Icc N (4 * N),
          if e.degree = 2 * (d - N) then pairing (fun x => -2 / g x) (e + two) *
            ((-2 : ℂ) ^ d * (orbitAverage (f d)).coeff e) else 0 := by
        refine sum_congr rfl fun e _ => ?_
        by_cases hev : Even e.degree
        · obtain ⟨j, hj⟩ := hev
          rw [sum_eq_single (N + e.degree / 2)]
          · rw [if_pos (by omega)]
          · intro d hd hne
            rw [mem_Icc] at hd
            exact if_neg (by omega)
          · intro hd
            rw [mem_Icc] at hd
            rw [if_pos (by omega)]
            by_contra hne
            have := hbound _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
            omega
        · have h0 : pairing (fun x => -2 / g x) (e + two) = 0 := by
            obtain ⟨i, hi⟩ : ∃ i, ¬Even ((e + two) i) := by
              by_contra! hall
              exact hev (by
                rw [Finsupp.degree_eq_sum]
                refine even_sum _ fun i _ => ?_
                have := hall i
                simpa [htwo, Nat.even_add, even_two] using this)
            exact prod_eq_zero (mem_univ i) (if_neg hi)
          simp [h0]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun d hd => ?_
        rw [mem_Icc] at hd
        rw [show 2 * d - 2 * N = 2 * (d - N) by omega]
        set q := homogeneousComponent (2 * (d - N)) (f d) with hq
        have h := sum_pairing_mul_coeff_orbitAverage g hg (j := d - N)
          (homogeneousComponent_isHomogeneous (2 * (d - N)) (f d))
        rw [← hq] at h
        have hsub : (orbitAverage q).support ⊆ exponents (Colour m) (6 * N) := fun e he => by
          rw [mem_support_iff, hq, coeff_orbitAverage_homogeneousComponent] at he
          rw [mem_exponents]
          split_ifs at he with hk
          · omega
          · exact absurd rfl he
        rw [sum_subset hsub fun e _ he => by
          rw [notMem_support_iff.1 he, mul_zero]] at h
        have hpow : (-2 : ℂ) ^ d * (-1 / 2) ^ (d - N) = (-2) ^ N * 1 := by
          rw [← Nat.add_sub_of_le hd.1, pow_add, Nat.add_sub_cancel_left, mul_assoc, ← mul_pow,
            show (-2 : ℂ) * (-1 / 2) = 1 by norm_num, one_pow]
        calc _ = (-2 : ℂ) ^ d * ∑ e ∈ exponents (Colour m) (6 * N),
              pairing (fun x => -2 / g x) (e + two) * (orbitAverage q).coeff e := by
              rw [mul_sum]
              refine sum_congr rfl fun e _ => ?_
              rw [hq, coeff_orbitAverage_homogeneousComponent]
              split_ifs <;> ring
          _ = _ := by
              rw [htwo, h, mul_assoc ((-1 / 2 : ℂ) ^ _), ← mul_assoc, hpow]
              ring

end OhtsukiGauss

end
