import Canon.Lemmas.ComplementaryLemmas.TwoMatrix.Exponential
import Canon.Lemmas.ComplementaryLemmas.TwoMatrix.WickMoment
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The formal integral as one Gaussian functional

All matrix entries are multiplied by a variable `s` with `s² = T`. Then the density of the formal
two-matrix model is one power series in `s` with polynomial coefficients, and the coefficient of
`T^k` of a formal integral is the Gaussian functional of the coefficient of `s^(2k)`.
-/

open MvPolynomial Finset

noncomputable section

namespace ComplementaryLemmas.TwoMatrix

open RandomMatrix ComplementaryLemmas.Gaussian

section general

variable {σ : Type*}

/-- Power series in `s` with polynomial coefficients, up to degree `D`. -/
def JetRing (σ : Type*) (D : ℕ) : Type _ :=
  PowerSeries (MvPolynomial σ ℂ) ⧸
    Ideal.span {(PowerSeries.X : PowerSeries (MvPolynomial σ ℂ)) ^ (D + 1)}

instance (D : ℕ) : CommRing (JetRing σ D) :=
  inferInstanceAs (CommRing (PowerSeries (MvPolynomial σ ℂ) ⧸ Ideal.span {_}))

instance (D : ℕ) : Algebra ℂ (JetRing σ D) :=
  inferInstanceAs (Algebra ℂ (PowerSeries (MvPolynomial σ ℂ) ⧸ Ideal.span {_}))

/-- A power series up to degree `D`. -/
def jet (D : ℕ) : PowerSeries (MvPolynomial σ ℂ) →ₐ[ℂ] JetRing σ D :=
  Ideal.Quotient.mkₐ ℂ _

/-- Two power series have the same image if their coefficients up to degree `D` agree. -/
theorem jet_eq_iff {D : ℕ} {f g : PowerSeries (MvPolynomial σ ℂ)} :
    jet D f = jet D g ↔ ∀ d ≤ D, PowerSeries.coeff d f = PowerSeries.coeff d g := by
  refine Ideal.Quotient.eq.trans ?_
  rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero, Nat.lt_succ_iff]

/-- Every variable is multiplied by `s`. -/
def scale : MvPolynomial σ ℂ →ₐ[ℂ] PowerSeries (MvPolynomial σ ℂ) :=
  aeval fun v => PowerSeries.X * PowerSeries.C (X v)

/-- The coefficients of a scaled polynomial are its homogeneous parts. -/
theorem coeff_scale (p : MvPolynomial σ ℂ) (d : ℕ) :
    PowerSeries.coeff d (scale p) = homogeneousComponent d p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial u a =>
    have h : scale (monomial u a) = PowerSeries.X ^ u.degree * PowerSeries.C (monomial u a) := by
      rw [scale, aeval_monomial, monomial_eq, map_mul, Finsupp.prod, Finsupp.prod, map_prod]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_pow]
      rw [mul_left_comm, PowerSeries.algebraMap_apply]
      rfl
    rw [h, mul_comm, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_C,
      homogeneousComponent_of_mem (isHomogeneous_monomial a rfl)]
    split_ifs with h1 h2 h3 <;> first | rfl | omega

end general

section model

variable (m : TwoMatrixModel)

/-- The propagator is symmetric. -/
theorem propagator_comm (u v : m.Var) : m.propagator u v = m.propagator v u := by
  obtain ⟨i, s, a, b⟩ := u
  obtain ⟨j, t, c, d⟩ := v
  simp only [TwoMatrixModel.propagator]
  by_cases h : i = j
  · subst h
    congr 1
    · exact propext ⟨fun h => ⟨rfl, h.2.2.symm, h.2.1.symm⟩, fun h => ⟨rfl, h.2.2.symm, h.2.1.symm⟩⟩
    · by_cases hs : s = t
      · rw [hs]
      · rw [if_neg hs, if_neg (Ne.symm hs)]
  · rw [if_neg fun h1 => h h1.1, if_neg fun h1 => h h1.1.symm]

/-- The exponent of the density: `-n` times the terms of order three and more of the potentials,
divided by `s²`. -/
def actionSeries : PowerSeries (MvPolynomial m.Var ℂ) :=
  PowerSeries.mk fun d => -(m.size : ℂ) • ∑ i,
    ((m.deltaVCoeff false i (d + 2) • (m.entryMatrix false i ^ (d + 2)).trace) +
      m.deltaVCoeff true i (d + 2) • (m.entryMatrix true i ^ (d + 2)).trace)

/-- The exponent has no constant term. -/
theorem constantCoeff_actionSeries : PowerSeries.constantCoeff (actionSeries m) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, actionSeries, PowerSeries.coeff_mk]
  simp [TwoMatrixModel.deltaVCoeff]

/-- The density. -/
def density : PowerSeries (MvPolynomial m.Var ℂ) :=
  scale m.vandermonde * expSeries (actionSeries m)

/-- The coefficient of `s^N` of the Gaussian functional of the density times a series. -/
def average (N : ℕ) : PowerSeries (MvPolynomial m.Var ℂ) →ₗ[ℂ] ℂ :=
  moment (propagator_comm m) ∘ₗ
    (PowerSeries.coeff (R := MvPolynomial m.Var ℂ) N).restrictScalars ℂ ∘ₗ
      LinearMap.mulLeft ℂ (density m)

/-- The values of this functional. -/
theorem average_apply (N : ℕ) (f : PowerSeries (MvPolynomial m.Var ℂ)) :
    average m N f = moment (propagator_comm m) (PowerSeries.coeff N (density m * f)) := rfl

/-- The functional depends only on the coefficients up to degree `N`. -/
theorem average_congr {N : ℕ} {f g : PowerSeries (MvPolynomial m.Var ℂ)} (h : jet N f = jet N g) :
    average m N f = average m N g := by
  have h1 : jet N (density m * f) = jet N (density m * g) := by rw [map_mul, map_mul, h]
  rw [average_apply, average_apply, jet_eq_iff.1 h1 N le_rfl]

/-- The entries of the powers of the matrix of variables are homogeneous. -/
theorem isHomogeneous_entryMatrix_pow (s : Bool) (i : Fin m.d) (k : ℕ) (a b : Fin (m.filling i)) :
    ((m.entryMatrix s i ^ k) a b).IsHomogeneous k := by
  induction k generalizing b with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact IsHomogeneous.sum _ _ _ fun c _ => (ih c).mul (isHomogeneous_X _ _)

/-- The homogeneous parts of the trace of a truncated series. -/
theorem homogeneousComponent_trace_matPowerSum (s : Bool) (i : Fin m.d) (w : ℕ → ℂ) {d K : ℕ}
    (h : d ≤ K) : homogeneousComponent d (matPowerSum w K (m.entryMatrix s i)).trace =
      w d • (m.entryMatrix s i ^ d).trace := by
  have h1 (k : ℕ) : homogeneousComponent d (w k • (m.entryMatrix s i ^ k).trace) =
      if d = k then w k • (m.entryMatrix s i ^ k).trace else 0 := by
    refine homogeneousComponent_of_mem (Submodule.smul_mem _ _ ?_)
    exact IsHomogeneous.sum _ _ _ fun a _ => isHomogeneous_entryMatrix_pow m s i k a a
  rw [matPowerSum, Matrix.trace_sum, map_sum]
  simp only [Matrix.trace_smul, h1]
  rw [Finset.sum_ite_eq, if_pos (by simpa [Nat.lt_succ_iff] using h)]

/-- The terms of order three and more of the potentials, with all entries scaled. -/
theorem jet_deltaV (D : ℕ) : jet D (scale (-(m.size : ℂ) • m.deltaV D)) =
    jet D (PowerSeries.X ^ 2 * actionSeries m) := by
  refine jet_eq_iff.2 fun d hd => ?_
  rw [coeff_scale, map_smul, TwoMatrixModel.deltaV, map_sum]
  simp only [map_add, homogeneousComponent_trace_matPowerSum m _ _ _ hd]
  rw [mul_comm, PowerSeries.coeff_mul_X_pow']
  split_ifs with h
  · rw [actionSeries, PowerSeries.coeff_mk, Nat.sub_add_cancel h]
  · simp [TwoMatrixModel.deltaVCoeff, show ¬ 3 ≤ d by omega]

/-- An observable given by its truncations is coherent if the truncation at `K` has the right terms
of degree up to `K`. -/
def IsCoherent (obs : ℕ → MvPolynomial m.Var ℂ) : Prop :=
  ∀ ⦃d K⦄, d ≤ K → homogeneousComponent d (obs K) = homogeneousComponent d (obs d)

variable {m}

/-- The truncations of a coherent observable agree in low degree. -/
theorem IsCoherent.jet_eq {obs : ℕ → MvPolynomial m.Var ℂ} (h : IsCoherent m obs) {D K L : ℕ}
    (hK : D ≤ K) (hL : D ≤ L) : jet D (scale (obs K)) = jet D (scale (obs L)) :=
  jet_eq_iff.2 fun d hd => by
    rw [coeff_scale, coeff_scale, h (hd.trans hK), h (hd.trans hL)]

/-- One coefficient of the formal integral. -/
theorem integralCoeff_eq {obs : ℕ → MvPolynomial m.Var ℂ} (h : IsCoherent m obs) {k l K : ℕ}
    (hK : 2 * k ≤ K) : m.integralCoeff obs k l = (l.factorial : ℂ)⁻¹ *
      moment (propagator_comm m) (PowerSeries.coeff (2 * k)
        (actionSeries m ^ l * (scale m.vandermonde * scale (obs K)))) := by
  have h1 : jet (2 * (k + l)) (scale (m.vandermonde * (-(m.size : ℂ) • m.deltaV (2 * (k + l))) ^ l *
        obs (2 * (k + l)))) = jet (2 * (k + l)) (PowerSeries.X ^ (2 * l) * (actionSeries m ^ l *
          (scale m.vandermonde * scale (obs (2 * (k + l)))))) := by
    rw [map_mul scale, map_mul scale, map_pow, map_mul, map_mul, map_pow, jet_deltaV,
      ← map_pow, ← map_mul, ← map_mul, mul_pow, ← pow_mul]
    congr 1
    ring
  have h2 := jet_eq_iff.1 h1 _ le_rfl
  rw [coeff_scale, PowerSeries.coeff_X_pow_mul', if_pos (by omega),
    show 2 * (k + l) - 2 * l = 2 * k by omega] at h2
  have h3 : jet (2 * k) (actionSeries m ^ l * (scale m.vandermonde * scale (obs (2 * (k + l))))) =
      jet (2 * k) (actionSeries m ^ l * (scale m.vandermonde * scale (obs K))) := by
    simp only [map_mul, h.jet_eq (show 2 * k ≤ 2 * (k + l) by omega) hK]
  rw [← jet_eq_iff.1 h3 _ le_rfl, ← h2, TwoMatrixModel.integralCoeff,
    wickMoment_eq_moment (propagator_comm m), smul_pow, mul_smul_comm, smul_mul_assoc, map_smul,
    map_smul, smul_eq_mul]
  ring

/-- **The formal integral as one Gaussian functional.** -/
theorem coeff_formalIntegral {obs : ℕ → MvPolynomial m.Var ℂ} (h : IsCoherent m obs) {k K : ℕ}
    (hK : 2 * k ≤ K) :
    PowerSeries.coeff k (m.formalIntegral obs) = average m (2 * k) (scale (obs K)) := by
  rw [average_apply, density, mul_comm (scale _), mul_assoc,
    coeff_expSeries_mul (constantCoeff_actionSeries m), map_sum, TwoMatrixModel.formalIntegral,
    PowerSeries.coeff_mk]
  exact Finset.sum_congr rfl fun l _ => by rw [integralCoeff_eq h hK, map_smul, smul_eq_mul]

end model

end ComplementaryLemmas.TwoMatrix
