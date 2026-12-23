import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# From the powers of a matrix to its inverse

A homogeneous polynomial in the entries of a symmetric matrix is evaluated at the series
`M = ∑ εⁱ Lⁱ`. A vanishing sum of such values, weighted by the powers of `ε` that match the
degrees, vanishes also at `-L⁻¹`, as `M = (1 - ε L)⁻¹` is rational in `ε`.

## Main definitions and results

* `pairEntry A`: a symmetric matrix as a function of unordered pairs.
* `powerMatrix L`: the series `∑ εⁱ Lⁱ`.
* `sum_eval_neg_inv_eq_zero`: the continuation to `ε = ∞`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Matrix

variable {S : Type}

/-- The entry of a matrix at a pair of indices, meant for symmetric matrices. -/
def pairEntry {R : Type*} (A : Matrix S S R) (z : Sym2 S) : R :=
  A z.out.1 z.out.2

/-- For a symmetric matrix it is the entry at the two indices. -/
theorem pairEntry_mk {R : Type*} {A : Matrix S S R} (hA : A.IsSymm) (a b : S) :
    pairEntry A s(a, b) = A a b := by
  have h : s((s(a, b) : Sym2 S).out.1, (s(a, b) : Sym2 S).out.2) = s(a, b) := Quot.out_eq _
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [pairEntry, h1, h2]
  · rw [pairEntry, h1, h2, hA.apply]

/-- A homogeneous polynomial at a multiple of a point. -/
theorem aeval_mul_of_isHomogeneous {σ R : Type*} [CommRing R] [Algebra ℚ R]
    {Q : MvPolynomial σ ℚ} {d : ℕ} (hQ : Q.IsHomogeneous d) (c : R) (u : σ → R) :
    MvPolynomial.aeval (fun i => c * u i) Q = c ^ d * MvPolynomial.aeval u Q := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, hQ.degree_eq_sum_deg_support hm]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

variable [Fintype S] [DecidableEq S]

/-- The series `∑ εⁱ Lⁱ` of the powers of a matrix. -/
def powerMatrix (L : Matrix S S ℚ) : Matrix S S (PowerSeries ℚ) :=
  Matrix.of fun a b => PowerSeries.mk fun i => (L ^ i) a b

/-- It inverts `1 - ε L`. -/
theorem one_sub_smul_mul_powerMatrix (L : Matrix S S ℚ) :
    ((1 : Matrix S S (PowerSeries ℚ)) - (PowerSeries.X : PowerSeries ℚ) • L.map PowerSeries.C) *
      powerMatrix L = 1 := by
  ext a b n
  rw [sub_mul, Matrix.one_mul, Matrix.sub_apply, smul_mul_assoc, Matrix.smul_apply, map_sub,
    smul_eq_mul]
  rcases n with _ | n
  · rcases eq_or_ne a b with rfl | h <;> simp [powerMatrix, *]
  · rw [PowerSeries.coeff_succ_X_mul, Matrix.mul_apply, map_sum]
    simp only [powerMatrix, Matrix.of_apply, Matrix.map_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_C_mul]
    rw [← Matrix.mul_apply, ← pow_succ', sub_self]
    rcases eq_or_ne a b with rfl | h <;> simp [*]

variable {n N : ℕ} {Q : ℕ → MvPolynomial (Sym2 S) ℚ}

/-- The weighted sum of values, cleared of the powers of the determinant. -/
def clearedSum {R : Type*} [CommRing R] [Algebra ℚ R] (n N : ℕ)
    (Q : ℕ → MvPolynomial (Sym2 S) ℚ) (A : Matrix S S R) (e : R) : R :=
  ∑ j ∈ Finset.range N,
    e ^ j * A.det ^ (N - (j - n)) * MvPolynomial.aeval (pairEntry A.adjugate) (Q j)

/-- It commutes with maps of algebras. -/
theorem map_clearedSum {R R' : Type*} [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R']
    (φ : R →ₐ[ℚ] R') (A : Matrix S S R) (e : R) :
    φ (clearedSum n N Q A e) = clearedSum n N Q (φ.mapMatrix A) (φ e) := by
  rw [clearedSum, clearedSum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, AlgHom.map_det, MvPolynomial.comp_aeval_apply,
    ← AlgHom.map_adjugate]
  rfl

/-- With an inverse of the matrix it is a power of the determinant times the sum of values at
the inverse. -/
theorem clearedSum_of_mul_eq_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (hQ : ∀ j, (Q j).IsHomogeneous (j - n)) {A B : Matrix S S R} (h : A * B = 1) (e : R) :
    clearedSum n N Q A e =
      A.det ^ N * ∑ j ∈ Finset.range N, e ^ j * MvPolynomial.aeval (pairEntry B) (Q j) := by
  have hadj : A.adjugate = A.det • B := by
    rw [← Matrix.mul_one A.adjugate, ← h, ← Matrix.mul_assoc, Matrix.adjugate_mul,
      Matrix.smul_mul, Matrix.one_mul]
  rw [clearedSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hadj, show pairEntry (A.det • B) = fun z => A.det * pairEntry B z from
      funext fun z => rfl, aeval_mul_of_isHomogeneous (hQ j),
    show A.det ^ N = A.det ^ (N - (j - n)) * A.det ^ (j - n) by
      rw [← pow_add, Nat.sub_add_cancel]
      have := Finset.mem_range.mp hj
      omega]
  ring

/-- **Continuation to `-L⁻¹`.** If the values at `∑ εⁱ Lⁱ` of polynomials `Q j`, homogeneous of
degree `j - n` and zero for `j < n`, sum to zero with the weights `εʲ`, then their values at
`-L⁻¹` sum to zero. -/
theorem sum_eval_neg_inv_eq_zero {L : Matrix S S ℚ} (hdet : L.det ≠ 0)
    (hQ : ∀ j, (Q j).IsHomogeneous (j - n)) (hQ' : ∀ j, j < n → Q j = 0)
    (h : ∑ j ∈ Finset.range N,
      PowerSeries.X ^ j * MvPolynomial.aeval (pairEntry (powerMatrix L)) (Q j) = 0) :
    ∑ j ∈ Finset.range N, MvPolynomial.eval (pairEntry (-L⁻¹)) (Q j) = 0 := by
  -- the cleared sum is a polynomial in `ε`, and it vanishes
  set AT : Matrix S S (Polynomial ℚ) :=
    1 - (Polynomial.X : Polynomial ℚ) • L.map Polynomial.C with hAT
  have hT : clearedSum n N Q AT Polynomial.X = 0 := by
    refine Polynomial.coe_eq_zero_iff.mp ?_
    have hcoe : ∀ p : Polynomial ℚ,
        (p : PowerSeries ℚ) = Polynomial.coeToPowerSeries.algHom (A := ℚ) p := fun p => by
      rw [Polynomial.coeToPowerSeries.algHom_apply]
      simp
    have hmap : (Polynomial.coeToPowerSeries.algHom (A := ℚ)).mapMatrix AT =
        1 - (PowerSeries.X : PowerSeries ℚ) • L.map PowerSeries.C := by
      ext a b : 1
      rw [AlgHom.mapMatrix_apply, Matrix.map_apply, ← hcoe, hAT]
      rcases eq_or_ne a b with rfl | hab
      · simp [mul_comm PowerSeries.X]
      · simp [mul_comm PowerSeries.X, hab]
    rw [hcoe, map_clearedSum, ← hcoe, Polynomial.coe_X, hmap,
      clearedSum_of_mul_eq_one hQ (one_sub_smul_mul_powerMatrix L), h, mul_zero]
  -- its values are those at the inverse of `1 - t L`
  have hline : ∀ (t : ℚ) (B : Matrix S S ℚ), (1 - t • L) * B = 1 →
      ∑ j ∈ Finset.range N, t ^ j * MvPolynomial.eval (pairEntry B) (Q j) = 0 := by
    intro t B hB
    have h1 := congrArg (Polynomial.aeval t) hT
    have hmap : (Polynomial.aeval t).mapMatrix AT = 1 - t • L := by
      ext a b
      rcases eq_or_ne a b with rfl | hab
      · simp [hAT]; ring
      · simp [hAT, hab]; ring
    rw [map_zero, map_clearedSum, hmap, Polynomial.aeval_X,
      clearedSum_of_mul_eq_one hQ hB] at h1
    refine (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ fun h0 => ?_)
    have := congrArg Matrix.det hB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  -- the same sum in the reciprocal parameter is a polynomial that vanishes away from zero
  have hmapR : ∀ s : ℚ, (Polynomial.aeval s).mapMatrix (charmatrix L) = s • 1 - L := fun s => by
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · simp [charmatrix_apply_eq]
    · simp [hab]
  have hR : clearedSum n N Q (charmatrix L) 1 * Polynomial.X * (charmatrix L).det = 0 := by
    refine Polynomial.funext fun s => ?_
    rw [Polynomial.eval_zero, ← Polynomial.coe_aeval_eq_eval, map_mul, map_mul, Polynomial.aeval_X,
      map_clearedSum, AlgHom.map_det, map_one, hmapR]
    by_cases hs : s = 0
    · rw [hs, mul_zero, zero_mul]
    by_cases hd : (s • (1 : Matrix S S ℚ) - L).det = 0
    · rw [hd, mul_zero]
    set B := (s • (1 : Matrix S S ℚ) - L)⁻¹ with hBdef
    have hB : (s • (1 : Matrix S S ℚ) - L) * B = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)
    have hB' : (1 - s⁻¹ • L) * (s • B) = 1 := by
      rw [Matrix.mul_smul, ← Matrix.smul_mul, smul_sub, smul_smul, mul_inv_cancel₀ hs, one_smul]
      exact hB
    have h2 := hline s⁻¹ (s • B) hB'
    have h3 : ∀ j ∈ Finset.range N,
        s⁻¹ ^ j * MvPolynomial.eval (pairEntry (s • B)) (Q j) =
          s⁻¹ ^ n * MvPolynomial.eval (pairEntry B) (Q j) := fun j _ => by
      rcases lt_or_ge j n with hj | hj
      · simp [hQ' j hj]
      rw [show pairEntry (s • B) = fun z => s * pairEntry B z from funext fun z => rfl]
      have h4 := aeval_mul_of_isHomogeneous (hQ j) s (pairEntry B)
      rw [MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_eq_eval] at h4
      have hsj : s⁻¹ ^ j * s ^ (j - n) = s⁻¹ ^ n := by
        conv_lhs => rw [← Nat.sub_add_cancel hj, Nat.add_sub_cancel, add_comm, pow_add, mul_assoc,
          ← mul_pow, inv_mul_cancel₀ hs, one_pow, mul_one]
      rw [h4, ← mul_assoc, hsj]
    rw [Finset.sum_congr rfl h3, ← Finset.mul_sum] at h2
    rw [clearedSum_of_mul_eq_one hQ hB]
    simp only [one_pow, one_mul, MvPolynomial.aeval_eq_eval]
    rw [(mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (inv_ne_zero hs)), mul_zero, zero_mul,
      zero_mul]
  -- so it vanishes at zero
  have hR0 : clearedSum n N Q (charmatrix L) 1 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hR).resolve_right
      (Matrix.charpoly_monic L).ne_zero)).resolve_right Polynomial.X_ne_zero
  have h0 := congrArg (Polynomial.aeval (0 : ℚ)) hR0
  have hneg : (-L) * (-L⁻¹) = 1 := by
    rw [neg_mul_neg, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
  rw [map_zero, map_clearedSum, hmapR, map_one, zero_smul, zero_sub,
    clearedSum_of_mul_eq_one hQ hneg] at h0
  simp only [one_pow, one_mul, MvPolynomial.aeval_eq_eval] at h0
  refine (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ ?_)
  rw [Matrix.det_neg]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet

end FiniteTypeFoundations

end
