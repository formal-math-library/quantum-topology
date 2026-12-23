import Canon.AlgebraicGeometry.EtaleCohomology.Lefschetz
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open Polynomial

namespace LinearMap

/-- Dimensions of the model: `1, 2, 1, 0, 0, …`. -/
def modelDim : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | _ => 0

/-- Scalars of the model: `f` acts on `Hⁱ` as `1, a, q` for `i = 0, 1, 2`. -/
def modelCoeff (a q : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => a
  | _ => q

/-- The model endomorphism of `Hⁱ = ℚ^{modelDim i}`: the scalar `modelCoeff a q i`. -/
noncomputable def modelEnd (a q : ℚ) (i : ℕ) : Module.End ℚ (Fin (modelDim i) → ℚ) :=
  Matrix.toLin' (Matrix.diagonal fun _ => modelCoeff a q i)

private lemma modelDim_add_three (k : ℕ) : modelDim (k + 3) = 0 := rfl

private lemma trace_modelEnd (a q : ℚ) (i : ℕ) :
    LinearMap.trace ℚ _ (modelEnd a q i) = (modelDim i : ℚ) * modelCoeff a q i := by
  rw [modelEnd, Matrix.trace_toLin'_eq, Matrix.trace_diagonal]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma charpolyRev_diagonal {n : Type*} [Fintype n] [DecidableEq n] (c : n → ℚ) :
    (Matrix.diagonal c).charpolyRev = ∏ i, (1 - X * C (c i)) := by
  have h : (1 : Matrix n n ℚ[X]) - (X : ℚ[X]) • (Matrix.diagonal c).map C =
      Matrix.diagonal fun i => 1 - X * C (c i) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [map_zero, Matrix.diagonal_map, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, X_mul_C, coeff_sub, coeff_C_mul]
    · simp only [map_zero, Matrix.diagonal_map, Matrix.sub_apply, Matrix.one_apply_ne hij,
        Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, smul_eq_mul, mul_zero, sub_self,
        coeff_zero, X_mul_C]
  rw [Matrix.charpolyRev, h, Matrix.det_diagonal]

private lemma charpolyRev_modelEnd (a q : ℚ) (i : ℕ) :
    (modelEnd a q i).charpolyRev = (1 - X * C (modelCoeff a q i)) ^ modelDim i := by
  rw [charpolyRev, modelEnd, Matrix.charpoly_toLin', Matrix.reverse_charpoly,
    charpolyRev_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `det(1 - Tf)` (`LinearMap.charpolyRev`, reused from
`Canon.LinearAlgebra.BilinearForm.Discriminant`) of the linear map of a matrix `A` is Mathlib's
`Matrix.charpolyRev A`, `det(1 - T·A)`. Catches the unreversed `det(T - f)` and the sign flip
`det(1 + Tf)`.
Catalogue: nt-not-trace-and-determinant-notation-on-total-cohomology. -/
theorem charpolyRev_toLin'_rat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    (Matrix.toLin' A).charpolyRev = A.charpolyRev := by
  rw [charpolyRev, Matrix.charpoly_toLin', Matrix.reverse_charpoly]

/-- The coefficient of `T` in `det(1 - Tf)` is `-tr f`. Catches `det(1 + Tf)` (coefficient
`+tr f`) and the unreversed `det(T - f)`.
Catalogue: nt-not-trace-and-determinant-notation-on-total-cohomology. -/
theorem coeff_one_charpolyRev_of_free {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (f : Module.End R M) :
    f.charpolyRev.coeff 1 = -LinearMap.trace R M f := by
  classical
  rw [charpolyRev, ← LinearMap.charpoly_toMatrix f (Module.Free.chooseBasis R M),
    Matrix.reverse_charpoly, Matrix.coeff_charpolyRev_eq_neg_trace,
    LinearMap.trace_eq_matrix_trace R (Module.Free.chooseBasis R M)]

/-- The constant term of `det(1 - Tf)` is `1`. Catches the unreversed `det(T - f)`, whose
constant term is `±det f`.
Catalogue: nt-not-trace-and-determinant-notation-on-total-cohomology. -/
theorem eval_zero_charpolyRev_of_free {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] (f : Module.End R M) :
    f.charpolyRev.eval 0 = 1 := by
  classical
  rw [charpolyRev, ← LinearMap.charpoly_toMatrix f (Module.Free.chooseBasis R M),
    Matrix.reverse_charpoly, Matrix.eval_charpolyRev]

/-- `det(1 - Tf)` of an endomorphism of a subsingleton (zero) module is `1`, the degenerate case
of the module docstring.
Catalogue: nt-not-trace-and-determinant-notation-on-total-cohomology. -/
theorem charpolyRev_of_subsingleton {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [Subsingleton M] (f : Module.End R M) :
    f.charpolyRev = 1 := by
  nontriviality R
  classical
  have : IsEmpty (Module.Free.ChooseBasisIndex R M) :=
    ⟨fun i => (Module.Free.chooseBasis R M).ne_zero i (Subsingleton.elim _ _)⟩
  rw [charpolyRev, ← LinearMap.charpoly_toMatrix f (Module.Free.chooseBasis R M),
    Matrix.reverse_charpoly, Matrix.charpolyRev, Matrix.det_isEmpty]

/-- On the model, `tr(f | H*) = 1 - 2a + q`. Catches a dropped or shifted sign and a sum
truncated below degree `2`.
Catalogue: nt-not-trace-and-determinant-notation-on-total-cohomology. -/
theorem alternatingTrace_model (a q : ℚ) : alternatingTrace (modelEnd a q) = 1 - 2 * a + q := by
  rw [alternatingTrace, finsum_eq_sum_of_support_subset (s := Finset.range 3)]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, trace_modelEnd]
    simp only [pow_zero, modelDim, Nat.cast_one, modelCoeff, mul_one, zero_add, pow_one,
      Nat.cast_ofNat, neg_mul, one_mul, even_two, Even.neg_pow, one_pow, add_left_inj]
    ring
  · intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h)
    exact hi (by
      rw [trace_modelEnd, modelDim_add_three]
      simp only [CharP.cast_eq_zero, zero_mul, mul_zero])

/-- A family concentrated in degree `n` has `tr(f | H*) = (-1)^n tr(f_n)`. Catches any sign
other than `(-1)^i` and any truncation at a fixed bound (false for `n` above it).
Catalogue: nt-not-trace-and-determinant-notation-on-total-cohomology. -/
theorem alternatingTrace_of_concentrated {R : Type*} [CommRing R] {H : ℕ → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)] (f : ∀ i, Module.End R (H i)) (n : ℕ)
    (h : ∀ i, i ≠ n → LinearMap.trace R (H i) (f i) = 0) :
    alternatingTrace f = (-1 : R) ^ n * LinearMap.trace R (H n) (f n) :=
  finsum_eq_single _ n fun i hi => by rw [h i hi, mul_zero]

/-- The zero family has `tr(0 | H*) = 0`, the degenerate case of the module docstring.
Catalogue: nt-not-trace-and-determinant-notation-on-total-cohomology. -/
theorem alternatingTrace_zero {R : Type*} [CommRing R] {H : ℕ → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)] :
    alternatingTrace (fun i => (0 : Module.End R (H i))) = 0 := by
  simp only [alternatingTrace, map_zero, mul_zero, finsum_zero]

/-- On the model, `det(1 - Tf | H*) = (1 - T)(1 - qT) / (1 - aT)²`. Catches the zeta-function
exponent `(-1)^(i+1)` (the inverse), a dropped exponent, and `det(T - f)` factors.
Catalogue: nt-not-trace-and-determinant-notation-on-total-cohomology. -/
theorem alternatingCharpolyRev_model (a q : ℚ) :
    alternatingCharpolyRev (modelEnd a q) =
      algebraMap ℚ[X] (RatFunc ℚ) ((1 - X) * (1 - X * C q)) /
        algebraMap ℚ[X] (RatFunc ℚ) ((1 - X * C a) ^ 2) := by
  rw [alternatingCharpolyRev, finprod_eq_prod_of_mulSupport_subset (s := Finset.range 3)]
  · simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty,
      charpolyRev_modelEnd]
    simp only [modelCoeff, map_one, mul_one, modelDim, pow_one, map_sub, Int.reduceNeg, pow_zero,
      zpow_ofNat, one_mul, X_mul_C, map_pow, map_mul, zpow_neg, even_two, Even.neg_pow, one_pow,
      div_eq_mul_inv]
    ring
  · intro i hi
    rw [Function.mem_mulSupport] at hi
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h)
    exact hi (by
      rw [charpolyRev_modelEnd, modelDim_add_three]
      simp only [X_mul_C, pow_zero, map_one, Int.reduceNeg, one_zpow])

/-- A family concentrated in degree `n` has `det(1 - Tf | H*) = det(1 - Tf_n)^{(-1)^n}`.
Catches any exponent other than `(-1)^i`.
Catalogue: nt-not-trace-and-determinant-notation-on-total-cohomology. -/
theorem alternatingCharpolyRev_of_concentrated {K : Type*} [Field K] {H : ℕ → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Module.Finite K (H i)]
    (f : ∀ i, Module.End K (H i)) (n : ℕ) (h : ∀ i, i ≠ n → (f i).charpolyRev = 1) :
    alternatingCharpolyRev f =
      algebraMap K[X] (RatFunc K) (f n).charpolyRev ^ ((-1 : ℤ) ^ n) :=
  finprod_eq_single _ n fun i hi => by rw [h i hi, map_one, one_zpow]

/-- A family of zero spaces has `det(1 - Tf | H*) = 1`, the degenerate case of the module
docstring.
Catalogue: nt-not-trace-and-determinant-notation-on-total-cohomology. -/
theorem alternatingCharpolyRev_of_subsingleton {K : Type*} [Field K] {H : ℕ → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Module.Finite K (H i)]
    [∀ i, Subsingleton (H i)] (f : ∀ i, Module.End K (H i)) :
    alternatingCharpolyRev f = 1 := by
  simp only [alternatingCharpolyRev, charpolyRev_of_subsingleton, map_one, one_zpow, finprod_one]

end LinearMap
