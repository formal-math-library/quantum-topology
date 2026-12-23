/-
Tests for the non-Cartan part of the adjoint representation of `SU(2)`.
-/
import Canon.Gauge.AdjointNonCartan
import Canon.Lemmas.Gauge.AdjointNonCartan
import Canon.Lemmas.Gauge.TorusSU2
import Canon.Lemmas.Gauge.Holonomy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Tests for `Gauge.adjointNonCartan`

The basis: `E` and `F` have trace zero and are the root vectors of the Cartan element
`H = diag(1, -1)`, with `[H, E] = 2E` and `[H, F] = -2F`.

The representation: when the holonomy around `γ` is `diag(a, b)` it sends `γ` to `diag(a², b²)`;
it is the matrix of the adjoint action `A ↦ σ(γ) A σ(γ)⁻¹` on the matrices with zero diagonal,
while the diagonal matrices are fixed.  A class of holonomy `diag(e^{πia}, e^{-πia})` acts
through the characters `e^{2πia}` and `e^{-2πia}`, trivially exactly when `a` is an integer; in
particular a class of holonomy `-1` acts trivially, unlike in the defining representation.  For
the flat connection on the circle with the holonomy `diag(u, u⁻¹)` around the circle, the loop
running once around acts by `diag(u², u⁻²)`.  A rotation that is not diagonal does not map the
non-Cartan part to itself.
-/

namespace AdjointNonCartanSanity

open Gauge

/-! ### The basis of the non-Cartan part -/

/-- Value. The first basis vector is the matrix unit `E = e₀₁` and the second `F = e₁₀`. -/
theorem nonCartanBasis_eq :
    nonCartanBasis 0 = !![0, 1; 0, 0] ∧ nonCartanBasis 1 = !![0, 0; 1, 0] := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [nonCartanBasis]

/-- Property. The basis vectors have trace zero: they lie in `sl(2, ℂ)`. -/
theorem trace_nonCartanBasis (j : Fin 2) : (nonCartanBasis j).trace = 0 := by
  fin_cases j <;> simp [nonCartanBasis, Matrix.trace]

/-- Property. The basis vectors are the root vectors of the Cartan element `H = diag(1, -1)`:
`[H, E] = 2E` and `[H, F] = -2F`. -/
theorem cartan_bracket_nonCartanBasis :
    Matrix.diagonal ![(1 : ℂ), -1] * nonCartanBasis 0 -
        nonCartanBasis 0 * Matrix.diagonal ![(1 : ℂ), -1] = (2 : ℂ) • nonCartanBasis 0 ∧
      Matrix.diagonal ![(1 : ℂ), -1] * nonCartanBasis 1 -
        nonCartanBasis 1 * Matrix.diagonal ![(1 : ℂ), -1] = (-2 : ℂ) • nonCartanBasis 1 := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nonCartanBasis, Matrix.mul_apply, Matrix.diagonal_apply]
    all_goals norm_num

/-- Property. The coefficients of `x E + y F` are `x` and `y`, whatever is added on the
diagonal. -/
theorem nonCartanCoord_combination (x y : ℂ) (d : Fin 2 → ℂ) :
    nonCartanCoord (x • nonCartanBasis 0 + y • nonCartanBasis 1 + Matrix.diagonal d) =
      ![x, y] := by
  funext i
  fin_cases i <;> simp [nonCartanCoord, nonCartanBasis]

/-- Property. A matrix with zero diagonal is the combination of `E` and `F` with its
coefficients. -/
theorem sum_nonCartanCoord_smul (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : ∀ i, X i i = 0) :
    ∑ i, nonCartanCoord X i • nonCartanBasis i = X := by
  have h0 := hX 0
  have h1 := hX 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nonCartanCoord, nonCartanBasis, Fin.sum_univ_two, h0, h1]

/-! ### The representation -/

section General

variable {X : Type*} [TopologicalSpace X] {x₀ : X}
  (σ : FundamentalGroup X x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
  (hσ : ∀ γ, (σ γ : Matrix (Fin 2) (Fin 2) ℂ).IsDiag)

/-- Value. When the holonomy around `γ` is `diag(a, b)`, the representation sends `γ` to
`diag(a², b²)`. -/
theorem adjointNonCartan_eq_diagonal_sq (γ : FundamentalGroup X x₀) :
    (adjointNonCartan σ hσ γ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![(σ γ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 2,
        (σ γ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ^ 2] :=
  adjointNonCartan_apply σ hσ γ

/-- Value of the source. A class whose holonomy is `diag(e^{πia}, e^{-πia})` acts on the
non-Cartan part through the characters `e^{2πia}` and `e^{-2πia}`. -/
theorem adjointNonCartan_of_holonomy (γ : FundamentalGroup X x₀) (a : ℂ)
    (hγ : (σ γ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal
      ![Complex.exp (Real.pi * Complex.I * a), Complex.exp (-(Real.pi * Complex.I * a))]) :
    (adjointNonCartan σ hσ γ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal
      ![Complex.exp (2 * Real.pi * Complex.I * a),
        Complex.exp (-(2 * Real.pi * Complex.I * a))] := by
  have e1 : ((2 : ℕ) : ℂ) * (Real.pi * Complex.I * a) = 2 * Real.pi * Complex.I * a := by
    push_cast; ring
  have e2 : ((2 : ℕ) : ℂ) * -(Real.pi * Complex.I * a) = -(2 * Real.pi * Complex.I * a) := by
    push_cast; ring
  rw [adjointNonCartan_apply_of_eq_diagonal σ hσ γ _ _ hγ, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, e1, e2]

/-- Property. The representation is the matrix of the adjoint action on the matrices with zero
diagonal, in the basis `E`, `F`. -/
theorem conj_eq_sum_adjointNonCartan_smul (γ : FundamentalGroup X x₀)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : ∀ i, A i i = 0) :
    (σ γ : Matrix (Fin 2) (Fin 2) ℂ) * A *
        ((σ γ)⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) =
      ∑ i, ((adjointNonCartan σ hσ γ : Matrix (Fin 2) (Fin 2) ℂ).mulVec (nonCartanCoord A)) i •
        nonCartanBasis i :=
  conj_eq_sum_adjointNonCartan σ hσ γ A hA

/-- Property. `E` and `F` are eigenvectors of the adjoint action of the holonomy around `γ`,
with the diagonal entries of the representation as eigenvalues. -/
theorem conj_nonCartanBasis (γ : FundamentalGroup X x₀) (j : Fin 2) :
    (σ γ : Matrix (Fin 2) (Fin 2) ℂ) * nonCartanBasis j *
        ((σ γ)⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) =
      (adjointNonCartan σ hσ γ : Matrix (Fin 2) (Fin 2) ℂ) j j • nonCartanBasis j := by
  rw [conj_eq_sum_adjointNonCartan σ hσ γ (nonCartanBasis j)
    (by intro i; fin_cases i <;> fin_cases j <;> simp [nonCartanBasis]),
    adjointNonCartan_apply]
  ext i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    simp [nonCartanCoord, nonCartanBasis, Fin.sum_univ_two, Matrix.mulVec, dotProduct]

/-- Property. The adjoint action of a diagonal element of `SU(2)` fixes the diagonal matrices:
the Cartan part carries the trivial representation. -/
theorem conj_cartan (s : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hs : (s : Matrix (Fin 2) (Fin 2) ℂ).IsDiag) (d : Fin 2 → ℂ) :
    (s : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal d *
        ((s⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal d :=
  conj_diagonal s hs d

/-- Property. The representation has determinant `1`. -/
theorem det_adjointNonCartan (γ : FundamentalGroup X x₀) :
    (adjointNonCartan σ hσ γ : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  rw [adjointNonCartan_apply, Matrix.det_diagonal, Fin.prod_univ_two]
  have h := diag_mul_diag_of_isDiag (σ γ) (hσ γ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← mul_pow, h, one_pow]

/-- Something that fails. A class whose holonomy is the central element `-1` of `SU(2)` acts
trivially on the non-Cartan part, so the representation is not the defining representation of
`SU(2)` along the holonomy. -/
theorem adjointNonCartan_of_neg_one (γ : FundamentalGroup X x₀)
    (hγ : (σ γ : Matrix (Fin 2) (Fin 2) ℂ) = -1) :
    adjointNonCartan σ hσ γ = 1 := by
  apply Units.ext
  rw [adjointNonCartan_apply, hγ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Property. A class of holonomy `diag(e^{πia}, e^{-πia})`, `a` real, acts trivially on the
non-Cartan part exactly when `a` is an integer. -/
theorem adjointNonCartan_eq_one_iff (γ : FundamentalGroup X x₀) (a : ℝ)
    (hγ : (σ γ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal
      ![Complex.exp (Real.pi * Complex.I * a), Complex.exp (-(Real.pi * Complex.I * a))]) :
    adjointNonCartan σ hσ γ = 1 ↔ ∃ n : ℤ, a = n := by
  have key : Complex.exp (2 * Real.pi * Complex.I * a) = 1 ↔ ∃ n : ℤ, a = n := by
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h2 : (a : ℂ) * (2 * Real.pi * Complex.I) = n * (2 * Real.pi * Complex.I) := by
        rw [← hn]; ring
      have h3 := mul_right_cancel₀ Complex.two_pi_I_ne_zero h2
      exact_mod_cast h3
    · rintro ⟨n, rfl⟩
      exact ⟨n, by push_cast; ring⟩
  rw [← key]
  constructor
  · intro h
    have h1 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) ℂ =>
      (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simp only [adjointNonCartan_of_holonomy σ hσ γ a hγ] at h1
    simpa using h1
  · intro h
    apply Units.ext
    rw [adjointNonCartan_of_holonomy σ hσ γ a hγ, Complex.exp_neg, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

end General

/-! ### The circle -/

/-- A real example. For the flat `SU(2)`-connection on the unit circle whose holonomy around
the circle is `diag(u, u⁻¹)`, the loop running once around the circle acts on the non-Cartan
part by `diag(u², u⁻²)`. -/
theorem adjointNonCartan_circle (a : ℝ) (u : Circle) :
    (adjointNonCartan (circleHolonomy (Circle.exp a) (torusSU2 u))
        (isDiag_circle_torusSU2 (Circle.exp a) u)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop a 1))) :
      Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![(u : ℂ) ^ 2, ((u⁻¹ : Circle) : ℂ) ^ 2] :=
  adjointNonCartan_apply_of_eq_diagonal _ _ _ _ _ (coe_circle_torusSU2_holonomy_loop a u)

/-- Value. For the flat `SU(2)`-connection on the unit circle whose holonomy around the circle
is the torus element of angle `π / 4`, which is `diag(e^{iπ/4}, e^{-iπ/4})`, the loop running
once around the circle acts on the non-Cartan part by `diag(i, -i)`. -/
theorem adjointNonCartan_circle_quarter (a : ℝ) :
    (adjointNonCartan (circleHolonomy (Circle.exp a) (torusSU2 (Circle.exp (Real.pi / 4))))
        (isDiag_circle_torusSU2 (Circle.exp a) (Circle.exp (Real.pi / 4)))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop a 1))) :
      Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![Complex.I, -Complex.I] := by
  have hl : (circleHolonomy (Circle.exp a)
      (torusSU2 (Circle.exp (Real.pi / 4))) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (Circle.loop a 1))) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp ((Real.pi / 4 : ℝ) * Complex.I),
        Complex.exp (-((Real.pi / 4 : ℝ) * Complex.I))] := by
    rw [circleHolonomy_loop, zpow_one, coe_torusSU2_exp]
  rw [adjointNonCartan_apply_of_eq_diagonal _ _ _ _ _ hl, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul]
  have h1 : ((2 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : ((2 : ℕ) : ℂ) * -(((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, h2, Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [Complex.inv_I]

/-- Something that fails. The rotation with entries `3/5` and `4/5`, an element of `SU(2)` that
is not diagonal, does not map the non-Cartan part to itself: the conjugate of `E` has a
diagonal entry that is not zero. -/
theorem exists_conj_nonCartanBasis_diag_ne_zero :
    ∃ s : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ((s : Matrix (Fin 2) (Fin 2) ℂ) * nonCartanBasis 0 *
        ((s⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 ≠ 0 := by
  have hs : (!![3 / 5, -(4 / 5); 4 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_ofNat] <;>
        norm_num
    · rw [Matrix.det_fin_two]
      simp
      norm_num
  refine ⟨⟨_, hs⟩, ?_⟩
  change ((!![3 / 5, -(4 / 5); 4 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℂ) * nonCartanBasis 0 *
    star (!![3 / 5, -(4 / 5); 4 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 ≠ 0
  simp [nonCartanBasis, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_ofNat,
    Matrix.vecMul, dotProduct]

end AdjointNonCartanSanity
