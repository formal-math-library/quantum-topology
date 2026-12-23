import Canon.Algebra.Lie.Representation.Invariant
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

namespace LieAlgebra.JHalfAgreement

variable {K L ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [Fintype ι]
  [DecidableEq ι]

/-- The series `j` begins with `1`: its constant term is `1`.
See more: Bar-Natan–Le–Thurston, *Two applications of elementary knot theory to Lie algebras and
Vassiliev invariants*, §1.1, unnumbered. -/
theorem constantCoeff_jSeries (b : Module.Basis ι K L) :
    MvPowerSeries.constantCoeff (LieAlgebra.jSeries b) = 1 := by
  dsimp only [LieAlgebra.jSeries]
  set A : Matrix ι ι (MvPolynomial ι K) := Matrix.of fun k l =>
    ∑ i, MvPolynomial.X i * MvPolynomial.C (LieAlgebra.structureConstants b i l k) with hAdef
  set E : Matrix ι ι (MvPowerSeries ι K) := Matrix.of fun k l α =>
    (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
      MvPolynomial.coeff α ((A ^ α.degree) k l) with hEdef
  have hE : ∀ k l α, MvPowerSeries.coeff α (E k l) =
      (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
        MvPolynomial.coeff α ((A ^ α.degree) k l) := fun _ _ _ => rfl
  rw [RingHom.map_det, show MvPowerSeries.constantCoeff.mapMatrix E = 1 from ?_, Matrix.det_one]
  ext k l
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    hE]
  by_cases hkl : k = l <;> simp [Matrix.one_apply, hkl]

/-- `j^{1/2}` begins with `1`: its constant term is `1`.
See more: Bar-Natan–Le–Thurston, *Two applications of elementary knot theory to Lie algebras and
Vassiliev invariants*, §1.1, unnumbered. -/
theorem constantCoeff_jHalfSeries (b : Module.Basis ι K L) :
    MvPowerSeries.constantCoeff (LieAlgebra.jHalfSeries b) = 1 := by
  have hj : MvPowerSeries.constantCoeff (LieAlgebra.jSeries b - 1) = 0 := by
    rw [map_sub, constantCoeff_jSeries, map_one, sub_self]
  have ha : PowerSeries.HasSubst (LieAlgebra.jSeries b - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hj
  rw [LieAlgebra.jHalfSeries, PowerSeries.constantCoeff_subst ha, finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [map_pow, hj, zero_pow hd]

/-- `j^{1/2}` squares to `j`.
See more: Bar-Natan–Le–Thurston, *Two applications of elementary knot theory to Lie algebras and
Vassiliev invariants*, §1.1, unnumbered. -/
theorem jHalfSeries_pow_two (b : Module.Basis ι K L) :
    LieAlgebra.jHalfSeries b ^ 2 = LieAlgebra.jSeries b := by
  have hj : MvPowerSeries.constantCoeff (LieAlgebra.jSeries b - 1) = 0 := by
    rw [map_sub, constantCoeff_jSeries, map_one, sub_self]
  have ha : PowerSeries.HasSubst (LieAlgebra.jSeries b - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hj
  rw [LieAlgebra.jHalfSeries, ← PowerSeries.subst_pow ha, pow_two,
    ← PowerSeries.binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) by norm_num,
    PowerSeries.binomialSeries_nat, pow_one, ← PowerSeries.coe_substAlgHom ha, map_add, map_one,
    PowerSeries.substAlgHom_X]
  ring

/-- Agreement (Bar-Natan–Le–Thurston §1.1): `j^{1/2}` is the square root of `j` that begins with
`1`. A power series `f` in the coordinates of `b` is `jHalfSeries b` iff its constant
term is `1` and `f² = jSeries b`.
See more: Bar-Natan–Le–Thurston, *Two applications of elementary knot theory to Lie algebras and
Vassiliev invariants*, §1.1, unnumbered.
Catalogue: qt-def-duflo-j-function. -/
theorem eq_jHalfSeries_iff (b : Module.Basis ι K L) (f : MvPowerSeries ι K) :
    f = LieAlgebra.jHalfSeries b ↔
      MvPowerSeries.constantCoeff f = 1 ∧ f ^ 2 = LieAlgebra.jSeries b := by
  constructor
  · rintro rfl
    exact ⟨constantCoeff_jHalfSeries b, jHalfSeries_pow_two b⟩
  · rintro ⟨h0, h2⟩
    have hprod : (f - LieAlgebra.jHalfSeries b) * (f + LieAlgebra.jHalfSeries b) = 0 := by
      rw [show (f - LieAlgebra.jHalfSeries b) * (f + LieAlgebra.jHalfSeries b) =
        f ^ 2 - LieAlgebra.jHalfSeries b ^ 2 by ring, h2, jHalfSeries_pow_two, sub_self]
    rcases mul_eq_zero.1 hprod with h | h
    · exact sub_eq_zero.1 h
    · have hc := congrArg MvPowerSeries.constantCoeff h
      rw [map_add, h0, constantCoeff_jHalfSeries, map_zero] at hc
      norm_num at hc

/-- Agreement (Bar-Natan–Le–Thurston §1.1), at the two-dimensional Lie algebra over `ℚ` with
`[e₀, e₁] = e₁`: there `ad x` has the eigenvalues `0` and `x₀`, so
`j^{1/2} = (sinh(x₀/2)/(x₀/2))^{1/2} + ⋯ = 1 + x₀²/48 + ⋯`, and the coefficient of `x₀²` in
`jHalfSeries b` is `1/48`.
See more: Bar-Natan–Le–Thurston, *Two applications of elementary knot theory to Lie algebras and
Vassiliev invariants*, §1.1, unnumbered.
Catalogue: qt-def-duflo-j-function. -/
theorem coeff_jHalfSeries_single_zero_two :
    ∀ (L : Type) [LieRing L] [LieAlgebra ℚ L] (b : Module.Basis (Fin 2) ℚ L),
      ⁅b 0, b 1⁆ = b 1 →
        MvPowerSeries.coeff (Finsupp.single 0 2) (LieAlgebra.jHalfSeries b) = 1 / 48 := by
  intro L _ _ b h01
  have h10 : ⁅b 1, b 0⁆ = -b 1 := by rw [← lie_skew, h01]
  set A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ) := Matrix.of fun k l =>
    ∑ i, MvPolynomial.X i * MvPolynomial.C (LieAlgebra.structureConstants b i l k) with hAdef
  have hA : A = !![0, 0; -MvPolynomial.X 1, MvPolynomial.X 0] := by
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [hAdef, LieAlgebra.structureConstants, h01, h10, Fin.sum_univ_two]
  have hA2 : A ^ 2 = !![0, 0; -(MvPolynomial.X 0 * MvPolynomial.X 1),
      MvPolynomial.X 0 * MvPolynomial.X 0] := by
    rw [hA, pow_two, Matrix.mul_fin_two]
    simp [mul_comm]
  set E : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 2) ℚ) := Matrix.of fun k l α =>
    (if Even α.degree then ((2 : ℚ) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
      MvPolynomial.coeff α ((A ^ α.degree) k l) with hEdef
  have hE : ∀ k l α, MvPowerSeries.coeff α (E k l) =
      (if Even α.degree then ((2 : ℚ) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
        MvPolynomial.coeff α ((A ^ α.degree) k l) := fun _ _ _ => rfl
  have hjE : LieAlgebra.jSeries b = E.det := rfl
  have hj1 : MvPowerSeries.coeff (Finsupp.single 0 1) (LieAlgebra.jSeries b) = 0 := by
    rw [hjE, Matrix.det_fin_two, map_sub, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
      Finsupp.antidiagonal_single, Finset.sum_map, Finset.sum_map]
    simp [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, hE,
      Finsupp.degree_single]
  have hj2 : MvPowerSeries.coeff (Finsupp.single 0 2) (LieAlgebra.jSeries b) = 1 / 24 := by
    rw [hjE, Matrix.det_fin_two, map_sub, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
      Finsupp.antidiagonal_single, Finset.sum_map, Finset.sum_map]
    simp [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, hE, hA2,
      Finsupp.degree_single, Nat.factorial]
    rw [← pow_two, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_pos rfl]
    norm_num
  set f := LieAlgebra.jHalfSeries b with hfdef
  have hf0 : MvPowerSeries.coeff 0 f = 1 := by
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hfdef, constantCoeff_jHalfSeries]
  have hsq : f * f = LieAlgebra.jSeries b := by rw [← pow_two, hfdef, jHalfSeries_pow_two]
  have hf1 : MvPowerSeries.coeff (Finsupp.single 0 1) f = 0 := by
    have h := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) hsq
    rw [hj1, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map] at h
    simp [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, hf0] at h
    linarith
  have h := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 2)) hsq
  rw [hj2, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map] at h
  simp [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, hf0, hf1] at h
  linarith

end LieAlgebra.JHalfAgreement
