import Canon.Lemmas.ConformalBlock.Integrable.SlModule
import Canon.Lemmas.ConformalBlock.Sewing.LevelModule
import Canon.Lemmas.ConformalBlock.Sugawara.Modes
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for smooth currents

On the polynomials in `x 1, x 2, …` the mode `m > 0` of the Heisenberg algebra is `m ∂/∂x m`, the
mode `-m` multiplies by `x m`, and the mode `0` vanishes.  These are currents of level one for the
abelian Lie algebra `ℚ`, of no other level, and with the index reversed they are none.  The two
fields of the Weyl algebra are currents for a Lie algebra that is not abelian.  The zero modes
represent the Lie algebra, a finite-dimensional module has level zero, and over `ℂ` currents are the
same as smooth modules of the affine Lie algebra on Laurent series, such as the integrable modules
of affine `sl(N)`.
-/

namespace LieAlgebra.CurrentsSanity

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The mode of index `m` of the Heisenberg algebra. -/
noncomputable def heisenbergMode (m : ℤ) : Module.End ℚ (MvPolynomial ℕ ℚ) :=
  if 0 < m then (m : ℚ) • (pderiv m.toNat).toLinearMap
  else if m < 0 then LinearMap.mulLeft ℚ (X (-m).toNat) else 0

/-- A positive mode differentiates. -/
theorem heisenbergMode_of_pos {m : ℤ} (h : 0 < m) (p : MvPolynomial ℕ ℚ) :
    heisenbergMode m p = (m : ℚ) • pderiv m.toNat p := by
  rw [heisenbergMode, if_pos h]
  rfl

/-- A negative mode multiplies by a variable. -/
theorem heisenbergMode_of_neg {m : ℤ} (h : m < 0) (p : MvPolynomial ℕ ℚ) :
    heisenbergMode m p = X (-m).toNat * p := by
  rw [heisenbergMode, if_neg h.not_gt, if_pos h]
  rfl

/-- The mode of index zero vanishes. -/
theorem heisenbergMode_zero : heisenbergMode 0 = 0 := by
  simp [heisenbergMode]

/-- Partial derivatives commute. -/
theorem pderiv_pderiv_comm {σ : Type*} (i j : σ) (p : MvPolynomial σ ℚ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  let D : Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ) :=
    ⁅(pderiv i : Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ)), pderiv j⁆
  have h : D = 0 := derivation_ext fun k => by
    rw [Derivation.commutator_apply, pderiv_X, pderiv_X, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have hp := congrArg (fun d : Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ) => d p) h
  exact sub_eq_zero.1 ((Derivation.commutator_apply _).symm.trans hp)

/-- The commutator of two modes. -/
theorem heisenbergMode_commutator (m n : ℤ) (p : MvPolynomial ℕ ℚ) :
    heisenbergMode m (heisenbergMode n p) - heisenbergMode n (heisenbergMode m p) =
      if m + n = 0 then (m : ℚ) • p else 0 := by
  have key : ∀ {i j : ℤ}, 0 < i → j < 0 →
      heisenbergMode i (heisenbergMode j p) - heisenbergMode j (heisenbergMode i p) =
        if i + j = 0 then (i : ℚ) • p else 0 := by
    intro i j hi hj
    rw [heisenbergMode_of_pos hi, heisenbergMode_of_neg hj, heisenbergMode_of_pos hi,
      heisenbergMode_of_neg hj, Derivation.leibniz, pderiv_X]
    rcases eq_or_ne (i + j) 0 with h | h
    · rw [if_pos h, show (-j).toNat = i.toNat by omega, Pi.single_eq_same]
      simp [smul_add]
    · rw [if_neg h, Pi.single_eq_of_ne (by omega)]
      simp
  rcases lt_trichotomy m 0 with hm | rfl | hm <;> rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [if_neg (by omega), heisenbergMode_of_neg hm, heisenbergMode_of_neg hn,
      heisenbergMode_of_neg hn, heisenbergMode_of_neg hm]
    ring
  · rw [heisenbergMode_zero, if_neg (by omega)]
    simp
  · have h := key hn hm
    rw [← neg_sub, h, add_comm]
    split_ifs with h0
    · rw [show m = -n by omega]
      simp
    · simp
  · simp [heisenbergMode_zero]
  · simp [heisenbergMode_zero]
  · simp [heisenbergMode_zero]
  · exact key hm hn
  · rw [heisenbergMode_zero, if_neg (by omega)]
    simp
  · rw [if_neg (by omega), heisenbergMode_of_pos hm, heisenbergMode_of_pos hn,
      heisenbergMode_of_pos hn, heisenbergMode_of_pos hm, Derivation.map_smul,
      Derivation.map_smul,
      smul_comm (n : ℚ) (m : ℚ), ← smul_sub, ← smul_sub, pderiv_pderiv_comm]
    simp

/-- The currents of the Heisenberg algebra. -/
noncomputable def heisenberg : Currents (LinearMap.mul ℚ ℚ) 1 (MvPolynomial ℕ ℚ) where
  mode m := LinearMap.toSpanSingleton ℚ _ (heisenbergMode m)
  commutator m n x y := LinearMap.ext fun p => by
    have h := heisenbergMode_commutator m n p
    simp only [LinearMap.toSpanSingleton_apply, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.smul_apply, map_smul, smul_comm y x, ← smul_sub, h,
      LieRing.of_associative_ring_bracket, mul_comm y x, sub_self, zero_smul, zero_add,
      Module.End.one_apply, LinearMap.mul_apply']
    split_ifs <;> simp [smul_smul, mul_comm, mul_assoc]
  smooth p := by
    refine ⟨(p.vars.sup id : ℕ) + 1, fun m hm x => ?_⟩
    have hm0 : 0 < m := by omega
    have hv : m.toNat ∉ p.vars := fun h => by
      have := Finset.le_sup (f := id) h
      simp only [id_eq] at this
      omega
    rw [LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, heisenbergMode_of_pos hm0,
      pderiv_eq_zero_of_notMem_vars hv, smul_zero, smul_zero]

/-- **The Heisenberg algebra**: currents of level one whose mode `m > 0` is `m ∂/∂x m`, whose mode
`-m` multiplies by `x m`, and whose mode `0` vanishes. -/
theorem exists_currents_heisenberg :
    ∃ J : Currents (LinearMap.mul ℚ ℚ) 1 (MvPolynomial ℕ ℚ), J.mode 0 = 0 ∧
      ∀ m : ℕ, 0 < m → ∀ p, J.mode m 1 p = (m : ℚ) • pderiv m p ∧ J.mode (-m) 1 p = X m * p := by
  refine ⟨heisenberg, LinearMap.ext fun x => ?_, fun m hm p => ⟨?_, ?_⟩⟩
  · change x • heisenbergMode 0 = _
    rw [heisenbergMode_zero]
    simp
  · change (1 : ℚ) • heisenbergMode m p = _
    rw [heisenbergMode_of_pos (by omega)]
    simp
  · change (1 : ℚ) • heisenbergMode (-m) p = _
    rw [heisenbergMode_of_neg (by omega)]
    simp

/-- The Heisenberg modes have level one and no other level. -/
theorem level_eq_one {ℓ : ℚ} (J : Currents (LinearMap.mul ℚ ℚ) ℓ (MvPolynomial ℕ ℚ))
    (h : ∀ m, J.mode m 1 = heisenbergMode m) : ℓ = 1 := by
  have h1 := LinearMap.congr_fun (J.commutator 1 (-1) 1 1) 1
  have h2 := heisenbergMode_commutator 1 (-1) 1
  simp only [h, LinearMap.sub_apply, Module.End.mul_apply] at h1
  rw [h2] at h1
  simp at h1
  have h3 := congrArg (coeff 0) h1
  simpa [coeff_smul, eq_comm] using h3

/-- With the index reversed the Heisenberg modes are no currents of any level: no variable kills
the constant one. -/
theorem not_reversed {ℓ : ℚ} (J : Currents (LinearMap.mul ℚ ℚ) ℓ (MvPolynomial ℕ ℚ)) :
    ¬ ∀ m, J.mode m 1 = heisenbergMode (-m) := fun h => by
  obtain ⟨N, hN⟩ := J.smooth 1
  have h1 := hN (max N 1) (le_max_left _ _) 1
  have h2 : 1 ≤ max N 1 := le_max_right _ _
  rw [h, heisenbergMode_of_neg (by omega), mul_one] at h1
  exact X_ne_zero _ h1

/-- The strictly upper triangular matrices of size three. -/
def strictUpper : LieSubalgebra ℚ (Matrix (Fin 3) (Fin 3) ℚ) where
  carrier := {A | ∀ i j, j ≤ i → A i j = 0}
  add_mem' hA hB i j h := by rw [Matrix.add_apply, hA i j h, hB i j h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c A hA i j h := by rw [Matrix.smul_apply, hA i j h, smul_zero]
  lie_mem' {A B} hA hB i j h := by
    have key : ∀ {A B : Matrix (Fin 3) (Fin 3) ℚ}, (∀ i j, j ≤ i → A i j = 0) →
        (∀ i j, j ≤ i → B i j = 0) → (A * B) i j = 0 := fun {A B} hA hB => by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases le_total k i with hk | hk
      · rw [hA i k hk, zero_mul]
      · rw [hB k j (h.trans hk), mul_zero]
    rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply, key hA hB, key hB hA, sub_zero]

/-- The derivative of a multiple of a variable. -/
theorem pderiv_X_mul {σ : Type*} [DecidableEq σ] (i j : σ) (p : MvPolynomial σ ℚ) :
    pderiv i (X j * p) = X j * pderiv i p + if i = j then p else 0 := by
  rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
  split_ifs with h h' h' <;> simp_all

/-- The mode of index `m` of the first field of the Weyl algebra. -/
noncomputable def weylFirst (m : ℤ) : Module.End ℚ (MvPolynomial ℤ ℚ) :=
  if 0 ≤ m then (pderiv m).toLinearMap else LinearMap.mulLeft ℚ (X m)

/-- The mode of index `m` of the second field of the Weyl algebra. -/
noncomputable def weylSecond (m : ℤ) : Module.End ℚ (MvPolynomial ℤ ℚ) :=
  if 0 < m then -(pderiv (-m)).toLinearMap else LinearMap.mulLeft ℚ (X (-m))

/-- A mode of the first field on a polynomial. -/
theorem weylFirst_apply (m : ℤ) (p : MvPolynomial ℤ ℚ) :
    weylFirst m p = if 0 ≤ m then pderiv m p else X m * p := by
  rw [weylFirst]
  split_ifs <;> rfl

/-- A mode of the second field on a polynomial. -/
theorem weylSecond_apply (m : ℤ) (p : MvPolynomial ℤ ℚ) :
    weylSecond m p = if 0 < m then -pderiv (-m) p else X (-m) * p := by
  rw [weylSecond]
  split_ifs <;> rfl

/-- The modes of the first field commute. -/
theorem weylFirst_comm (m n : ℤ) (p : MvPolynomial ℤ ℚ) :
    weylFirst m (weylFirst n p) = weylFirst n (weylFirst m p) := by
  simp only [weylFirst_apply]
  split_ifs with hn hm hm
  · exact pderiv_pderiv_comm m n p
  · rw [pderiv_X_mul, if_neg (by omega), add_zero]
  · rw [pderiv_X_mul, if_neg (by omega), add_zero]
  · ring

/-- The modes of the second field commute. -/
theorem weylSecond_comm (m n : ℤ) (p : MvPolynomial ℤ ℚ) :
    weylSecond m (weylSecond n p) = weylSecond n (weylSecond m p) := by
  simp only [weylSecond_apply]
  split_ifs with hn hm hm
  · rw [map_neg, map_neg, pderiv_pderiv_comm]
  · rw [pderiv_X_mul, if_neg (by omega), add_zero, mul_neg]
  · rw [pderiv_X_mul, if_neg (by omega), add_zero, mul_neg]
  · ring

/-- The commutator of modes of the two fields. -/
theorem weyl_commutator (m n : ℤ) (p : MvPolynomial ℤ ℚ) :
    weylFirst m (weylSecond n p) - weylSecond n (weylFirst m p) = if m + n = 0 then p else 0 := by
  simp only [weylFirst_apply, weylSecond_apply]
  rcases lt_or_ge m 0 with hm | hm <;> rcases le_or_gt n 0 with hn | hn
  · rw [if_neg hm.not_ge, if_neg hm.not_ge, if_neg hn.not_gt, if_neg hn.not_gt,
      if_neg (by omega)]
    ring
  · rw [if_neg hm.not_ge, if_neg hm.not_ge, if_pos hn, if_pos hn, pderiv_X_mul]
    simp only [show -n = m ↔ m + n = 0 by omega]
    ring
  · rw [if_pos hm, if_pos hm, if_neg hn.not_gt, if_neg hn.not_gt, pderiv_X_mul,
      add_sub_cancel_left]
    simp only [show m = -n ↔ m + n = 0 by omega]
  · rw [if_pos hm, if_pos hm, if_pos hn, if_pos hn, if_neg (by omega), map_neg,
      pderiv_pderiv_comm, sub_self]

/-- **The Weyl algebra**: currents for a Lie algebra that is not abelian, the strictly upper
triangular matrices of size three. The modes of the two matrices next to the diagonal differentiate
or multiply by a variable, and the matrix in the corner is the constant one. -/
theorem exists_currents_weyl :
    ∃ J : Currents (0 : LinearMap.BilinForm ℚ (LieSubalgebra.lieSpan ℚ
        (Matrix (Fin 3) (Fin 3) ℚ) {Matrix.single 0 1 1, Matrix.single 1 2 1})) 0
        (MvPolynomial ℤ ℚ),
      ∀ m A p, J.mode m A p = A.1 0 1 • (if 0 ≤ m then pderiv m p else X m * p) +
        A.1 1 2 • (if 0 < m then -pderiv (-m) p else X (-m) * p) +
          (if m = 0 then A.1 0 2 else 0) • p := by
  have hu : ∀ A : LieSubalgebra.lieSpan ℚ (Matrix (Fin 3) (Fin 3) ℚ)
      {Matrix.single 0 1 1, Matrix.single 1 2 1}, A.1 ∈ strictUpper := fun A =>
    LieSubalgebra.lieSpan_le.2 (by
      rintro _ (rfl | rfl) i j h <;> fin_cases i <;> fin_cases j <;> simp_all) A.2
  refine ⟨⟨fun m => {
      toFun A := A.1 0 1 • weylFirst m + A.1 1 2 • weylSecond m +
        (if m = 0 then A.1 0 2 else 0) • 1
      map_add' A B := ?_
      map_smul' c A := ?_ }, fun m n A B => ?_, fun p => ?_⟩, fun m A p => ?_⟩
  · change (A.1 0 1 + B.1 0 1) • weylFirst m + (A.1 1 2 + B.1 1 2) • weylSecond m +
      (if m = 0 then A.1 0 2 + B.1 0 2 else 0) • 1 = _
    split_ifs <;> module
  · change (c * A.1 0 1) • weylFirst m + (c * A.1 1 2) • weylSecond m +
      (if m = 0 then c * A.1 0 2 else 0) • 1 = _
    rw [RingHom.id_apply]
    split_ifs <;> module
  · have hz : ∀ A B : LieSubalgebra.lieSpan ℚ (Matrix (Fin 3) (Fin 3) ℚ)
        {Matrix.single 0 1 1, Matrix.single 1 2 1}, ∀ i j, ⁅A, B⁆.1 i j =
          A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j + A.1 i 2 * B.1 2 j -
            (B.1 i 0 * A.1 0 j + B.1 i 1 * A.1 1 j + B.1 i 2 * A.1 2 j) := fun A B i j => by
      rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply,
        Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    have h1 := weylFirst_comm m n
    have h2 := weylSecond_comm m n
    have h3 := fun p => sub_eq_iff_eq_add.1 (weyl_commutator m n p)
    have h4 := fun p => sub_eq_iff_eq_add.1 (weyl_commutator n m p)
    refine LinearMap.ext fun p => ?_
    change (A.1 0 1 • weylFirst m (B.1 0 1 • weylFirst n p + B.1 1 2 • weylSecond n p +
          (if n = 0 then B.1 0 2 else 0) • p) +
        A.1 1 2 • weylSecond m (B.1 0 1 • weylFirst n p + B.1 1 2 • weylSecond n p +
          (if n = 0 then B.1 0 2 else 0) • p) +
        (if m = 0 then A.1 0 2 else 0) • (B.1 0 1 • weylFirst n p + B.1 1 2 • weylSecond n p +
          (if n = 0 then B.1 0 2 else 0) • p)) -
      (B.1 0 1 • weylFirst n (A.1 0 1 • weylFirst m p + A.1 1 2 • weylSecond m p +
          (if m = 0 then A.1 0 2 else 0) • p) +
        B.1 1 2 • weylSecond n (A.1 0 1 • weylFirst m p + A.1 1 2 • weylSecond m p +
          (if m = 0 then A.1 0 2 else 0) • p) +
        (if n = 0 then B.1 0 2 else 0) • (A.1 0 1 • weylFirst m p + A.1 1 2 • weylSecond m p +
          (if m = 0 then A.1 0 2 else 0) • p)) =
      ⁅A, B⁆.1 0 1 • weylFirst (m + n) p + ⁅A, B⁆.1 1 2 • weylSecond (m + n) p +
        (if m + n = 0 then ⁅A, B⁆.1 0 2 else 0) • p +
          (if m + n = 0 then (m : ℚ) * (0 * 0) else 0) • p
    simp only [map_add, map_smul, h1 p, h2 p, h3, h4, hz, hu A 0 0 le_rfl, hu A 1 1 le_rfl,
      hu A 2 2 le_rfl, hu A 1 0 (by decide), hu A 2 1 (by decide), hu B 0 0 le_rfl, hu B 1 1 le_rfl,
      hu B 2 2 le_rfl, hu B 1 0 (by decide), hu B 2 1 (by decide), add_comm n m]
    split_ifs <;> module
  · refine ⟨(p.vars.sup Int.natAbs : ℕ) + 1, fun m hm A => ?_⟩
    have hv : ∀ i : ℤ, i.natAbs = m → pderiv i p = 0 := fun i hi =>
      pderiv_eq_zero_of_notMem_vars fun h => by
        have := Finset.le_sup (f := Int.natAbs) h
        omega
    change A.1 0 1 • weylFirst m p + A.1 1 2 • weylSecond m p +
      (if m = 0 then A.1 0 2 else 0) • p = 0
    rw [weylFirst_apply, weylSecond_apply, if_pos (by omega), if_pos (by omega),
      if_neg (by omega), hv m (by omega), hv (-m) (by omega)]
    simp
  · change A.1 0 1 • weylFirst m p + A.1 1 2 • weylSecond m p +
      (if m = 0 then A.1 0 2 else 0) • p = _
    rw [weylFirst_apply, weylSecond_apply]

section General

variable {k g M : Type*} [Field k] [LieRing g] [LieAlgebra k g] [AddCommGroup M] [Module k M]
  {κ : LinearMap.BilinForm k g} {ℓ : k}

/-- The zero modes represent the Lie algebra. -/
theorem mode_zero_lie (J : Currents κ ℓ M) (x y : g) :
    J.mode 0 ⁅x, y⁆ = J.mode 0 x * J.mode 0 y - J.mode 0 y * J.mode 0 x := by
  rw [J.commutator]
  simp

/-- The modes of commuting elements commute unless their indices are opposite. -/
theorem commute_of_add_ne_zero (J : Currents κ ℓ M) {m n : ℤ} (h : m + n ≠ 0) {x y : g}
    (hxy : ⁅x, y⁆ = 0) : Commute (J.mode m x) (J.mode n y) :=
  sub_eq_zero.1 (by rw [J.commutator, hxy, if_neg h]; simp)

/-- Opposite modes of one element have the commutator of the Heisenberg algebra. -/
theorem mode_neg_commutator (J : Currents κ ℓ M) (m : ℤ) (x : g) :
    J.mode m x * J.mode (-m) x - J.mode (-m) x * J.mode m x = ((m : k) * (ℓ * κ x x)) • 1 := by
  rw [J.commutator, lie_self]
  simp

/-- A finite-dimensional module has level zero: the trace of a commutator vanishes. -/
theorem level_eq_zero_of_finiteDimensional [CharZero k] [FiniteDimensional k M] [Nontrivial M]
    (J : Currents κ ℓ M) {x : g} (hx : κ x x ≠ 0) : ℓ = 0 := by
  have h := congrArg (LinearMap.trace k M) (mode_neg_commutator J 1 x)
  rw [map_sub, LinearMap.trace_mul_comm, sub_self, map_smul, LinearMap.trace_one] at h
  have hd : (Module.finrank k M : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  simpa [hx, hd] using h.symm

end General

/-- The zero operators are currents of level zero for a form that is not zero. -/
theorem exists_currents_zero : ∃ J : Currents (LinearMap.mul ℚ ℚ) 0 ℚ, J.mode = 0 :=
  ⟨⟨0, fun m n x y => by simp, fun v => ⟨0, fun m _ x => rfl⟩⟩, rfl⟩

/-- The bound is the same for all elements of the Lie algebra: on the abelian Lie algebra of
polynomials the coefficients of index `m` are no modes of currents, although each polynomial has
only finitely many. -/
theorem not_exists_currents_coeff :
    ¬ ∃ J : Currents (0 : LinearMap.BilinForm ℚ (Polynomial ℚ)) 0 ℚ,
      ∀ (m : ℕ) (x : Polynomial ℚ), J.mode m x 1 = x.coeff m := by
  rintro ⟨J, hJ⟩
  obtain ⟨N, hN⟩ := J.smooth 1
  have h := hN N.toNat N.self_le_toNat (Polynomial.X ^ N.toNat)
  rw [hJ, Polynomial.coeff_X_pow_self] at h
  exact one_ne_zero h

/-- Over the complex numbers currents are the smooth modules of the affine Lie algebra on Laurent
series: every family of currents is the family of modes of such a module. -/
theorem exists_smoothModule_currents_eq {g M : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup M] [Module ℂ M] {κ : LinearMap.BilinForm ℂ g} {ℓ : ℂ}
    (hκ : κ.lieInvariant g) (hκs : κ.IsSymm) (J : Currents κ ℓ M) :
    ∃ (ρ : AffineLaurent.LevelModule hκ hκs ℓ M) (hρ : AffineLaurent.IsSmoothModule ρ),
      AffineLaurent.currents ρ hρ = J := by
  obtain ⟨ρ, hρ, -, h⟩ := J.exists_levelModule hκ hκs
  refine ⟨ρ, hρ, ?_⟩
  obtain ⟨mode, hc, hs⟩ := J
  obtain rfl : AffineLaurent.modeMap ρ = mode := funext h
  rfl

open CFT HahnSeries QuantumGroup TensorProduct in
/-- **The integrable modules of affine `sl(N)`** have currents of level `K`. They kill the highest
weight vector `v` in positive degree, so that
`J 1 x (J (-1) y v) = J 0 [x, y] v + K tr (x y) v`. -/
theorem exists_currents_slRep {N : ℕ} (hN : 2 ≤ N) {K : ℕ}
    (w : {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K}) :
    ∃ J : Currents (slTraceForm N) (K : ℂ) (slModule hN w),
      (∀ m x, J.mode m x =
        (slRep hN w).toLieHom (AffineLaurent.loop _ _ (single m (1 : ℂ) ⊗ₜ x))) ∧
      (∀ m > 0, ∀ x, J.mode m x (slHighestVector hN w) = 0) ∧
      ∀ x y, J.mode 1 x (J.mode (-1) y (slHighestVector hN w)) =
        J.mode 0 ⁅x, y⁆ (slHighestVector hN w) +
          (K * slTraceForm N x y) • slHighestVector hN w := by
  have h : ∀ m > 0, ∀ x, (slRep hN w).toLieHom
      (AffineLaurent.loop _ _ (single m (1 : ℂ) ⊗ₜ x)) (slHighestVector hN w) = 0 :=
    fun m hm x => (isIntegrableHighestWeight_slRep hN w).2.2.1 _
      (fun n hn => coeff_single_of_ne (by omega)) x
  refine ⟨AffineLaurent.currents _ (isSmoothModule_slRep hN w), fun m x => rfl, h,
    fun x y => ?_⟩
  have h1 := LinearMap.congr_fun ((AffineLaurent.currents _
    (isSmoothModule_slRep hN w)).commutator 1 (-1) x y) (slHighestVector hN w)
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    show (AffineLaurent.currents _ (isSmoothModule_slRep hN w)).mode 1 x _ = 0 from h 1 one_pos x,
    map_zero, sub_zero] at h1
  simpa using h1

end LieAlgebra.CurrentsSanity
