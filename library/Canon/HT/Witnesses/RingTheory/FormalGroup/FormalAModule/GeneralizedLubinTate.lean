import Canon.RingTheory.FormalGroup.FormalAModule.GeneralizedLubinTate
import Canon.RingTheory.FormalGroup.FormalAModule.GeneralizedLubinTate.Sanity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section

open FormalAModule

namespace HT.Witnesses.RingTheory.FormalGroup.FormalAModule.GeneralizedLubinTate

/-- `b^p ≡ b mod pℤ_p` (the kernel of `ℤ_p → 𝔽_p` is `pℤ_p`; Fermat in `𝔽_p`). -/
theorem padicInt_sub_pow_mem (p : ℕ) [Fact p.Prime] (b : ℤ_[p]) :
    b - b ^ p ∈ Ideal.span {(p : ℤ_[p])} := by
  rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub,
    map_pow, ZMod.pow_card, sub_self]

/-- The Lubin–Tate setting over the `p`-adic integers: `A = B = ℤ_p`, `π = q = p`, `σ = id`
(the unramified case `B = W(𝔽_p) = ℤ_p` of the source's chief example, §30.1). -/
def padicSetting (p : ℕ) [Fact p.Prime] : LubinTateSetting ℤ_[p] (p : ℤ_[p]) p ℤ_[p] where
  σ := AlgHom.id _ _
  maximalIdeal_eq := by rw [PadicInt.maximalIdeal_eq_span_p, Algebra.algebraMap_self_apply]
  sub_pow_mem b := by
    rw [Algebra.algebraMap_self_apply, AlgHom.id_apply]
    exact padicInt_sub_pow_mem p b

/-- Instance: `(ℤ_3, π = 3, q = 3, ℤ_3, σ = id)` is a generalized Lubin–Tate setting (30.1.7):
`ℤ_3` is a torsion-free local `ℤ_3`-algebra with maximal ideal `3ℤ_3`, and `b^3 ≡ b mod 3`. -/
def padicSettingThree : LubinTateSetting ℤ_[3] (3 : ℤ_[3]) 3 ℤ_[3] :=
  padicSetting 3

open MvPowerSeries TensorProduct

/-- The shift `η(x_0, x_1) = (0, x_0)` on `M = ℤ_2²` (`η e_0 = e_1`, `η e_1 = 0`),
`σ`-semilinear for `σ = id` of `padicSetting 2`. -/
def wittShift :
    (Fin 2 → ℤ_[2]) →ₛₗ[((padicSetting 2).σ : ℤ_[2] →+* ℤ_[2])] (Fin 2 → ℤ_[2]) where
  toFun x := ![0, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp [padicSetting]

/-- `σ = id` on `ℤ_2`. -/
theorem padicSetting_two_σ (x : ℤ_[2]) : (padicSetting 2).σ x = x :=
  rfl

/-- The matrix of the shift in the standard basis has `D_{10} = 1` and zeros elsewhere. -/
theorem semilinearMatrix_wittShift (i j : Fin 2) :
    semilinearMatrix (Pi.basisFun ℤ_[2] (Fin 2)) wittShift i j =
      if i = 1 ∧ j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [semilinearMatrix, wittShift]

/-- `2 ∣ a - a²` in `ℤ_2`. -/
theorem exists_two_mul_eq (a : ℤ_[2]) : ∃ c, 2 * c = a - a ^ 2 := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (padicInt_sub_pow_mem 2 a)
  exact ⟨c, by rw [mul_comm]; exact_mod_cast hc⟩

/-- `(a - a²)/2 ∈ ℤ_2`. -/
def wittHalf (a : ℤ_[2]) : ℤ_[2] := (exists_two_mul_eq a).choose

/-- `2 · (a - a²)/2 = a - a²`. -/
theorem two_mul_wittHalf (a : ℤ_[2]) : 2 * wittHalf a = a - a ^ 2 :=
  (exists_two_mul_eq a).choose_spec

/-- `(a - a²)/2 = c` as soon as `2c = a - a²` (`ℤ_2` is a domain). -/
theorem wittHalf_eq {a c : ℤ_[2]} (h : 2 * c = a - a ^ 2) : wittHalf a = c :=
  mul_left_cancel₀ two_ne_zero (by rw [two_mul_wittHalf, h])

/-- The polynomials `(X_0 + Y_0, X_1 + Y_1 - X_0 Y_0)` (`X_j = X (0, j)`,
`Y_j = X (1, j)`): Witt addition `X_1 + Y_1 + (X_0² + Y_0² - (X_0 + Y_0)²)/2` at `p = 2`. -/
def wittLawPoly : Fin 2 → MvPolynomial (Fin 2 × Fin 2) ℤ_[2] :=
  ![.X (0, 0) + .X (1, 0), .X (0, 1) + .X (1, 1) - .X (0, 0) * .X (1, 0)]

/-- The law `G(X, Y) = (X_0 + Y_0, X_1 + Y_1 - X_0 Y_0)` as power series. -/
def wittLawFun : Fin 2 → MvPowerSeries (Fin 2 × Fin 2) ℤ_[2] :=
  fun i ↦ (wittLawPoly i : MvPowerSeries (Fin 2 × Fin 2) ℤ_[2])

/-- `G(a, b) = (a_0 + b_0, a_1 + b_1 - a_0 b_0)`. -/
theorem subst₂_wittLawFun {τ : Type*} (a b : Fin 2 → MvPowerSeries τ ℤ_[2]) :
    MvFormalGroup.subst₂ wittLawFun a b = ![a 0 + b 0, a 1 + b 1 - a 0 * b 0] := by
  funext i
  simp only [MvFormalGroup.subst₂, wittLawFun, subst_coe]
  fin_cases i <;> simp [wittLawPoly]

/-- The components of `G` as power series. -/
theorem wittLawFun_eq :
    wittLawFun = ![X (0, 0) + X (1, 0), X (0, 1) + X (1, 1) - X (0, 0) * X (1, 0)] := by
  funext i
  fin_cases i
  · simp [wittLawFun, wittLawPoly]
  · change MvPolynomial.coeToMvPowerSeries.ringHom (wittLawPoly 1) = _
    simp only [wittLawPoly, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [map_sub, map_add, map_mul]
    simp

/-- `X_s X_t` has no part of total degree `< 2`. -/
theorem truncTotal_two_X_mul_X (s t : Fin 2 × Fin 2) :
    truncTotal 2 (X s * X t : MvPowerSeries (Fin 2 × Fin 2) ℤ_[2]) = 0 := by
  refine MvPolynomial.ext _ _ fun x ↦ ?_
  rw [coeff_truncTotal_eq_ite, MvPolynomial.coeff_zero, X_def, X_def, monomial_mul_monomial,
    coeff_monomial]
  split_ifs with h1 h2
  · subst h2
    simp [map_add, Finsupp.degree_single] at h1
  · rfl
  · rfl

/-- The formal group law `G(X, Y) = (X_0 + Y_0, X_1 + Y_1 - X_0 Y_0)` over `ℤ_2`. -/
def wittLaw : MvFormalGroup ℤ_[2] 2 where
  toFun := wittLawFun
  truncTotal_two i := by
    rw [wittLawFun_eq]
    fin_cases i
    · rfl
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_sub, truncTotal_two_X_mul_X, sub_zero]
  assoc := by
    simp only [subst₂_wittLawFun]
    funext i
    fin_cases i <;> simp <;> ring

/-- `(a + b - (a + b)²)/2 = (a - a²)/2 + (b - b²)/2 - ab`. -/
theorem wittHalf_add (a b : ℤ_[2]) : wittHalf (a + b) = wittHalf a + wittHalf b - a * b :=
  wittHalf_eq (by linear_combination two_mul_wittHalf a + two_mul_wittHalf b)

/-- `(ab - (ab)²)/2 = a (b - b²)/2 + b² (a - a²)/2`. -/
theorem wittHalf_mul (a b : ℤ_[2]) :
    wittHalf (a * b) = a * wittHalf b + b ^ 2 * wittHalf a :=
  wittHalf_eq (by linear_combination a * two_mul_wittHalf b + b ^ 2 * two_mul_wittHalf a)

/-- `(1 - 1²)/2 = 0`. -/
theorem wittHalf_one : wittHalf 1 = 0 :=
  wittHalf_eq (by ring)

/-- The polynomials `ρ(a)(X) = (a X_0, a X_1 + ((a - a²)/2) X_0²)`. -/
def wittSmulPoly (a : ℤ_[2]) : Fin 2 → MvPolynomial (Fin 2) ℤ_[2] :=
  ![.C a * .X 0, .C a * .X 1 + .C (wittHalf a) * .X 0 ^ 2]

/-- `ρ(a)(X) = (a X_0, a X_1 + ((a - a²)/2) X_0²)` as power series. -/
def wittSmul (a : ℤ_[2]) : Fin 2 → MvPowerSeries (Fin 2) ℤ_[2] :=
  fun i ↦ (wittSmulPoly a i : MvPowerSeries (Fin 2) ℤ_[2])

/-- `ρ(a)(v) = (a v_0, a v_1 + ((a - a²)/2) v_0²)`. -/
theorem subst_wittSmul {τ : Type*} (a : ℤ_[2]) (v : Fin 2 → MvPowerSeries τ ℤ_[2])
    (i : Fin 2) :
    (wittSmul a i).subst v = ![C a * v 0, C a * v 1 + C (wittHalf a) * v 0 ^ 2] i := by
  simp only [wittSmul, subst_coe]
  fin_cases i <;> simp [wittSmulPoly, MvPowerSeries.algebraMap_apply]

/-- The components of `ρ(a)` as power series. -/
theorem wittSmul_eq (a : ℤ_[2]) :
    wittSmul a = ![C a * X 0, C a * X 1 + C (wittHalf a) * X 0 ^ 2] := by
  funext i
  rw [← subst_wittSmul a X i, subst_self]
  rfl

/-- The formal `ℤ_2`-module `(G, ρ)` over `ℤ_2`, `G` the Witt law of length two. -/
def wittModule : MvFormalAModule ℤ_[2] ℤ_[2] 2 where
  law := wittLaw
  comm := ⟨by
    show MvFormalGroup.subst₂ wittLawFun _ _ = wittLawFun
    rw [subst₂_wittLawFun, wittLawFun_eq]
    funext i
    fin_cases i <;> simp <;> ring⟩
  smul := wittSmul
  constantCoeff_smul a i := by
    rw [wittSmul_eq]
    fin_cases i <;> simp
  smul_map_add a := by
    have h2 : (2 : MvPowerSeries (Fin 2 × Fin 2) ℤ_[2]) * C (wittHalf a) = C a - C a ^ 2 := by
      rw [← map_ofNat C 2, ← map_mul, two_mul_wittHalf, map_sub, map_pow]
    funext i
    show (wittSmul a i).subst wittLawFun = MvFormalGroup.subst₂ wittLawFun _ _ i
    simp only [subst_wittSmul, subst₂_wittLawFun]
    rw [wittLawFun_eq]
    fin_cases i
    · simp; ring
    · simp; linear_combination (X (0, 0) * X (1, 0)) * h2
  smul_add a b := by
    funext i
    show wittSmul (a + b) i = MvFormalGroup.subst₂ wittLawFun _ _ i
    rw [subst₂_wittLawFun]
    simp only [wittSmul_eq, wittHalf_add]
    fin_cases i <;> simp <;> ring
  smul_mul a b := by
    funext i
    rw [subst_wittSmul]
    simp only [wittSmul_eq, wittHalf_mul]
    fin_cases i <;> simp <;> ring
  smul_one := by
    funext i
    simp only [wittSmul_eq, wittHalf_one]
    fin_cases i <;> simp
  coeff_smul a i j := by
    rw [wittSmul_eq]
    fin_cases i <;> fin_cases j <;> simp [coeff_X, coeff_X_pow, Finsupp.single_eq_single_iff]

/-- `a_0 = 1`. -/
theorem lubinTateLogCoeff_zero {A B K : Type*} [CommRing A] [Field K] [Algebra A K] [CommRing B]
    [Algebra A B] {h : ℕ} (π : A) (σ : B →ₐ[A] B) (D : Matrix (Fin h) (Fin h) B) :
    lubinTateLogCoeff K π σ D 0 = 1 :=
  rfl

/-- If `a_k = 0` for `k ≥ 2`, then `g(X) = a_0 X + a_1 X^q`. -/
theorem lubinTateLog_eq_of_coeff {A B K : Type*} [CommRing A] [Field K] [Algebra A K]
    [CommRing B] [Algebra A B] {h : ℕ} (π : A) {q : ℕ} (hq : 2 ≤ q) (σ : B →ₐ[A] B)
    (D : Matrix (Fin h) (Fin h) B) (hD : ∀ k, lubinTateLogCoeff K π σ D (k + 2) = 0)
    (i : Fin h) :
    lubinTateLog K π q σ D i = ∑ j, (C (lubinTateLogCoeff K π σ D 0 i j) * X j +
      C (lubinTateLogCoeff K π σ D 1 i j) * X j ^ q) := by
  ext n
  rw [map_sum]
  change (∑ l : Fin h, _) = _
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow]
  have hq1 : (1 : ℕ) ≠ q := by omega
  by_cases h1 : n = Finsupp.single j 1
  · subst h1
    rw [Finsupp.single_eq_same, Nat.log_one_right, pow_zero, if_pos rfl, if_pos rfl,
      if_neg fun h ↦ hq1 ((Finsupp.single_injective j) h)]
    ring
  by_cases h2 : n = Finsupp.single j q
  · subst h2
    have hl : Nat.log q q = 1 := by simpa using Nat.log_pow (b := q) (by omega) 1
    rw [Finsupp.single_eq_same, hl, pow_one, if_pos rfl,
      if_pos rfl, if_neg fun h ↦ hq1 ((Finsupp.single_injective j) h).symm]
    ring
  rw [if_neg h1, if_neg h2, mul_zero, mul_zero, add_zero]
  split_ifs with h
  · rcases hk : Nat.log q (n j) with _ | _ | k
    · rw [hk, pow_zero] at h
      exact absurd h h1
    · rw [hk, pow_one] at h
      exact absurd h h2
    · rw [hD k, Matrix.zero_apply]
  · rfl

/-- `1 ⊗ 1/2 ∈ ℤ_2 ⊗_{ℤ_2} ℚ_2`, the `π⁻¹` of the logarithm. -/
def wittU : ℤ_[2] ⊗[ℤ_[2]] ℚ_[2] :=
  (1 : ℤ_[2]) ⊗ₜ[ℤ_[2]] (algebraMap ℤ_[2] ℚ_[2] ((2 : ℕ) : ℤ_[2]))⁻¹

/-- `2 · (1 ⊗ 1/2) = 1`. -/
theorem two_mul_wittU : (2 : ℤ_[2] ⊗[ℤ_[2]] ℚ_[2]) * wittU = 1 := by
  have e : wittU = Algebra.TensorProduct.includeRight
      ((algebraMap ℤ_[2] ℚ_[2] ((2 : ℕ) : ℤ_[2]))⁻¹) := rfl
  rw [e, ← map_ofNat (Algebra.TensorProduct.includeRight (R := ℤ_[2]) (A := ℤ_[2])
    (B := ℚ_[2])) 2, ← map_mul, map_natCast, Nat.cast_ofNat, mul_inv_cancel₀ two_ne_zero,
    map_one]

/-- The coefficients `a_k` of `g(ℤ_2², η)` vanish for `k ≥ 2` (`D² = 0`). -/
theorem wittLogCoeff_add_two (k : ℕ) :
    lubinTateLogCoeff ℚ_[2] ((2 : ℕ) : ℤ_[2]) (padicSetting 2).σ
      (semilinearMatrix (Pi.basisFun ℤ_[2] (Fin 2)) wittShift) (k + 2) = 0 := by
  induction k with
  | zero =>
    rw [FormalAModule.GeneralizedLubinTateSanity.lubinTateLogCoeff_two]
    have hD : (semilinearMatrix (Pi.basisFun ℤ_[2] (Fin 2)) wittShift).map
          (· ⊗ₜ[ℤ_[2]] (1 : ℚ_[2])) * ((semilinearMatrix (Pi.basisFun ℤ_[2] (Fin 2)) wittShift).map
          (padicSetting 2).σ).map (· ⊗ₜ[ℤ_[2]] (1 : ℚ_[2])) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, semilinearMatrix_wittShift,
          padicSetting_two_σ]
    rw [hD, smul_zero]
  | succ k ih =>
    rw [lubinTateLogCoeff, ih, Matrix.map_zero _ (map_zero _), mul_zero, smul_zero]

/-- `g(ℤ_2², η)(X) = (X_0, X_1 + X_0²/2)`. -/
theorem wittLog_eq :
    lubinTateLog ℚ_[2] ((2 : ℕ) : ℤ_[2]) 2 (padicSetting 2).σ
      (semilinearMatrix (Pi.basisFun ℤ_[2] (Fin 2)) wittShift) =
        ![X 0, X 1 + C wittU * X 0 ^ 2] := by
  funext i
  rw [lubinTateLog_eq_of_coeff _ le_rfl _ _ wittLogCoeff_add_two, Fin.sum_univ_two,
    lubinTateLogCoeff_zero, FormalAModule.GeneralizedLubinTateSanity.lubinTateLogCoeff_one]
  fin_cases i <;> simp [Matrix.one_apply, semilinearMatrix_wittShift, wittU,
    ← Algebra.TensorProduct.one_def]
  ring

/-- `g(v) = (v_0, v_1 + v_0²/2)`. -/
theorem subst_wittLog {τ : Type*} (v : Fin 2 → MvPowerSeries τ (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2]))
    (i : Fin 2) :
    (![X 0, X 1 + C wittU * X 0 ^ 2] i :
      MvPowerSeries (Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])).subst v =
      ![v 0, v 1 + C wittU * v 0 ^ 2] i := by
  fin_cases i
  · exact FormalAModule.GeneralizedLubinTateSanity.subst_X' 0 v
  · have e : (X 1 + C wittU * X 0 ^ 2 : MvPowerSeries (Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])) =
        ((MvPolynomial.X 1 + MvPolynomial.C wittU * MvPolynomial.X 0 ^ 2 :
          MvPolynomial (Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])) : MvPowerSeries _ _) := by
      simp
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [e, subst_coe]
    simp [MvPowerSeries.algebraMap_apply]

/-- Instance: the generalized Lubin–Tate formal `ℤ_2`-module `G(M, η)` of (30.1.8) for
`B = A = ℤ_2`, `π = q = 2`, `σ = id`, `K = ℚ_2`, `M = ℤ_2²` with the standard basis and the shift
`η e_0 = e_1`, `η e_1 = 0` (`D² = 0`). Its logarithm is `g(X) = (X_0, X_1 + X_0²/2)`, so
`G(X, Y) = (X_0 + Y_0, X_1 + Y_1 - X_0 Y_0)` — the formal group of Witt vectors of length two
at `p = 2` (integral: `2 ∣ (X_0 + Y_0)² - X_0² - Y_0²`) — and
`ρ(a)(X) = (a X_0, a X_1 + ((a - a²)/2) X_0²)` (integral: `a² ≡ a mod 2`). -/
def wittLubinTate :
    GeneralizedLubinTate ℚ_[2] (padicSetting 2) (Pi.basisFun ℤ_[2] (Fin 2)) wittShift where
  toMvFormalAModule := wittModule
  log_law i := by
    have h2 :
        (2 : MvPowerSeries (Fin 2 × Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])) * C wittU = 1 := by
      rw [← map_ofNat C 2, ← map_mul, two_mul_wittU, map_one]
    have hl : wittModule.law.toFun = wittLawFun := rfl
    rw [wittLog_eq]
    simp only [subst_wittLog]
    rw [hl, wittLawFun_eq]
    fin_cases i
    · simp
    · simp; linear_combination (X (0, 0) * X (1, 0)) * h2
  log_smul a i := by
    have h2 : (2 : MvPowerSeries (Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])) * C wittU = 1 := by
      rw [← map_ofNat C 2, ← map_mul, two_mul_wittU, map_one]
    have hc : (2 : MvPowerSeries (Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])) *
        C (wittHalf a ⊗ₜ[ℤ_[2]] (1 : ℚ_[2])) =
          C (a ⊗ₜ[ℤ_[2]] (1 : ℚ_[2])) - C (a ⊗ₜ[ℤ_[2]] (1 : ℚ_[2])) ^ 2 := by
      have e := congrArg (Algebra.TensorProduct.includeLeftRingHom (R := ℤ_[2]) (B := ℚ_[2]))
        (two_mul_wittHalf a)
      rw [map_mul, map_sub, map_pow, map_ofNat] at e
      rw [← map_ofNat C 2, ← map_mul, ← map_pow, ← map_sub]
      exact congrArg C e
    have hs : wittModule.smul = wittSmul := rfl
    rw [wittLog_eq]
    simp only [subst_wittLog]
    rw [hs, wittSmul_eq]
    fin_cases i
    · simp [smul_eq_C_mul]
    · simp [smul_eq_C_mul]
      linear_combination
        (X 0 ^ 2) * (C wittU * hc - C (wittHalf a ⊗ₜ[ℤ_[2]] (1 : ℚ_[2])) * h2)

/-- Computation: the law of `wittLubinTate` is not additive: its second component is
`X_1 + Y_1 - X_0 Y_0`. -/
theorem wittLubinTate_law_one :
    wittLubinTate.law.toFun 1 = X (0, 1) + X (1, 1) - X (0, 0) * X (1, 0) := by
  show wittLawFun 1 = _
  rw [wittLawFun_eq]
  rfl

end HT.Witnesses.RingTheory.FormalGroup.FormalAModule.GeneralizedLubinTate
