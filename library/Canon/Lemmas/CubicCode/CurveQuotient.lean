import Canon.Lemmas.CubicCode.Curve
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AdjoinRoot

/-!
# The quotient of the cubic code on a finite torus

Let `L = 2 ^ r * m` with `m` odd and let `G` be a greatest common divisor of the charges of
`x ^ m - 1`, `y ^ m - 1`, `z ^ m - 1`. The charge map identifies the quotient of `F[x, y, z]` by
the two syndrome polynomials and by `x^L - 1`, `y^L - 1`, `z^L - 1`, where `F = ZMod 2`, with the
classes modulo `G ^ 2 ^ r` whose value at `t = 1` lies in `F`. Its dimension is
`2 * 2 ^ r * deg G - 1`.

## Main results

* `CubicCode.finrank_quotient_of_gcd`: the dimension of the quotient.
* `CubicCode.finrank_quotient_powerTwo`: it is `2 L - 1` for `L` a power of two.
-/

open MvPolynomial

namespace CubicCode

/-- The ideal of the relations `X i ^ L = 1`. -/
noncomputable def periodIdeal (L : ℕ) : Ideal (MvPolynomial (Fin 3) (ZMod 2)) :=
  Ideal.span (Set.range fun i : Fin 3 => X i ^ L - 1)

variable {K : Type*} [Field K] [Algebra (ZMod 2) K] {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
include hω

omit [Algebra (ZMod 2) K] in
/-- A power of two of `ω` is `ω` or `ω²`. -/
theorem omega_pow_two_pow (m : ℕ) : ω ^ 2 ^ m = ω ∨ ω ^ 2 ^ m = ω ^ 2 := by
  induction m with
  | zero => exact Or.inl (by simp)
  | succ m ih =>
    rw [pow_succ, pow_mul]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr rfl
    · exact Or.inl (by linear_combination ω * omega_cube hω)

/-- In a field with four elements every element is `a + b ω`. -/
theorem exists_eq_add_omega_mul (hK : Nat.card K = 4) (c : K) :
    ∃ a b : ZMod 2, c = algebraMap (ZMod 2) K a + ω * algebraMap (ZMod 2) K b := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have hinj : Function.Injective fun v : ZMod 2 × ZMod 2 =>
      algebraMap (ZMod 2) K v.1 + ω * algebraMap (ZMod 2) K v.2 := fun v v' h => by
    obtain ⟨h1, h2⟩ := eq_zero_of_add_omega_mul hω (a := v.1 - v'.1) (b := v.2 - v'.2) (by
      rw [map_sub, map_sub]
      linear_combination h)
    exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)
  obtain ⟨v, hv⟩ := ((Nat.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [hK]⟩).2 c
  exact ⟨v.1, v.2, hv.symm⟩

/-- The charge of a variable is `1` plus a multiple of `t - 1`. -/
theorem charge_X_sub_one (i : Fin 3) :
    charge ω (X i) - 1 =
      Polynomial.C (![ω, 1, ω ^ 2] i) * (Polynomial.X - Polynomial.C 1) := by
  have h2 := polynomial_two_eq_zero (K := K)
  have hC : (Polynomial.C ω) ^ 2 = Polynomial.C ω + 1 := by
    rw [← map_pow, omega_sq hω, map_add, map_one]
  fin_cases i
  · simp [charge_X_zero]
    linear_combination hC + Polynomial.C ω * h2
  · simp [charge_X_one]
  · simp [charge_X_two]
    linear_combination hC + Polynomial.C ω * h2

/-- The charge of a polynomial has at `t = 1` its value at the site `1, 1, 1`. -/
theorem eval_charge_one (e : MvPolynomial (Fin 3) (ZMod 2)) :
    (charge ω e).eval 1 = algebraMap (ZMod 2) K (eval 1 e) := by
  have hv : ∀ i, (charge ω (X i)).eval 1 = 1 := fun i => by
    rw [← sub_add_cancel (charge ω (X i)) 1, charge_X_sub_one hω]
    simp
  induction e using MvPolynomial.induction_on with
  | C c => simp [← algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hv]

/-- Every multiple of `t - 1` is the charge of a polynomial. -/
theorem exists_charge_eq_mul (hK : Nat.card K = 4) (s : Polynomial K) :
    ∃ e, charge ω e = (Polynomial.X - Polynomial.C 1) * s := by
  induction s using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨e, h⟩ := hp
    obtain ⟨e', h'⟩ := hq
    exact ⟨e + e', by rw [map_add, h, h', mul_add]⟩
  | monomial n c =>
    obtain ⟨a, b, rfl⟩ := exists_eq_add_omega_mul hω hK c
    refine ⟨X 1 ^ n * (C a * (X 1 - 1) + C b * (X 0 - 1)), ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, map_sub, map_sub, map_one, charge_X_sub_one hω,
      charge_X_sub_one hω, map_pow, charge_X_one, ← algebraMap_eq, AlgHom.commutes,
      AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_add, map_mul, Matrix.cons_val, map_one]
    ring

omit hω in
/-- The charge of `X i ^ L - 1` for `L = 2 ^ r * m` is the `2 ^ r`-th power of that for `m`. -/
theorem charge_X_pow_mul_sub_one (r m : ℕ) (i : Fin 3) :
    charge ω (X i ^ (2 ^ r * m) - 1) = (charge ω (X i) ^ m - 1) ^ 2 ^ r := by
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  rw [map_sub, map_pow, map_one, sub_pow_char_pow, one_pow, ← pow_mul, mul_comm]

variable (r m : ℕ) (hm : Odd m) {G : Polynomial K}
  (hdvd : ∀ i, G ∣ charge ω (X i) ^ m - 1)
  (hcomb : ∃ a : Fin 3 → Polynomial K, ∑ i, a i * (charge ω (X i) ^ m - 1) = G)
include hm hdvd hcomb

omit hdvd hm in
/-- A greatest common divisor of the three charges vanishes at `t = 1`. -/
theorem eval_gcd_one : G.eval 1 = 0 := by
  obtain ⟨a, rfl⟩ := hcomb
  simp [Polynomial.eval_finsetSum, eval_charge_one hω]

/-- Every multiple of `G ^ 2 ^ r` is the charge of an element of the ideal of periods. -/
theorem exists_mem_periodIdeal_charge_eq (hK : Nat.card K = 4) (s : Polynomial K) :
    ∃ e ∈ periodIdeal (2 ^ r * m), charge ω e = G ^ 2 ^ r * s := by
  have h2 := polynomial_two_eq_zero (K := K)
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hmem : ∀ i : Fin 3, (X i : MvPolynomial (Fin 3) (ZMod 2)) ^ (2 ^ r * m) - 1 ∈
      periodIdeal (2 ^ r * m) := fun i => Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨a, ha⟩ := hcomb
  have hstep : ∀ s', ∃ e ∈ periodIdeal (2 ^ r * m),
      charge ω e = G ^ 2 ^ r * ((Polynomial.X - Polynomial.C 1) * s') := fun s' => by
    choose e he using fun i => exists_charge_eq_mul hω hK (a i ^ 2 ^ r * s')
    refine ⟨∑ i, e i * (X i ^ (2 ^ r * m) - 1),
      sum_mem fun i _ => Ideal.mul_mem_left _ _ (hmem i), ?_⟩
    rw [map_sum, ← ha, sum_pow_char_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, he, charge_X_pow_mul_sub_one, mul_pow]
    ring
  choose u hu using hdvd
  have hX : (Polynomial.X - Polynomial.C (1 : K)) ∣ G :=
    Polynomial.dvd_iff_isRoot.2 (eval_gcd_one hω m ⟨a, ha⟩)
  obtain ⟨G', hG'⟩ := hX
  have hval : ∀ i, G'.eval 1 * (u i).eval 1 = ![ω, 1, ω ^ 2] i := fun i => by
    have hmK : (m : K) = 1 := by
      obtain ⟨j, rfl⟩ := hm
      simp [two_eq_zero (K := K)]
    have hX0 : Polynomial.X - Polynomial.C (1 : K) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    have hfac : G' * u i = Polynomial.C (![ω, 1, ω ^ 2] i) *
        ∑ j ∈ Finset.range m, charge ω (X i) ^ j := by
      refine mul_left_cancel₀ hX0 ?_
      rw [← mul_assoc, ← hG', ← hu i, ← geom_sum_mul, charge_X_sub_one hω]
      ring
    have := congrArg (Polynomial.eval 1) hfac
    simpa [Polynomial.eval_finsetSum, eval_charge_one hω, hmK] using this
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, ![ω, 1, ω ^ 2] j ^ 2 ^ r = ω := by
    rcases omega_pow_two_pow hω r with h | h
    · exact ⟨0, by simpa using h⟩
    · refine ⟨2, ?_⟩
      show (ω ^ 2) ^ 2 ^ r = ω
      rw [← pow_mul, mul_comm, pow_mul, h]
      linear_combination ω * omega_cube hω
  obtain ⟨x, y, hxy⟩ := exists_eq_add_omega_mul hω hK (G'.eval 1 ^ 2 ^ r * s.eval 1)
  have hroot : (s - (Polynomial.C (algebraMap (ZMod 2) K x) * u 1 ^ 2 ^ r +
      Polynomial.C (algebraMap (ZMod 2) K y) * u j ^ 2 ^ r)).eval 1 = 0 := by
    have h1 : G'.eval 1 * (u 1).eval 1 = 1 := by simpa using hval 1
    have hne : G'.eval 1 ≠ 0 := left_ne_zero_of_mul_eq_one h1
    refine mul_left_cancel₀ (pow_ne_zero (2 ^ r) hne) ?_
    rw [mul_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_pow, mul_sub, hxy, mul_add, mul_left_comm, ← mul_pow, h1, one_pow,
      mul_left_comm, ← mul_pow, hval j, hj]
    ring
  obtain ⟨s', hs'⟩ := Polynomial.dvd_iff_isRoot.2 hroot
  obtain ⟨e, he, hce⟩ := hstep s'
  refine ⟨C x * (X 1 ^ (2 ^ r * m) - 1) + C y * (X j ^ (2 ^ r * m) - 1) + e,
    add_mem (add_mem (Ideal.mul_mem_left _ _ (hmem 1)) (Ideal.mul_mem_left _ _ (hmem j))) he, ?_⟩
  rw [map_add, map_add, map_mul, map_mul, charge_X_pow_mul_sub_one,
    charge_X_pow_mul_sub_one, hu, hu, hce, ← hs', ← algebraMap_eq, AlgHom.commutes,
    AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply]
  ring

/-- The quotient by the syndrome polynomials and the relations `X i ^ L = 1`, `L = 2 ^ r * m`, has
dimension `2 * (2 ^ r * deg G) - 1`. -/
theorem finrank_quotient_of_gcd (hK : Nat.card K = 4) (hG : G ≠ 0) :
    Module.finrank (ZMod 2)
      (MvPolynomial (Fin 3) (ZMod 2) ⧸ (syndromeIdeal ⊔ periodIdeal (2 ^ r * m))) =
        2 * (2 ^ r * G.natDegree) - 1 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have hdim : Module.finrank (ZMod 2) K = 2 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [hK, Nat.card_zmod, show (4 : ℕ) = 2 ^ 2 from rfl] at h
    exact (Nat.pow_right_injective le_rfl h).symm
  let P : Ideal (Polynomial K) := Ideal.span {G ^ 2 ^ r}
  let ψ : MvPolynomial (Fin 3) (ZMod 2) →ₐ[ZMod 2] Polynomial K ⧸ P :=
    (Ideal.Quotient.mkₐ (ZMod 2) P).comp (charge ω)
  have hker : LinearMap.ker ψ.toLinearMap =
      (syndromeIdeal ⊔ periodIdeal (2 ^ r * m)).restrictScalars (ZMod 2) := by
    ext e
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem]
    show Ideal.Quotient.mk P (charge ω e) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨e', he', h'⟩ := exists_mem_periodIdeal_charge_eq hω r m hm hdvd hcomb hK s
      have hd : e - e' ∈ syndromeIdeal :=
        (charge_eq_zero_iff hω).1 (by rw [map_sub, hs, h', sub_self])
      simpa using Submodule.add_mem_sup hd he'
    · intro he
      have hle : syndromeIdeal ⊔ periodIdeal (2 ^ r * m) ≤ P.comap (charge ω) := by
        refine sup_le (fun x hx => ?_) (Ideal.span_le.2 ?_)
        · rw [Ideal.mem_comap, charge_eq_zero_of_mem hω hx]
          exact zero_mem _
        · rintro _ ⟨i, rfl⟩
          rw [SetLike.mem_coe, Ideal.mem_comap, charge_X_pow_mul_sub_one,
            Ideal.mem_span_singleton]
          exact pow_dvd_pow_of_dvd (hdvd i) _
      exact Ideal.mem_span_singleton.1 (hle he)
  have hPG : ∀ f ∈ P, Polynomial.aeval (1 : K) f = 0 := fun f hf => by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 hf
    simp [eval_gcd_one hω m hcomb]
  let evK : Polynomial K ⧸ P →ₐ[K] K := Ideal.Quotient.liftₐ P (Polynomial.aeval 1) hPG
  let ev : Polynomial K ⧸ P →ₗ[ZMod 2] K := evK.toLinearMap.restrictScalars (ZMod 2)
  let R : Submodule (ZMod 2) K := LinearMap.range (Algebra.linearMap (ZMod 2) K)
  have hrange : LinearMap.range ψ.toLinearMap = R.comap ev := by
    refine le_antisymm ?_ fun q hq => ?_
    · rintro _ ⟨e, rfl⟩
      exact ⟨eval 1 e, (eval_charge_one hω e).symm⟩
    · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨c, hc⟩ := hq
      have hroot : (f - Polynomial.C (algebraMap (ZMod 2) K c)).eval 1 = 0 := by
        rw [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
        exact hc.symm
      obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.2 hroot
      obtain ⟨e, he⟩ := exists_charge_eq_mul hω hK s
      refine ⟨C c + e, congrArg (Ideal.Quotient.mk P) ?_⟩
      show charge ω (C c + e) = f
      rw [map_add, ← algebraMap_eq, AlgHom.commutes, he, Polynomial.algebraMap_apply, ← hs]
      ring
  have hfin : Module.finrank (ZMod 2) (Polynomial K ⧸ P) = 2 * (2 ^ r * G.natDegree) := by
    rw [← Module.finrank_mul_finrank (ZMod 2) K (Polynomial K ⧸ P), hdim,
      finrank_quotient_span_eq_natDegree, Polynomial.natDegree_pow]
  have : Module.Finite K (Polynomial K ⧸ P) :=
    (AdjoinRoot.powerBasis (pow_ne_zero _ hG)).finite
  have : Module.Finite (ZMod 2) (Polynomial K ⧸ P) := Module.Finite.trans K _
  have hev : Function.Surjective ev := fun c =>
    ⟨Ideal.Quotient.mk P (Polynomial.C c), Polynomial.aeval_C (1 : K) c⟩
  have hcomap : Module.finrank (ZMod 2) (R.comap ev) + 1 = 2 * (2 ^ r * G.natDegree) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.2 hev, finrank_top, hdim, hfin] at h1
    let g : R.comap ev →ₗ[ZMod 2] R := ev.restrict fun _ hx => hx
    have hgs : Function.Surjective g := fun c => by
      obtain ⟨q, hq⟩ := hev c
      exact ⟨⟨q, by show ev q ∈ R; rw [hq]; exact c.2⟩, Subtype.ext hq⟩
    have h2 := LinearMap.finrank_range_add_finrank_ker g
    have hkg : Module.finrank (ZMod 2) (LinearMap.ker g) =
        Module.finrank (ZMod 2) (LinearMap.ker ev) := by
      have hle : LinearMap.ker ev ≤ R.comap ev := fun x hx => by
        show ev x ∈ R
        rw [LinearMap.mem_ker.1 hx]
        exact zero_mem _
      rw [show LinearMap.ker g = (LinearMap.ker ev).comap (R.comap ev).subtype from
        Submodule.ext fun x => Subtype.ext_iff]
      exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
    have hR : Module.finrank (ZMod 2) R = 1 := by
      rw [LinearMap.finrank_range_of_inj (algebraMap (ZMod 2) K).injective, Module.finrank_self]
    rw [LinearMap.range_eq_top.2 hgs, finrank_top, hR, hkg] at h2
    omega
  rw [← (Submodule.Quotient.restrictScalarsEquiv (ZMod 2)
    (syndromeIdeal ⊔ periodIdeal (2 ^ r * m))).finrank_eq,
    (Submodule.quotEquivOfEq _ _ hker.symm).finrank_eq,
    (LinearMap.quotKerEquivRange _).finrank_eq, hrange]
  omega

omit [Field K] [Algebra (ZMod 2) K] hω hm hdvd hcomb in
/-- For `L = 2 ^ r` the quotient of `(ZMod 2)[x, y, z]` by the syndrome polynomials and the
relations `X i ^ L = 1` has dimension `2 L - 1`. -/
theorem finrank_quotient_powerTwo :
    Module.finrank (ZMod 2)
      (MvPolynomial (Fin 3) (ZMod 2) ⧸ (syndromeIdeal ⊔ periodIdeal (2 ^ r))) =
        2 * 2 ^ r - 1 := by
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hK : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 two_ne_zero]
    norm_num
  obtain ⟨ω, hω⟩ := exists_cubeRoot (K := GaloisField 2 2) (by rw [Fintype.card_eq_nat_card, hK])
  have h := finrank_quotient_of_gcd hω r 1 odd_one
    (G := Polynomial.X - Polynomial.C 1)
    (fun i => ⟨Polynomial.C (![ω, 1, ω ^ 2] i), by rw [pow_one, charge_X_sub_one hω, mul_comm]⟩)
    ⟨![0, 1, 0], by simp [Fin.sum_univ_three, charge_X_one]⟩ hK (Polynomial.X_sub_C_ne_zero 1)
  rwa [Polynomial.natDegree_X_sub_C, mul_one] at h

end CubicCode
