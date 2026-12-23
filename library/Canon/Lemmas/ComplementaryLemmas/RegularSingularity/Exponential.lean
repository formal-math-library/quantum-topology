import Canon.Lemmas.ComplementaryLemmas.RegularSingularity.Plane
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.Submodule

/-!
# The `D`-module of `exp x` on the line without the origin

* `exponential`: the quotient `D/D(∂ - 1)`.
* `exists_lmul_smul_exponentialOne`, `eq_zero_of_lmul_smul_exponentialOne`: it is free of rank one
  over the functions.
-/

noncomputable section

open CategoryTheory LaurentPolynomial

namespace ComplementaryLemmas.RegularSingularity

open Algebra ComplementaryLemmas.DirectImage

/-- The derivation `∂` of the Laurent polynomials. -/
def laurentDerivative : Derivation ℚ ℚ[T;T⁻¹] ℚ[T;T⁻¹] :=
  .mk' ((AddMonoidAlgebra.coeffLinearEquiv ℚ).symm.toLinearMap ∘ₗ
      Finsupp.lsum ℚ (fun n : ℤ => (n : ℚ) • Finsupp.lsingle (n - 1)) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap) fun p q => by
    have h (n : ℤ) (a : ℚ) : ((AddMonoidAlgebra.coeffLinearEquiv ℚ).symm.toLinearMap ∘ₗ
        Finsupp.lsum ℚ (fun n : ℤ => (n : ℚ) • Finsupp.lsingle (n - 1)) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap) (C a * T n) =
          C (n * a) * T (n - 1) := by
      rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
      ext m
      simp [-single_eq_C_mul_T]
    induction p using LaurentPolynomial.induction_on' with
    | add p p' hp hp' =>
      rw [add_mul, map_add, hp, hp', map_add, smul_add, add_smul]
      abel
    | C_mul_T m a =>
      induction q using LaurentPolynomial.induction_on' with
      | add q q' hq hq' =>
        rw [mul_add, map_add, hq, hq', map_add, smul_add, add_smul]
        abel
      | C_mul_T n b =>
        rw [mul_mul_mul_comm, ← map_mul, ← T_add, h, h, h]
        simp only [smul_eq_mul, map_mul, T_add, T_sub, Int.cast_add, map_add]
        ring

theorem laurentDerivative_T (n : ℤ) : laurentDerivative (T n) = C (n : ℚ) * T (n - 1) := by
  change ((AddMonoidAlgebra.coeffLinearEquiv ℚ).symm.toLinearMap ∘ₗ
    Finsupp.lsum ℚ (fun n : ℤ => (n : ℚ) • Finsupp.lsingle (n - 1)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap) (.single n 1) = _
  rw [← single_eq_C_mul_T]
  ext m
  simp [-single_eq_C_mul_T]

theorem laurentDerivative_T_one : laurentDerivative (T 1) = 1 := by
  rw [laurentDerivative_T, sub_self, T_zero, mul_one, Int.cast_one, map_one]

/-- A derivation that kills `x` is zero. -/
theorem derivation_eq_zero {θ : Derivation ℚ ℚ[T;T⁻¹] ℚ[T;T⁻¹]} (h : θ (T 1) = 0) : θ = 0 := by
  have h' : θ (T (-1)) = 0 := by
    have h1 : θ (T 1 * T (-1)) = 0 := by rw [← T_add, add_neg_cancel, T_zero, θ.map_one_eq_zero]
    rw [θ.leibniz, h, smul_zero, add_zero, smul_eq_mul] at h1
    exact (isUnit_T 1).mul_right_eq_zero.1 h1
  refine Derivation.ext fun p => ?_
  induction p using LaurentPolynomial.induction_on with
  | h_C a => exact θ.map_algebraMap a
  | h_add hp hq => rw [map_add, hp, hq, map_add]
  | h_C_mul_T n a hn =>
    rw [T_add, ← mul_assoc, θ.leibniz, h, hn]
    simp
  | h_C_mul_T_Z n a hn =>
    rw [sub_eq_add_neg, T_add, ← mul_assoc, θ.leibniz, h', hn]
    simp

/-- The first terms of the series of `exp (x - 1)`. -/
def expTerms (n : ℕ) : ℚ[T;T⁻¹] := ∑ i ∈ Finset.range (n + 1), C (i.factorial : ℚ)⁻¹ * (T 1 - 1) ^ i

theorem laurentDerivative_expTerms (n : ℕ) :
    laurentDerivative (expTerms n) - expTerms n = (T 1 - 1) ^ n * -C (n.factorial : ℚ)⁻¹ := by
  induction n with
  | zero => simp [expTerms]
  | succ n ih =>
    have h : expTerms (n + 1) = expTerms n + C ((n + 1).factorial : ℚ)⁻¹ * (T 1 - 1) ^ (n + 1) :=
      Finset.sum_range_succ _ _
    have h1 : laurentDerivative (C ((n + 1).factorial : ℚ)⁻¹ * (T 1 - 1) ^ (n + 1)) =
        C (n.factorial : ℚ)⁻¹ * (T 1 - 1) ^ n := by
      have h2 : ((n + 1).factorial : ℚ)⁻¹ * (n + 1 : ℕ) = (n.factorial : ℚ)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, inv_mul_cancel_right₀]
        exact_mod_cast n.succ_ne_zero
      rw [← smul_eq_C_mul, Derivation.map_smul, Derivation.leibniz_pow, map_sub,
        laurentDerivative_T_one, Derivation.map_one_eq_zero, sub_zero, smul_eq_mul, mul_one,
        Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, h2, smul_eq_C_mul]
    rw [h, map_add, h1]
    linear_combination ih

/-- A differential operator of order less than `n` takes `I ^ (m + n)` to `I ^ m`. -/
theorem pow_dvd_apply {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (y : A) (n : ℕ) :
    ∀ P ∈ diffOpOrderLT (AlgHom.id k A) n, ∀ (m : ℕ) (a : A), y ^ m ∣ P (y ^ (m + n) * a) := by
  induction n with
  | zero =>
    intro P hP m a
    rw [diffOpOrderLT_zero, Submodule.mem_bot] at hP
    rw [hP]
    exact dvd_zero _
  | succ n ih =>
    intro P hP m
    induction m with
    | zero => intro a; rw [pow_zero]; exact one_dvd _
    | succ m ihm =>
      intro a
      have h := ih _ ((mem_diffOpOrderLT_succ _ _ _).1 hP y) (m + 1) a
      have h1 : P (y ^ (m + 1 + (n + 1)) * a) = y * P (y ^ (m + (n + 1)) * a) +
          diffOpCommutator (AlgHom.id k A) P y (y ^ (m + 1 + n) * a) := by
        rw [diffOpCommutator, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, AlgHom.id_apply, ← mul_assoc,
          ← pow_succ', show m + 1 + (n + 1) = m + 1 + n + 1 by omega,
          show m + (n + 1) = m + 1 + n by omega, add_sub_cancel]
      rw [h1]
      exact dvd_add (pow_succ' y m ▸ mul_dvd_mul_left y (ihm a)) h

theorem isCoprime_expTerms (n m : ℕ) : IsCoprime ((T 1 - 1 : ℚ[T;T⁻¹]) ^ m) (expTerms n) := by
  refine IsCoprime.pow_left ?_
  have h : T 1 - 1 ∣ expTerms n - 1 := by
    rw [expTerms, Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, inv_one, map_one,
      pow_zero, mul_one, add_sub_cancel_right]
    exact Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (dvd_pow_self _ i.succ_ne_zero) _
  obtain ⟨c, hc⟩ := h
  exact ⟨-c, 1, by linear_combination hc⟩

/-- The `D`-module of `exp x` on the line without the origin. -/
def exponential : ModuleCat.{0} (diffOp ℚ ℚ[T;T⁻¹]) :=
  .of _ (diffOp ℚ ℚ[T;T⁻¹] ⧸ @Submodule.span (diffOp ℚ ℚ[T;T⁻¹])
    (diffOp ℚ ℚ[T;T⁻¹]) Ring.toSemiring _ Semiring.toModule
    {⟨derEnd laurentDerivative, derEnd_mem_diffOp _⟩ - 1})

/-- The function `exp x` in its `D`-module. -/
def exponentialOne : exponential := Submodule.Quotient.mk 1

theorem exists_smul_exponentialOne (m : exponential) :
    ∃ P : diffOp ℚ ℚ[T;T⁻¹], P • exponentialOne = m := by
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  exact ⟨P, congrArg Submodule.Quotient.mk (mul_one P)⟩

/-- The derivative of `exp x` is `exp x`. -/
theorem laurentDerivative_smul_exponentialOne :
    (⟨derEnd laurentDerivative, derEnd_mem_diffOp _⟩ : diffOp ℚ ℚ[T;T⁻¹]) • exponentialOne =
      exponentialOne := by
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ?_)
  exact congrArg (· - 1) (mul_one _)

/-- Every element of the `D`-module of `exp x` is a multiple of `exp x` by a function. -/
theorem exists_lmul_smul_exponentialOne (m : exponential) :
    ∃ a, (⟨lmul ℚ _ a, lmul_mem_diffOp a⟩ : diffOp ℚ ℚ[T;T⁻¹]) • exponentialOne = m := by
  obtain ⟨P, rfl⟩ := exists_smul_exponentialOne m
  obtain ⟨a, ha⟩ := exists_lmul_smul_eq (ι := Unit) (d := fun _ => laurentDerivative)
    (x := fun _ => T 1) (fun _ _ => by rw [laurentDerivative_T_one, if_pos rfl])
    (fun θ hθ => derivation_eq_zero (hθ ())) (e := exponentialOne)
    (fun _ => ⟨1, laurentDerivative_smul_exponentialOne.trans (by
      rw [show (⟨lmul ℚ _ 1, lmul_mem_diffOp 1⟩ : diffOp ℚ ℚ[T;T⁻¹]) = 1 from
        Subtype.ext (map_one _), one_smul])⟩) P
  exact ⟨a, ha.symm⟩

/-- A function that kills `exp x` is zero. -/
theorem eq_zero_of_lmul_smul_exponentialOne {a : ℚ[T;T⁻¹]}
    (h : (⟨lmul ℚ _ a, lmul_mem_diffOp a⟩ : diffOp ℚ ℚ[T;T⁻¹]) • exponentialOne = 0) :
    a = 0 := by
  obtain ⟨Q, hQ⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 h)
  have hQ' (f : ℚ[T;T⁻¹]) : Q.1 (laurentDerivative f - f) = a * f :=
    congrArg (fun P : diffOp ℚ ℚ[T;T⁻¹] => P.1 f) hQ
  obtain ⟨n, hn⟩ := exists_mem_diffOpOrderLT Q.2
  have h1 (m : ℕ) : (T 1 - 1) ^ m ∣ a := by
    refine (isCoprime_expTerms (m + n) m).dvd_of_dvd_mul_right ?_
    rw [← hQ', laurentDerivative_expTerms]
    exact pow_dvd_apply _ n _ hn m _
  have : IsNoetherianRing ℚ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℚ)) _ inferInstance
  have h2 : a ∈ ⨅ m : ℕ, Ideal.span {(T 1 - 1 : ℚ[T;T⁻¹])} ^ m := by
    refine (Submodule.mem_iInf _).2 fun m => ?_
    rw [Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.2 (h1 m)
  rwa [Ideal.iInf_pow_eq_bot_of_isDomain _ fun h3 => ?_] at h2
  have h4 := (Ideal.span_singleton_eq_top.1 h3).map (eval₂ (RingHom.id ℚ) 1)
  simp at h4

end ComplementaryLemmas.RegularSingularity
