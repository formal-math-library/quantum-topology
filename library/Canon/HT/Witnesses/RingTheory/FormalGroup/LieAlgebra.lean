import Canon.RingTheory.FormalGroup.LieAlgebra
import Canon.RingTheory.FormalGroup.LieAlgebra.Sanity

noncomputable section

open MvPowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HT.Witnesses.RingTheory.FormalGroup.LieAlgebra

open MvFormalGroup MvFormalGroup.CovariantBialgebra

/-- `coeff_{XⁱYʲ} (X + Y)ᴺ = C(N, i)` if `i + j = N`, and `0` otherwise. -/
theorem coeff_X_add_X_pow (i j N : ℕ) :
    coeff (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) i + Finsupp.single (1, 0) j)
      ((X (0, 0) + X (1, 0) : MvPowerSeries (Fin 2 × Fin 1) ℤ) ^ N) =
      if i + j = N then (N.choose i : ℤ) else 0 := by
  have key (x y : ℕ) : Finsupp.single ((0 : Fin 2), (0 : Fin 1)) i + Finsupp.single (1, 0) j =
      Finsupp.single (0, 0) x + Finsupp.single (1, 0) y ↔ i = x ∧ j = y := by
    refine ⟨fun h ↦ ⟨by simpa using congrArg (· (0, 0)) h, by simpa using congrArg (· (1, 0)) h⟩,
      fun h ↦ by rw [h.1, h.2]⟩
  rw [add_pow, map_sum]
  simp_rw [X_pow_eq, monomial_mul_monomial, mul_one, mul_comm _ (Nat.cast _), ← nsmul_eq_mul,
    map_nsmul, coeff_monomial, key]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [Ne.symm hx]) (fun hi ↦ by simp at hi)]
    simp
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [if_neg, smul_zero]
    rintro ⟨rfl, rfl⟩
    exact h (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)))

/-- The element `a Z_k` of `U(Ĝ_a)`. -/
def dpSingle (k : ℕ) (a : ℤ) : (additive ℤ 1).CovariantBialgebra :=
  Finsupp.single (Finsupp.single 0 k) a

/-- The divided power product of `U(Ĝ_a)`, `(a Z_i) (b Z_j) = a b C(i + j, i) Z_{i+j}`. -/
theorem dpSingle_mul_dpSingle (i j : ℕ) (a b : ℤ) :
    dpSingle i a * dpSingle j b = dpSingle (i + j) (a * b * ((i + j).choose i : ℤ)) := by
  have hm : (Finsupp.equivFunOnFinite.symm fun p : Fin 2 × Fin 1 ↦
      ![Finsupp.single (0 : Fin 1) i, Finsupp.single 0 j] p.1 p.2) =
      Finsupp.single (0, 0) i + Finsupp.single (1, 0) j := by
    ext ⟨x, y⟩
    fin_cases x <;> fin_cases y <;> simp
  show (Finsupp.sum (Finsupp.single (Finsupp.single (0 : Fin 1) i) a) fun d a' ↦
      Finsupp.sum (Finsupp.single (Finsupp.single (0 : Fin 1) j) b) fun e b' ↦
        ((a' * b') • coeffSubstDual (additive ℤ 1).toFun _
          (Finsupp.equivFunOnFinite.symm fun p ↦ ![d, e] p.1 p.2) : (Fin 1 →₀ ℕ) →₀ ℤ)) =
    Finsupp.single (Finsupp.single 0 (i + j)) (a * b * ((i + j).choose i : ℤ))
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum]), Finsupp.sum_single_index (by simp), hm]
  ext k
  obtain ⟨N, rfl⟩ : ∃ N, Finsupp.single 0 N = k :=
    ⟨k 0, Finsupp.ext fun x ↦ by rw [Subsingleton.elim x 0, Finsupp.single_eq_same]⟩
  rw [Finsupp.smul_apply, coeffSubstDual, Finsupp.ofSupportFinite_coe,
    Finsupp.prod_single_index (h := fun i e ↦ (additive ℤ 1).toFun i ^ e) (pow_zero _)]
  erw [coeff_X_add_X_pow]
  simp only [Finsupp.single_apply]
  by_cases h : i + j = N
  · subst h
    simp
  · rw [if_neg h, if_neg fun h' ↦ h (by simpa using congrArg (· 0) h'), smul_zero]

/-- A double `Finsupp.sum` bilinear in its coefficients is additive in the second. -/
theorem sum_sum_add_right {ι κ : Type*} (c : ι → ι → κ →₀ ℤ)
    (u v w : ι →₀ ℤ) : (u.sum fun d a ↦ (v + w).sum fun e b ↦ (a * b) • c d e) =
      (u.sum fun d a ↦ v.sum fun e b ↦ (a * b) • c d e) +
        u.sum fun d a ↦ w.sum fun e b ↦ (a * b) • c d e := by
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun d _ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp)
    fun _ _ _ ↦ by rw [mul_add, add_smul]

/-- A double `Finsupp.sum` bilinear in its coefficients is additive in the first. -/
theorem sum_sum_add_left {ι κ : Type*} (c : ι → ι → κ →₀ ℤ)
    (u v w : ι →₀ ℤ) : ((u + v).sum fun d a ↦ w.sum fun e b ↦ (a * b) • c d e) =
      (u.sum fun d a ↦ w.sum fun e b ↦ (a * b) • c d e) +
        v.sum fun d a ↦ w.sum fun e b ↦ (a * b) • c d e := by
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ ?_
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun _ _ ↦ by rw [add_mul, add_smul]

/-- `u (v + w) = u v + u w` in `U(Ĝ_a)`. -/
theorem mul_add' (u v w : (additive ℤ 1).CovariantBialgebra) : u * (v + w) = u * v + u * w :=
  sum_sum_add_right _ u v w

/-- `(u + v) w = u w + v w` in `U(Ĝ_a)`. -/
theorem add_mul' (u v w : (additive ℤ 1).CovariantBialgebra) : (u + v) * w = u * w + v * w :=
  sum_sum_add_left _ u v w

/-- The linear map `ℤ[x] → U(Ĝ_a)`, `xᵏ ↦ k! Z_k`. -/
def dpMap : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) (Polynomial ℤ) (additive ℤ 1).CovariantBialgebra _ _
    Polynomial.module CovariantBialgebra.instModule :=
  Polynomial.lsum fun k ↦ LinearMap.toSpanSingleton ℤ _ (dpSingle k k.factorial)

/-- `dpMap (a xᵏ) = a k! Z_k`. -/
theorem dpMap_monomial (k : ℕ) (a : ℤ) :
    dpMap (Polynomial.monomial k a) = dpSingle k (a * k.factorial) := by
  rw [dpMap, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (zero_smul ℤ _)]
  exact Finsupp.smul_single _ _ _

/-- `dpMap` is multiplicative. -/
theorem dpMap_mul (p q : Polynomial ℤ) : dpMap (p * q) = dpMap p * dpMap q := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => rw [add_mul, map_add, map_add, hp, hp', add_mul']
  | monomial n a =>
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' => rw [mul_add, map_add, map_add, hq, hq', mul_add']
    | monomial m b =>
      rw [Polynomial.monomial_mul_monomial, dpMap_monomial, dpMap_monomial, dpMap_monomial,
        dpSingle_mul_dpSingle, ← Nat.add_choose_mul_factorial_mul_factorial n m,
        Nat.choose_symm_add]
      push_cast
      ring_nf

/-- The induced homomorphism `φ : UL(Ĝ_a) → U(Ĝ_a)` of (36.2.4) for the one-dimensional additive
formal group law `Ĝ_a(X, Y) = X + Y` over `ℤ`, its Lie algebra the abelian Lie algebra `ℤ` with
basis `1`: `UL = ℤ[x]` and `φ(xᵏ) = Z₁ᵏ = k! Z_k` into the divided power algebra `U(Ĝ_a)`.
See more: Hazewinkel, Formal Groups and Applications, (36.2.4)-(36.2.5), p. 483.
Catalogue: ht-con-induced-homomorphism-from-the-universal-enveloping-algebra-o. -/
def phiGa :
    CovariantBialgebra.EnvelopingHom (additive ℤ 1) ℤ (Module.Basis.singleton (Fin 1) ℤ) where
  toLinearMap := dpMap ∘ₗ
    (UniversalEnvelopingAlgebra.lift ℤ (UniversalEnvelopingAlgebra.polyLieHom ℤ)).toLinearMap
  map_one' := by
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, ← Polynomial.monomial_zero_one,
      dpMap_monomial, Nat.factorial_zero, Nat.cast_one, mul_one]
    show Finsupp.single (Finsupp.single 0 0) 1 = Finsupp.single 0 1
    rw [Finsupp.single_zero]
  map_mul' u v := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    exact dpMap_mul _ _
  map_ι' x := by
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.polyLieHom_apply, ← pow_one (Polynomial.X : Polynomial ℤ),
      Polynomial.smul_X_eq_monomial, dpMap_monomial,
      ofLieAlgebra, Fintype.linearCombination_apply, Fin.sum_univ_one]
    simp only [Module.Basis.equivFun_apply, Module.Basis.singleton_repr, Nat.factorial_one,
      Nat.cast_one, mul_one]
    exact (Finsupp.smul_single_one _ x).symm

/-- Sanity of the witness: `φ(xᵏ) = k! Z_k`, so `φ(x²) = 2 Z₂ ≠ 0`. -/
theorem phiGa_pow (k : ℕ) :
    phiGa.toLinearMap (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ) ^ k) =
      (k.factorial : ℤ) • dualMonomial (F := additive ℤ 1) (Finsupp.single 0 k) := by
  simp only [phiGa, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_pow,
    UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.polyLieHom_apply, one_smul,
    Polynomial.X_pow_eq_monomial, dpMap_monomial, one_mul]
  exact (Finsupp.smul_single_one _ _).symm

end HT.Witnesses.RingTheory.FormalGroup.LieAlgebra
