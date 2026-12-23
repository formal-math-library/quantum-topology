/-
Tests of the q-difference operators and of the genus two spherical DAHA.
-/
import Canon.DAHA.GenusTwo.Operators
import Canon.Lemmas.DAHA.GenusTwo.Generic
import Canon.Lemmas.DAHA.GenusTwo.Laurent
import Canon.Lemmas.DAHA.GenusTwo.Model
import Canon.Lemmas.DAHA.GenusTwo.Setting
import Canon.Lemmas.DAHA.GenusTwo.ShiftAlgebra
import Canon.Lemmas.DAHA.GenusTwo.Symmetric
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tests for the genus two knot operators
-/

noncomputable section

namespace GenusTwoDAHA

namespace OperatorTests

variable {K : Type*} [Field K] (s u w : Kˣ)

theorem qShift_X (e : Fin 3 → ℤ) (k : Fin 3) :
    qShift s e (X k) = algebraMap K (RatFun K) ((s : K) ^ e k) * X k := by
  rw [qShift, X, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  simp [scaling, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (RatFun K)]

/-- The shift in one variable multiplies it by `s` and fixes the others. -/
theorem qShift_single (i k : Fin 3) :
    qShift s (Pi.single i 1) (X k) =
      if k = i then algebraMap K (RatFun K) (s : K) * X k else X k := by
  rw [qShift_X]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Shifts and multiplications are q-difference operators. -/
theorem mem_qDifferenceOperators (e : Fin 3 → ℤ) (f : RatFun K) :
    Algebra.lmul K (RatFun K) f * (qShift s e).toLinearMap ∈ qDifferenceOperators K s :=
  mul_mem (Algebra.subset_adjoin (Or.inr ⟨f, rfl⟩)) (Algebra.subset_adjoin (Or.inl ⟨e, rfl⟩))

/-- The q-difference operators are the sums of multiplications after monomials in the shifts. -/
theorem qDifferenceOperators_eq_span :
    (qDifferenceOperators K s).toSubmodule = Submodule.span K
      {d | ∃ c e, d = Algebra.lmul K (RatFun K) c * (qShift s e).toLinearMap} := by
  classical
  have h0 : qShift s 0 = (AlgEquiv.refl : RatFun K ≃ₐ[K] RatFun K) :=
    ratFun_algEquiv_ext fun i => by simp [qShift_X]
  let M : Submonoid (Module.End K (RatFun K)) :=
    { carrier := {d | ∃ c e, d = Algebra.lmul K (RatFun K) c * (qShift s e).toLinearMap}
      one_mem' := ⟨1, 0, LinearMap.ext fun f => by simp [h0]⟩
      mul_mem' := by
        rintro _ _ ⟨c, e, rfl⟩ ⟨c', e', rfl⟩
        refine ⟨c * qShift s e c', e + e', LinearMap.ext fun f => ?_⟩
        simp [← qShift_trans, mul_assoc] }
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [qDifferenceOperators, Algebra.adjoin_eq_span]
    refine Submodule.span_mono ((Submonoid.closure_le (S := M)).2 ?_)
    rintro _ (⟨e, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨1, e, LinearMap.ext fun f => by simp⟩
    · exact ⟨c, 0, LinearMap.ext fun f => by simp [h0]⟩
  · rintro _ ⟨c, e, rfl⟩
    exact mem_qDifferenceOperators s e c

/-- Where `s` is no root of unity the monomials in the shifts are linearly independent over the
rational functions: the operators form a free module on them, as in the source. -/
theorem linearIndependent_qShift (hs : ∀ n : ℤ, (s : K) ^ n = 1 → n = 0) :
    LinearIndependent (RatFun K) fun e : Fin 3 → ℤ => (qShift s e : RatFun K → RatFun K) := by
  refine (linearIndependent_monoidHom (RatFun K) (RatFun K)).comp
    (fun e : Fin 3 → ℤ => (qShift s e).toRingEquiv.toMonoidHom) fun e f h => funext fun i => ?_
  have h1 : qShift s e (X i) = qShift s f (X i) := DFunLike.congr_fun h (X i)
  rw [qShift_X, qShift_X] at h1
  have h2 := (algebraMap K (RatFun K)).injective (mul_right_cancel₀ (X_ne_zero i) h1)
  have := hs (e i - f i) (by rw [zpow_sub₀ s.ne_zero, h2, div_self (zpow_ne_zero _ s.ne_zero)])
  omega

/-- A shift by a step that is no power of `s` is no q-difference operator of step `s`: here
`s = 2` and the step is `3`, over `ℚ`. -/
theorem qShift_three_not_mem_qDifferenceOperators :
    (qShift (Units.mk0 (3 : ℚ) three_ne_zero) (Pi.single 0 1)).toLinearMap ∉
      qDifferenceOperators ℚ (Units.mk0 (2 : ℚ) two_ne_zero) := by
  classical
  set s := Units.mk0 (2 : ℚ) two_ne_zero
  let σ : (Fin 3 → ℤ) → RatFun ℚ →* RatFun ℚ := fun e => (qShift s e).toRingEquiv.toMonoidHom
  let ι : RatFun ℚ →* RatFun ℚ :=
    (qShift (Units.mk0 (3 : ℚ) three_ne_zero) (Pi.single 0 1)).toRingEquiv.toMonoidHom
  intro h
  have key : ∀ d ∈ qDifferenceOperators ℚ s,
      d ∈ Submodule.span ℚ
        {d | ∃ c e, d = Algebra.lmul ℚ (RatFun ℚ) c * (qShift s e).toLinearMap} := fun d hd => by
    rwa [← qDifferenceOperators_eq_span]
  have hspan : (fun f => ι f) ∈ Submodule.span (RatFun ℚ)
      ((fun g : RatFun ℚ →* RatFun ℚ => (g : RatFun ℚ → RatFun ℚ)) '' Set.range σ) := by
    let W := Submodule.span (RatFun ℚ)
      ((fun g : RatFun ℚ →* RatFun ℚ => (g : RatFun ℚ → RatFun ℚ)) '' Set.range σ)
    show (fun f => (qShift (Units.mk0 (3 : ℚ) three_ne_zero) (Pi.single 0 1)).toLinearMap f) ∈ W
    refine Submodule.span_induction (p := fun d _ => (fun f => d f) ∈ W) ?_ W.zero_mem
      (fun x y _ _ hx hy => W.add_mem hx hy) (fun r x _ hx => ?_) (key _ h)
    · rintro _ ⟨c, e, rfl⟩
      exact W.smul_mem c (Submodule.subset_span ⟨σ e, ⟨e, rfl⟩, rfl⟩)
    · have := W.smul_mem (algebraMap ℚ (RatFun ℚ) r) hx
      convert this using 1
      funext f
      simp [Algebra.smul_def]
  obtain ⟨e, he⟩ : ι ∈ Set.range σ := by
    by_contra hn
    exact (linearIndependent_monoidHom (RatFun ℚ) (RatFun ℚ)).notMem_span_image hn hspan
  have h1 : qShift s e (X 0) =
      qShift (Units.mk0 (3 : ℚ) three_ne_zero) (Pi.single 0 1) (X 0) := DFunLike.congr_fun he (X 0)
  rw [qShift_X, qShift_X] at h1
  have h2 := (algebraMap ℚ (RatFun ℚ)).injective (mul_right_cancel₀ (X_ne_zero 0) h1)
  simp [s] at h2
  rcases lt_or_ge (e 0) 2 with he0 | he0
  · have := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (show e 0 ≤ 1 by omega)
    norm_num [h2] at this
  · have := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) he0
    norm_num [h2] at this

/-- The six loops are three `A` loops and three `B` loops. -/
theorem exists_equiv_loop :
    ∃ f : Fin 3 ⊕ Fin 3 ≃ Loop, ∀ k, f (.inl k) = .A k ∧ f (.inr k) = .B k :=
  ⟨⟨fun p => p.elim Loop.A Loop.B, fun l => match l with | .A k => .inl k | .B k => .inr k,
    fun p => by cases p <;> rfl, fun l => by cases l <;> rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- There are six loops. -/
theorem card_loop : Nat.card Loop = 6 := by
  obtain ⟨f, -⟩ := exists_equiv_loop
  rw [← Nat.card_congr f, Nat.card_sum, Nat.card_fin]

/-- The three variables are algebraically independent over `K`. -/
theorem algebraicIndependent_X : AlgebraicIndependent K (X : Fin 3 → RatFun K) :=
  (MvPolynomial.algebraicIndependent_X (Fin 3) K).map'
    (f := IsScalarTower.toAlgHom K (MvPolynomial (Fin 3) K) (RatFun K))
    (IsFractionRing.injective _ _)

/-- Every element of the field is a ratio of polynomials in the three variables. -/
theorem exists_aeval_div (f : RatFun K) :
    ∃ p q : MvPolynomial (Fin 3) K, q ≠ 0 ∧
      f = MvPolynomial.aeval X p / MvPolynomial.aeval X q := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 3) K) f
  have h : ∀ r : MvPolynomial (Fin 3) K,
      MvPolynomial.aeval (X : Fin 3 → RatFun K) r = algebraMap _ _ r := fun r =>
    DFunLike.congr_fun (MvPolynomial.algHom_ext (f := MvPolynomial.aeval X)
      (g := IsScalarTower.toAlgHom K (MvPolynomial (Fin 3) K) (RatFun K))
      fun i => by simp [X]) r
  exact ⟨p, q, nonZeroDivisors.ne_zero hq, by rw [h, h]⟩

theorem X_sub_inv_ne_zero (k : Fin 3) : (X k : RatFun K) - (X k)⁻¹ ≠ 0 := by
  intro h
  have h2 : (X k : RatFun K) ^ 2 = 1 := by
    have hk := X_ne_zero (K := K) k
    field_simp at h
    linear_combination h
  have h3 : (MvPolynomial.X k : MvPolynomial (Fin 3) K) ^ 2 = 1 :=
    IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFun K) (by simpa [X] using h2)
  simpa using congrArg (MvPolynomial.eval (0 : Fin 3 → K)) h3

theorem X_sub_inv_eq (k : Fin 3) :
    (X k : RatFun K) - (X k)⁻¹ = (X k ^ 2 - 1) / X k := by
  have := X_ne_zero (K := K) k
  field_simp

theorem X_sq_sub_one_ne_zero (k : Fin 3) : (X k : RatFun K) ^ 2 - 1 ≠ 0 := fun h =>
  X_sub_inv_ne_zero (K := K) k (by rw [X_sub_inv_eq, h, zero_div])

theorem knotOperator_B (k : Fin 3) (f : RatFun K) :
    knotOperator u w (.B k) f = (X k + (X k)⁻¹) * f := rfl

theorem knotOperator_A (k : Fin 3) (f : RatFun K) :
    knotOperator u w (.A k) f =
      shiftCoefficient w k 1 1 * qShift (u ^ 2) (Pi.single (k + 1) 1 + Pi.single (k + 2) 1) f +
      shiftCoefficient w k 1 (-1) *
        qShift (u ^ 2) (Pi.single (k + 1) 1 + Pi.single (k + 2) (-1)) f +
      (shiftCoefficient w k (-1) 1 *
        qShift (u ^ 2) (Pi.single (k + 1) (-1) + Pi.single (k + 2) 1) f +
      shiftCoefficient w k (-1) (-1) *
        qShift (u ^ 2) (Pi.single (k + 1) (-1) + Pi.single (k + 2) (-1)) f) := by
  simp [knotOperator, Finset.sum_insert]

/-- The operator of an `A` loop multiplies constants by `t^{1/2} + t^{-1/2}`. -/
theorem knotOperator_A_one (k : Fin 3) :
    knotOperator u w (.A k) 1 = algebraMap K (RatFun K) ((w : K) ^ 2 + ((w : K) ^ 2)⁻¹) := by
  rw [knotOperator_A]
  simp only [map_one, mul_one, shiftCoefficient, zpow_one, zpow_neg_one, map_add, map_inv₀,
    X_sub_inv_eq]
  have hτ : algebraMap K (RatFun K) ((w : K) ^ 2) ≠ 0 := by simp
  have := X_ne_zero (K := K) k
  have := X_ne_zero (K := K) (k + 1)
  have := X_ne_zero (K := K) (k + 2)
  have := X_sq_sub_one_ne_zero (K := K) (k + 1)
  have := X_sq_sub_one_ne_zero (K := K) (k + 2)
  generalize algebraMap K (RatFun K) ((w : K) ^ 2) = τ at *
  generalize (X k : RatFun K) = x at *
  generalize (X (k + 1) : RatFun K) = y at *
  generalize (X (k + 2) : RatFun K) = z at *
  push_cast
  field_simp
  ring

/-- The operator of `A_1` has `x_{13} + x_{13}⁻¹` as an eigenfunction, with eigenvalue
`q^{1/2} t^{1/2} + q^{-1/2} t^{-1/2}`. -/
theorem knotOperator_A_eigen :
    knotOperator u w (.A 0) (X 1 + (X 1)⁻¹) =
      algebraMap K (RatFun K) ((u : K) ^ 2 * (w : K) ^ 2 + ((u : K) ^ 2 * (w : K) ^ 2)⁻¹) *
        (X 1 + (X 1)⁻¹) := by
  rw [knotOperator_A]
  simp [map_add, map_mul, map_inv₀, qShift_X, shiftCoefficient, X_sub_inv_eq]
  have hτ : algebraMap K (RatFun K) (w : K) ≠ 0 := by simp
  have hσ : algebraMap K (RatFun K) (u : K) ≠ 0 := by simp
  have := X_ne_zero (K := K) 0
  have := X_ne_zero (K := K) 1
  have := X_ne_zero (K := K) 2
  have := X_sq_sub_one_ne_zero (K := K) 1
  have := X_sq_sub_one_ne_zero (K := K) 2
  generalize algebraMap K (RatFun K) (w : K) = τ at *
  generalize algebraMap K (RatFun K) (u : K) = σ at *
  generalize (X 0 : RatFun K) = x at *
  generalize (X 1 : RatFun K) = y at *
  generalize (X 2 : RatFun K) = z at *
  field_simp
  ring

/-- The operators of a pair of disjoint loops `A_1` and `B_{23}` commute. -/
theorem knotOperator_A_B_comm :
    knotOperator u w (.A 0) * knotOperator u w (.B 0) =
      knotOperator u w (.B 0) * knotOperator u w (.A 0) := by
  refine LinearMap.ext fun f => ?_
  simp only [Module.End.mul_apply, knotOperator_B, knotOperator_A, map_mul, map_add, map_inv₀]
  simp [qShift_X]
  ring

/-- The operator of `A_1` only shifts the two variables whose pairs contain `1`. -/
theorem knotOperator_A_X_self :
    knotOperator u w (.A 0) (X 0) =
      algebraMap K (RatFun K) ((w : K) ^ 2 + ((w : K) ^ 2)⁻¹) * X 0 := by
  rw [← knotOperator_A_one u w 0, knotOperator_A, knotOperator_A]
  simp [qShift_X]
  ring

/-- For each `k` the sums `x + x⁻¹` of the two variables whose pairs contain `k` are eigenfunctions
of the operator of `A_k`, with eigenvalue `q^{1/2} t^{1/2} + q^{-1/2} t^{-1/2}`; the third
variable is not shifted. -/
theorem knotOperator_A_eigen_each (k : Fin 3) :
    knotOperator u w (.A k) (X (k + 1) + (X (k + 1))⁻¹) =
        algebraMap K (RatFun K) ((u : K) ^ 2 * (w : K) ^ 2 + ((u : K) ^ 2 * (w : K) ^ 2)⁻¹) *
          (X (k + 1) + (X (k + 1))⁻¹) ∧
      knotOperator u w (.A k) (X (k + 2) + (X (k + 2))⁻¹) =
        algebraMap K (RatFun K) ((u : K) ^ 2 * (w : K) ^ 2 + ((u : K) ^ 2 * (w : K) ^ 2)⁻¹) *
          (X (k + 2) + (X (k + 2))⁻¹) ∧
      knotOperator u w (.A k) (X k) =
        algebraMap K (RatFun K) ((w : K) ^ 2 + ((w : K) ^ 2)⁻¹) * X k := by
  have e1 : k + 1 ≠ k + 2 := by revert k; decide
  have e2 : k ≠ k + 1 := by revert k; decide
  have e3 : k ≠ k + 2 := by revert k; decide
  refine ⟨?_, ?_, ?_⟩
  iterate 2
    rw [knotOperator_A]
    simp [map_add, map_mul, map_inv₀, qShift_X, shiftCoefficient, X_sub_inv_eq, Pi.single_apply,
      e1, e1.symm, e2, e3]
    have hτ : algebraMap K (RatFun K) (w : K) ≠ 0 := by simp
    have hσ : algebraMap K (RatFun K) (u : K) ≠ 0 := by simp
    have := X_ne_zero (K := K) k
    have := X_ne_zero (K := K) (k + 1)
    have := X_ne_zero (K := K) (k + 2)
    have := X_sq_sub_one_ne_zero (K := K) (k + 1)
    have := X_sq_sub_one_ne_zero (K := K) (k + 2)
    generalize algebraMap K (RatFun K) (w : K) = τ at *
    generalize algebraMap K (RatFun K) (u : K) = σ at *
    generalize (X k : RatFun K) = x at *
    generalize (X (k + 1) : RatFun K) = y at *
    generalize (X (k + 2) : RatFun K) = z at *
    field_simp
    ring
  rw [← knotOperator_A_one u w k, knotOperator_A, knotOperator_A]
  simp [qShift_X, Pi.single_apply, e2, e3]
  ring

/-- On functions of `x₁₂` alone the operator of `A_1` is the Macdonald operator of type `A₁`. -/
theorem knotOperator_A_X_zpow (n : ℤ) :
    knotOperator u w (.A 0) (X 2 ^ n) =
      ((algebraMap K (RatFun K) ((w : K) ^ 2) * X 2 -
            (algebraMap K (RatFun K) ((w : K) ^ 2) * X 2)⁻¹) / (X 2 - (X 2)⁻¹) *
          algebraMap K (RatFun K) (((u : K) ^ 2) ^ n) +
        ((algebraMap K (RatFun K) ((w : K) ^ 2) * (X 2)⁻¹ -
            (algebraMap K (RatFun K) ((w : K) ^ 2) * (X 2)⁻¹)⁻¹) / ((X 2)⁻¹ - X 2)) *
          algebraMap K (RatFun K) (((u : K) ^ 2) ^ (-n))) * X 2 ^ n := by
  rw [knotOperator_A]
  simp [map_zpow₀, mul_zpow, qShift_X, shiftCoefficient, X_sub_inv_eq]
  have hτ : algebraMap K (RatFun K) (w : K) ≠ 0 := by simp
  have hσ : algebraMap K (RatFun K) (u : K) ≠ 0 := by simp
  have h2 : (X 2 : RatFun K)⁻¹ - X 2 = -((X 2 ^ 2 - 1) / X 2) := by
    rw [← X_sub_inv_eq, neg_sub]
  rw [h2]
  generalize ((algebraMap K (RatFun K) (u : K)) ^ 2) ^ n = σ at *
  have := X_ne_zero (K := K) 0
  have := X_ne_zero (K := K) 1
  have := X_ne_zero (K := K) 2
  have := X_sq_sub_one_ne_zero (K := K) 1
  have := X_sq_sub_one_ne_zero (K := K) 2
  generalize algebraMap K (RatFun K) (w : K) = τ at *
  generalize (X 2 : RatFun K) ^ n = m at *
  generalize (X 0 : RatFun K) = x at *
  generalize (X 1 : RatFun K) = y at *
  generalize (X 2 : RatFun K) = z at *
  field_simp
  ring

/-- The sum of the monomials with exponents `e` and `-e` for a multiple `e` of a basis vector. -/
def symmetricMonomial (k : Fin 3) (n : ℤ) : AddMonoidAlgebra K (Fin 3 → ℤ) :=
  AddMonoidAlgebra.single (Pi.single k n) 1 + AddMonoidAlgebra.single (Pi.single k (-n)) 1

/-- The inversion of one exponent. -/
def flip (i : Fin 3) (e : Fin 3 → ℤ) : Fin 3 → ℤ := Function.update e i (-e i)

theorem flip_add (i : Fin 3) (e f : Fin 3 → ℤ) : flip i (e + f) = flip i e + flip i f := by
  funext j
  by_cases h : j = i
  · subst h; simp [flip]; ring
  · simp [flip, h]

theorem flip_single (i k : Fin 3) (n : ℤ) :
    flip i (Pi.single k n) = Pi.single k (if i = k then -n else n) := by
  funext j
  by_cases h : i = k <;> by_cases hj : j = i <;> simp_all [flip, Pi.single_apply, Ne.symm]

theorem symmetricMonomial_mul_mem (k : Fin 3) (n : ℤ) {p : AddMonoidAlgebra K (Fin 3 → ℤ)}
    (hp : p ∈ symmetricLaurent K) : symmetricMonomial k n * p ∈ symmetricLaurent K := by
  intro i e
  have hp' : ∀ f, p.coeff (flip i f) = p.coeff f := hp i
  show (symmetricMonomial k n * p).coeff (flip i e) = _
  have h1 : ∀ (v f : Fin 3 → ℤ),
      (AddMonoidAlgebra.single v (1 : K) * p).coeff f = p.coeff (-v + f) := by
    intro v f
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  have h2 : ∀ v : Fin 3 → ℤ, p.coeff (-v + flip i e) = p.coeff (-flip i v + e) := by
    intro v
    rw [← hp' (-flip i v + e)]
    congr 1
    funext j
    by_cases h : j = i
    · subst h; simp [flip]; ring
    · simp [flip, h]
  simp only [symmetricMonomial, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2,
    flip_single]
  split_ifs
  · simp [add_comm]
  · rfl

theorem lift_symmetricMonomial (k : Fin 3) (n : ℤ) :
    AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom (symmetricMonomial k n) =
      X k ^ n + X k ^ (-n) := by
  simp [symmetricMonomial, monomialHom, Pi.single_apply, apply_ite, Finset.prod_ite_eq']

theorem one_mem_symmetricPolynomials : (1 : RatFun K) ∈ symmetricPolynomials K := by
  classical
  refine ⟨1, fun i e => ?_, map_one (AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom)⟩
  simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · have := congrArg (flip i) h
    funext j
    by_cases hj : j = i
    · subst hj; simpa [flip] using congrFun this j
    · simpa [flip, hj] using congrFun this j
  · subst h; funext j; simp [Function.update_apply]

theorem mul_mem_symmetricPolynomials (k : Fin 3) (n : ℤ) {h : RatFun K}
    (hh : h ∈ symmetricPolynomials K) :
    (X k ^ n + X k ^ (-n)) * h ∈ symmetricPolynomials K := by
  obtain ⟨p, hp, rfl⟩ := hh
  exact ⟨_, symmetricMonomial_mul_mem k n hp, by simp [lift_symmetricMonomial]⟩

/-- The polynomials `x + x⁻¹` are symmetric. -/
theorem add_inv_mem_symmetricPolynomials (k : Fin 3) :
    (X k + (X k)⁻¹ : RatFun K) ∈ symmetricPolynomials K := by
  simpa using mul_mem_symmetricPolynomials k 1 (one_mem_symmetricPolynomials (K := K))

/-- A single variable is not symmetric, even plus a symmetric polynomial in another one. -/
theorem X_not_mem_symmetricPolynomials (k : Fin 3) :
    (X k : RatFun K) ∉ symmetricPolynomials K := by
  rintro ⟨p, hp, hpx⟩
  have hp1 : p = AddMonoidAlgebra.single (Pi.single k 1) 1 :=
    lift_monomialHom_injective (hpx.trans
      (by simp [monomialHom, Pi.single_apply, apply_ite, Finset.prod_ite_eq']))
  have := hp k (Pi.single k 1)
  subst hp1
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_apply,
    if_neg] at this
  · exact zero_ne_one this
  · intro h
    simpa using congrFun h k

theorem X_zero_add_inv_add_X_one_not_mem :
    (X 0 + (X 0)⁻¹ + X 1 : RatFun K) ∉ symmetricPolynomials K := fun h =>
  X_not_mem_symmetricPolynomials 1 (by
    simpa using sub_mem h (add_inv_mem_symmetricPolynomials 0))

/-- Invariance under inverting all variables at once is not enough. -/
theorem X_mul_X_add_inv_not_mem :
    (X 0 * X 1 + (X 0 * X 1)⁻¹ : RatFun K) ∉ symmetricPolynomials K := by
  classical
  rintro ⟨p, hp, hpx⟩
  have hp1 : p = AddMonoidAlgebra.single ![1, 1, 0] 1 + AddMonoidAlgebra.single ![-1, -1, 0] 1 :=
    lift_monomialHom_injective (hpx.trans (by simp [monomialHom, Fin.prod_univ_three, mul_comm]))
  have h := hp 0 ![1, 1, 0]
  subst hp1
  simp [funext_iff, Fin.forall_fin_succ, Function.update_apply] at h

/-- An invariant rational function need not be symmetric: `1 / (x + x⁻¹)` is unchanged by all
inversions and is no Laurent polynomial. -/
theorem inv_add_inv_not_mem :
    ((X 0 + (X 0)⁻¹)⁻¹ : RatFun K) ∉ symmetricPolynomials K := by
  rintro ⟨p, -, hp⟩
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure K) two_pos
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hi
  have h0 : (X 0 + (X 0)⁻¹ : RatFun K) ≠ 0 := by
    intro h
    have h2 : (X 0 : RatFun K) ^ 2 + 1 = 0 := by
      have := X_ne_zero (K := K) 0
      field_simp at h
      linear_combination h
    have h3 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) ^ 2 + 1 = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFun K) (by simpa [X] using h2)
    simpa using congrArg (MvPolynomial.eval (0 : Fin 3 → K)) h3
  have h1 : p * symmetricMonomial 0 1 = 1 := lift_monomialHom_injective (by
    rw [map_mul, map_one, lift_symmetricMonomial, zpow_one, zpow_neg_one]
    exact (congrArg (· * _) hp).trans (inv_mul_cancel₀ h0))
  let χ : Multiplicative (Fin 3 → ℤ) →* AlgebraicClosure K :=
    { toFun := fun e => i ^ Multiplicative.toAdd e 0
      map_one' := by simp
      map_mul' := fun e f => by simp [zpow_add₀ hi0] }
  have h2 := congrArg (AddMonoidAlgebra.lift K (AlgebraicClosure K) (Fin 3 → ℤ) χ) h1
  have hz : i + i⁻¹ = 0 := by
    field_simp
    linear_combination hi
  simp [symmetricMonomial, χ, hz] at h2

/-- In characteristic zero the symmetric polynomials are the polynomials in the three `x + x⁻¹`. -/
theorem symmetricPolynomials_eq_adjoin [CharZero K] :
    symmetricPolynomials K = (Algebra.adjoin K
      {X 0 + (X 0)⁻¹, X 1 + (X 1)⁻¹, X 2 + (X 2 : RatFun K)⁻¹}).toSubmodule :=
  le_antisymm symmetricPolynomials_le symAlgebra_le

/-- At `q = 16`, `t = 81` each of the six operators contributes its restriction to the algebra. -/
theorem exists_isRestriction_two_three (l : Loop) :
    ∃ a ∈ sphericalDAHA (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero),
      IsRestriction a
        (knotOperator (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) l) := by
  let a : Module.End ℚ (symmetricPolynomials ℚ) :=
    ((knotOperator (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) l).domRestrict
      _).codRestrict _ fun h => knotOperator_mem isGeneric_two_three l h.2
  have ha : IsRestriction a
      (knotOperator (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) l) :=
    fun _ => rfl
  exact ⟨a, Algebra.subset_adjoin ⟨l, ha⟩, ha⟩

/-- Multiplication by `x + x⁻¹` as an endomorphism of the symmetric polynomials. -/
def mulP (k : Fin 3) : Module.End K (symmetricPolynomials K) :=
  ((Algebra.lmul K (RatFun K) (X k + (X k)⁻¹)).domRestrict _).codRestrict _ fun h => by
    have := mul_mem_symmetricPolynomials k 1 h.2
    rw [zpow_one, zpow_neg_one] at this
    exact this

/-- The generator of a `B` loop lies in the spherical DAHA. -/
theorem mulP_mem_sphericalDAHA (k : Fin 3) : mulP k ∈ sphericalDAHA u w :=
  Algebra.subset_adjoin ⟨.B k, fun _ => rfl⟩

/-- The algebra is not reduced to the scalars: it moves the constant `1` to `x + x⁻¹`. -/
theorem exists_mem_sphericalDAHA_apply_one (k : Fin 3)
    (h1 : (1 : RatFun K) ∈ symmetricPolynomials K) :
    ∃ a ∈ sphericalDAHA u w, (a ⟨1, h1⟩ : RatFun K) = X k + (X k)⁻¹ :=
  ⟨mulP k, mulP_mem_sphericalDAHA u w k, mul_one _⟩

/-- The Laurent polynomials `x^n + x^{-n}`, `n ≥ 1`, are linearly independent in `H`. -/
theorem not_finiteDimensional_symmetricPolynomials :
    ¬ FiniteDimensional K (symmetricPolynomials K) := by
  intro hf
  let v : ℕ → symmetricPolynomials K := fun n => ⟨X 0 ^ (n + 1 : ℤ) + X 0 ^ (-(n + 1 : ℤ)), by
    simpa using mul_mem_symmetricPolynomials 0 (n + 1) (one_mem_symmetricPolynomials (K := K))⟩
  have hv : LinearIndependent K v := by
    refine LinearIndependent.of_comp (symmetricPolynomials K).subtype ?_
    have : (symmetricPolynomials K).subtype ∘ v =
        (AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom).toLinearMap ∘
          fun n : ℕ => symmetricMonomial 0 (n + 1 : ℤ) := by
      funext n; simp [v, lift_symmetricMonomial]
    rw [this]
    refine LinearIndependent.map' ?_ _ (LinearMap.ker_eq_bot.2 lift_monomialHom_injective)
    rw [linearIndependent_iff']
    intro t g hg i hi
    have := congrArg (fun p => p.coeff (Pi.single 0 (i + 1 : ℤ))) hg
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd hi h)] at this
    · have h0 : (-(i + 1 : ℤ)) ≠ (i + 1 : ℤ) := by omega
      simpa [symmetricMonomial, Finsupp.single_apply, Pi.single_inj, h0, -neg_add_rev] using this
    · have h1 : (-(j + 1 : ℤ)) ≠ (i + 1 : ℤ) := by omega
      have h2 : (j + 1 : ℤ) ≠ (i + 1 : ℤ) := by omega
      simp [symmetricMonomial, Pi.single_inj, hj, h1, -neg_add_rev]
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ) hv.finite

/-- In infinite dimension no sequence of endomorphisms spans all of them. -/
theorem span_range_ne_top {V : Type*} [AddCommGroup V] [Module K V]
    (hV : ¬ FiniteDimensional K V) (g : ℕ → Module.End K V) :
    Submodule.span K (Set.range g) ≠ ⊤ := by
  classical
  intro htop
  let b := Module.Basis.ofVectorSpace K V
  have : Infinite (Module.Basis.ofVectorSpaceIndex K V) :=
    not_finite_iff_infinite.1 fun _ => hV (Module.Finite.of_basis b)
  let e := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex K V)
  have hout : ∀ n, ∃ x, x ∉ Submodule.span K ((fun i => g i (b (e n))) '' Set.Iic n) := by
    intro n
    by_contra hall
    push Not at hall
    refine hV (Module.finite_def.2 ?_)
    rw [← Submodule.eq_top_iff'.2 hall]
    exact Submodule.fg_span ((Set.finite_Iic n).image _)
  choose x hx using hout
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (htop ▸ Submodule.mem_top (x := b.constr K (Function.extend e x 0)))
  let N := c.support.sup id
  refine hx N ?_
  have := LinearMap.congr_fun hc (b (e N))
  rw [b.constr_basis, e.injective.extend_apply] at this
  rw [← this, Finsupp.sum, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, Finset.le_sup (f := id) hi, rfl⟩)

/-- The algebra is a proper part of the endomorphisms of the symmetric polynomials: it is
spanned by countably many words. -/
theorem sphericalDAHA_ne_top : sphericalDAHA u w ≠ ⊤ := by
  intro htop
  have : Finite Loop := Finite.of_surjective (fun p : Fin 3 ⊕ Fin 3 => p.elim Loop.A Loop.B)
    fun l => by cases l <;> first | exact ⟨.inl _, rfl⟩ | exact ⟨.inr _, rfl⟩
  let G : Set (Module.End K (symmetricPolynomials K)) :=
    {f | ∃ l : Loop, IsRestriction f (knotOperator u w l)}
  have hG : G.Countable := by
    have : G = ⋃ l : Loop, {f | IsRestriction f (knotOperator u w l)} := by ext; simp [G]
    rw [this]
    exact (Set.finite_iUnion fun l => Set.Subsingleton.finite fun f hf g hg =>
      LinearMap.ext fun h => Subtype.ext ((hf h).trans (hg h).symm)).countable
  have hM : (Submonoid.closure G : Set (Module.End K (symmetricPolynomials K))).Countable := by
    have := hG.to_subtype
    refine (Set.countable_range fun l : List G => (l.map Subtype.val).prod).mono fun y hy => ?_
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hy
    exact ⟨l.attach.map fun z => ⟨z.1, hl _ z.2⟩, by simp [List.map_map, Function.comp_def]⟩
  obtain ⟨g, hg⟩ := hM.exists_eq_range ⟨1, one_mem _⟩
  refine span_range_ne_top not_finiteDimensional_symmetricPolynomials g ?_
  rw [← hg, ← Algebra.adjoin_eq_span]
  show (sphericalDAHA u w).toSubmodule = ⊤
  rw [htop, Algebra.top_toSubmodule]

/-- For generic parameters each of the six operators preserves the symmetric polynomials, so it
contributes its restriction to the algebra. -/
theorem exists_isRestriction [CharZero K] (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (l : Loop) :
    ∃ a ∈ sphericalDAHA u w, IsRestriction a (knotOperator u w l) := by
  let a : Module.End K (symmetricPolynomials K) :=
    ((knotOperator u w l).domRestrict _).codRestrict _ fun v => knotOperator_mem h l v.2
  have ha : IsRestriction a (knotOperator u w l) := fun _ => rfl
  exact ⟨a, Algebra.subset_adjoin ⟨l, ha⟩, ha⟩

/-- The six operators are q-difference operators of step `q^{1/2}`. -/
theorem knotOperator_mem_qDifferenceOperators (l : Loop) :
    knotOperator u w l ∈ qDifferenceOperators K (u ^ 2) := by
  cases l with
  | B k => exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
  | A k => exact sum_mem fun a _ => sum_mem fun b _ => mem_qDifferenceOperators _ _ _

/-- A shift passes the multiplication by a variable by multiplying it with the step: the relations
`δ x = q^{1/2} x δ` and, for the two other variables, `δ x = x δ`. -/
theorem qShift_mul_lmul_X (i k : Fin 3) :
    (qShift s (Pi.single i 1)).toLinearMap * Algebra.lmul K (RatFun K) (X k) =
      Algebra.lmul K (RatFun K)
          (if k = i then algebraMap K (RatFun K) (s : K) * X k else X k) *
        (qShift s (Pi.single i 1)).toLinearMap :=
  LinearMap.ext fun f => by
    have := qShift_single s i k
    simp [this]

/-- The inverse shifts are q-difference operators, and invert the shifts. -/
theorem qShift_neg_mem (i : Fin 3) :
    (qShift s (-Pi.single i 1)).toLinearMap ∈ qDifferenceOperators K s ∧
      (qShift s (Pi.single i 1)).toLinearMap * (qShift s (-Pi.single i 1)).toLinearMap =
        (1 : Module.End K (RatFun K)) := by
  refine ⟨Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩), LinearMap.ext fun f => ?_⟩
  rw [Module.End.mul_apply, ← qShift_symm]
  exact (qShift s (Pi.single i 1)).apply_symm_apply f

/-- Each of the three shifts is a q-difference operator. -/
theorem qShift_single_mem (i : Fin 3) :
    (qShift s (Pi.single i 1)).toLinearMap ∈ qDifferenceOperators K s :=
  Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)

/-- Multiplication by the inverse of a variable is a q-difference operator. -/
theorem lmul_X_inv_mem (k : Fin 3) :
    Algebra.lmul K (RatFun K) (X k)⁻¹ ∈ qDifferenceOperators K s :=
  Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)

/-- The automorphisms `b_{ij}` of the source exist when `q` is no root of unity: each fixes the
multiplications, sends the shift of its own variable to `q^{1/4} x δ` and fixes the two others;
so the relations of the algebra are respected by these values. -/
theorem exists_bAutomorphism {U : K} (h : IsGeneric ((u : K) ^ 2) U) (k : Fin 3) :
    ∃ β : qDifferenceOperators K (u ^ 2) ≃ₐ[K] qDifferenceOperators K (u ^ 2),
      (∀ f : RatFun K, β ⟨_, Algebra.subset_adjoin (Or.inr ⟨f, rfl⟩)⟩ =
        ⟨Algebra.lmul K (RatFun K) f, Algebra.subset_adjoin (Or.inr ⟨f, rfl⟩)⟩) ∧
      (β ⟨_, qShift_single_mem (u ^ 2) k⟩ : Module.End K (RatFun K)) =
        Algebra.lmul K (RatFun K) (algebraMap K (RatFun K) (u : K) * X k) *
          (qShift (u ^ 2) (Pi.single k 1)).toLinearMap ∧
      ∀ i, i ≠ k → (β ⟨_, qShift_single_mem (u ^ 2) i⟩ : Module.End K (RatFun K)) =
        (qShift (u ^ 2) (Pi.single i 1)).toLinearMap := by
  obtain ⟨hf, he⟩ := gaugeAutomorphism_values u h k
  refine ⟨gaugeAutomorphism u h k, fun f => hf f _ rfl, ?_, fun i hi => ?_⟩
  · rw [he (Pi.single k 1) _ rfl]; simp
  · rw [he (Pi.single i 1) _ rfl, Pi.single_eq_of_ne (Ne.symm hi)]
    exact LinearMap.ext fun f => by simp

/-- The loop `B 2` is `B₁₂`: its operator multiplies by `x₁₂ + x₁₂⁻¹`, the variable left fixed by
the shifts of `A 2`, which is `A₃`. -/
theorem knotOperator_B_two : knotOperator u w (.B 2) 1 = X 2 + (X 2)⁻¹ :=
  mul_one _

/-- Two loops `A_i` and `B k` cross exactly when their operators fail to commute: `B k` is `B_{ij}`
for the two indices other than `k + 1`. -/
theorem commute_knotOperator_A_B_iff (h₁ : (u : K) ^ 2 ≠ 1) (h₂ : (u : K) ^ 2 * (w : K) ^ 4 ≠ 1)
    (i k : Fin 3) :
    Commute (knotOperator u w (.A i)) (knotOperator u w (.B k)) ↔ i = k := by
  refine ⟨fun hc => ?_, ?_⟩
  · by_contra hik
    have e := LinearMap.congr_fun hc.eq 1
    simp only [Module.End.mul_apply, knotOperator_B, knotOperator_A_one, mul_one] at e
    have hp : (X k + (X k)⁻¹ : RatFun K) ≠ 0 := fun e => by
      have hx := X_ne_zero (K := K) k
      field_simp at e
      have h3 : (MvPolynomial.X k : MvPolynomial (Fin 3) K) ^ 2 + 1 = 0 :=
        IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFun K) (by simpa [X] using e)
      simpa using congrArg (MvPolynomial.eval (0 : Fin 3 → K)) h3
    have hA : knotOperator u w (.A i) (X k + (X k)⁻¹) =
        algebraMap K (RatFun K) ((u : K) ^ 2 * (w : K) ^ 2 + ((u : K) ^ 2 * (w : K) ^ 2)⁻¹) *
          (X k + (X k)⁻¹) := by
      obtain rfl | rfl :=
        (by decide : ∀ i k : Fin 3, i ≠ k → k = i + 1 ∨ k = i + 2) i k hik
      · exact (knotOperator_A_eigen_each u w i).1
      · exact (knotOperator_A_eigen_each u w i).2.1
    rw [hA, mul_comm (X k + _)] at e
    have e' := (algebraMap K (RatFun K)).injective (mul_right_cancel₀ hp e)
    have := u.ne_zero
    have := w.ne_zero
    field_simp at e'
    have : ((u : K) ^ 2 - 1) * ((u : K) ^ 2 * (w : K) ^ 4 - 1) = 0 := by linear_combination e'
    rcases mul_eq_zero.1 this with h | h
    · exact h₁ (sub_eq_zero.1 h)
    · exact h₂ (sub_eq_zero.1 h)
  · rintro rfl
    have e2 : i ≠ i + 1 := by revert i; decide
    have e3 : i ≠ i + 2 := by revert i; decide
    refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply, knotOperator_B, knotOperator_A, map_mul, map_add, map_inv₀]
    simp [qShift_X, e2, e3]
    ring

/-- The six loops have six different operators. -/
theorem knotOperator_injective (h₁ : (u : K) ^ 2 ≠ 1) (h₂ : (u : K) ^ 2 * (w : K) ^ 4 ≠ 1) :
    Function.Injective (knotOperator u w) := by
  have hiff := commute_knotOperator_A_B_iff u w h₁ h₂
  have hBB : ∀ i k, Commute (knotOperator u w (.B i)) (knotOperator u w (.B k)) := fun i k =>
    LinearMap.ext fun f => mul_left_comm (X i + (X i)⁻¹) _ f
  rintro (i | i) (k | k) e
  · exact congrArg _ ((hiff k i).1 (e ▸ (hiff i i).2 rfl)).symm
  · exact absurd ((hiff i (i + 1)).1 (e ▸ hBB k _))
      ((by decide : ∀ i : Fin 3, i ≠ i + 1) i)
  · exact absurd ((hiff k (k + 1)).1 (e ▸ hBB i _))
      ((by decide : ∀ i : Fin 3, i ≠ i + 1) k)
  · exact congrArg _ ((hiff i k).1 (e ▸ (hiff i i).2 rfl))

/-- At `q = 16`, `t = 81` the six operators differ. -/
theorem knotOperator_injective_two_three :
    Function.Injective
      (knotOperator (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero)) :=
  knotOperator_injective _ _ (by norm_num) (by norm_num)

/-- Disjoint loops give commuting operators on the symmetric polynomials: two `A` loops, two `B`
loops, and `A k` with `B k`. -/
theorem knotOperator_commute_of_disjoint [CharZero K]
    (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (i k : Fin 3) {f : RatFun K}
    (hf : f ∈ symmetricPolynomials K) :
    knotOperator u w (.A i) (knotOperator u w (.A k) f) =
        knotOperator u w (.A k) (knotOperator u w (.A i) f) ∧
      knotOperator u w (.B i) (knotOperator u w (.B k) f) =
        knotOperator u w (.B k) (knotOperator u w (.B i) f) ∧
      knotOperator u w (.A k) (knotOperator u w (.B k) f) =
        knotOperator u w (.B k) (knotOperator u w (.A k) f) := by
  have key : ∀ l l', Commute (restrictedOperator h l) (restrictedOperator h l') →
      knotOperator u w l (knotOperator u w l' f) = knotOperator u w l' (knotOperator u w l f) :=
    fun l l' hc => congrArg Subtype.val (LinearMap.congr_fun hc.eq ⟨f, hf⟩)
  exact ⟨key _ _ (commute_restricted_A h i k), key _ _ (commute_restricted_B h i k),
    key _ _ (commute_restricted_AB h k)⟩

end OperatorTests

end GenusTwoDAHA

end
