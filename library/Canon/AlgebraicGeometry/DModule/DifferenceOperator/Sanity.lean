import Canon.AlgebraicGeometry.DModule.DifferenceOperator
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open LaurentPolynomial

namespace HopfAlgebra

/-- At `ℏ = 0` every element of `Dℏ(G)` is a multiplication operator: the classical limit
`Dℏ(G)/ℏ = O(T^*G)` acts on `O(G)` through the functions only.
Catalogue: rt-def-sheaf-differential-operators. -/
theorem hbarDiffOperators_coeff_zero_mem (k H : Type*) [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] {D : Polynomial (Module.End k H)} (hD : D ∈ hbarDiffOperators k H) :
    D.coeff 0 ∈ (Algebra.lmul k H).range := by
  let S : Subalgebra k (Polynomial (Module.End k H)) :=
    { carrier := {p | p.coeff 0 ∈ (Algebra.lmul k H).range}
      mul_mem' := fun {a b} ha hb => by
        change (a * b).coeff 0 ∈ (Algebra.lmul k H).range
        rw [Polynomial.mul_coeff_zero]
        exact mul_mem ha hb
      add_mem' := fun {a b} ha hb => by
        change (a + b).coeff 0 ∈ (Algebra.lmul k H).range
        rw [Polynomial.coeff_add]
        exact add_mem ha hb
      algebraMap_mem' := fun c => by
        change (algebraMap k (Polynomial (Module.End k H)) c).coeff 0 ∈ (Algebra.lmul k H).range
        rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_zero]
        exact Subalgebra.algebraMap_mem _ c }
  have key : ∀ p : Polynomial (Module.End k H), p.coeff 0 ∈ (Algebra.lmul k H).range → p ∈ S :=
    fun _ hp => hp
  have h : hbarDiffOperators k H ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ((⟨f, rfl⟩ | rfl) | ⟨ξ, -, rfl⟩)
    · exact key _ (by rw [Polynomial.coeff_C_zero]; exact AlgHom.mem_range_self _ f)
    · exact key _ (by rw [Polynomial.coeff_X_zero]; exact zero_mem _)
    · exact key _ (by rw [Polynomial.coeff_mul_X_zero]; exact zero_mem _)
  exact h hD

/-- The tangent vector `T^n ↦ n` at `1` of `𝔾ₘ = Spec ℚ[T, T⁻¹]`.
Catalogue: rt-def-sheaf-differential-operators. -/
def gmTangent : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun n : ℤ => (n : ℚ)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- `gmTangent (c T^n) = c n`.
Catalogue: rt-def-sheaf-differential-operators. -/
theorem gmTangent_single (n : ℤ) (c : ℚ) : gmTangent (AddMonoidAlgebra.single n c) = c * n := by
  simp only [gmTangent, LinearMap.comp_apply, LinearEquiv.coe_coe,
    AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, smul_eq_mul]

/-- `gmTangent` is a tangent vector at `1`.
Catalogue: rt-def-sheaf-differential-operators. -/
theorem gmTangent_mul (f g : ℚ[T;T⁻¹]) : gmTangent (f * g) =
    Coalgebra.counit (R := ℚ) f * gmTangent g + gmTangent f * Coalgebra.counit (R := ℚ) g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp only [zero_mul, map_zero, add_zero]
  | add f f' hf hf' => simp only [add_mul, map_add, hf, hf']; ring
  | single m r =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero =>
      simp only [single_eq_C_mul_T, mul_zero, map_zero, Bialgebra.counit_mul, counit_C,
        CommSemiring.counit_apply, counit_T, mul_one, add_zero]
    | add g g' hg hg' => simp only [mul_add, map_add, hg, hg']; ring
    | single n s =>
      rw [AddMonoidAlgebra.single_mul_single, gmTangent_single, gmTangent_single,
        gmTangent_single, AddMonoidAlgebra.counit_single, AddMonoidAlgebra.counit_single,
        CommSemiring.counit_apply, CommSemiring.counit_apply]
      push_cast
      ring

/-- On `𝔾ₘ` the ℏ-Weyl relation `[ℏ z∂_z, z] = ℏ z` holds between elements of `Dℏ(𝔾ₘ)`:
`ℏ l(ξ)` for the tangent vector `ξ(T^n) = n` and the function `z = T`.
Catalogue: rt-def-sheaf-differential-operators. -/
theorem hbarDiffOperators_laurent_commutator :
    Polynomial.C (Coalgebra.leftInvariantVectorField gmTangent) * Polynomial.X ∈
        hbarDiffOperators ℚ ℚ[T;T⁻¹] ∧
      Polynomial.C (Algebra.lmul ℚ ℚ[T;T⁻¹] (T 1)) ∈ hbarDiffOperators ℚ ℚ[T;T⁻¹] ∧
      Polynomial.C (Coalgebra.leftInvariantVectorField gmTangent) * Polynomial.X *
          Polynomial.C (Algebra.lmul ℚ ℚ[T;T⁻¹] (T 1)) -
        Polynomial.C (Algebra.lmul ℚ ℚ[T;T⁻¹] (T 1)) *
          (Polynomial.C (Coalgebra.leftInvariantVectorField gmTangent) * Polynomial.X) =
        Polynomial.X * Polynomial.C (Algebra.lmul ℚ ℚ[T;T⁻¹] (T 1)) := by
  have hl : ∀ n : ℤ, Coalgebra.leftInvariantVectorField gmTangent (T n : ℚ[T;T⁻¹]) =
      (n : ℚ) • T n := by
    intro n
    have hc := comul_C_mul_T_self (R := ℚ) (1 : ℚ) n
    rw [map_one, one_mul] at hc
    simp only [Coalgebra.leftInvariantVectorField, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hc, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      show (T n : ℚ[T;T⁻¹]) = AddMonoidAlgebra.single n 1 from rfl, gmTangent_single, one_mul]
  have hEnd : Coalgebra.leftInvariantVectorField gmTangent * Algebra.lmul ℚ ℚ[T;T⁻¹] (T 1) -
      Algebra.lmul ℚ ℚ[T;T⁻¹] (T 1) * Coalgebra.leftInvariantVectorField gmTangent =
      Algebra.lmul ℚ ℚ[T;T⁻¹] (T 1) := by
    refine AddMonoidAlgebra.lhom_ext' fun n => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, AddMonoidAlgebra.lsingle_apply, LinearMap.sub_apply,
      Module.End.mul_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']
    rw [show (AddMonoidAlgebra.single n 1 : ℚ[T;T⁻¹]) = T n from rfl, ← T_add, hl, hl,
      mul_smul_comm, ← T_add, ← sub_smul]
    push_cast
    simp only [add_sub_cancel_right, one_smul]
  have e : ∀ a b : Module.End ℚ ℚ[T;T⁻¹], Polynomial.C a * Polynomial.X -
      Polynomial.C b * Polynomial.X = Polynomial.C (a - b) * Polynomial.X := fun a b => by
    rw [Polynomial.C_sub]
    exact (sub_mul (Polynomial.C a) (Polynomial.C b) Polynomial.X).symm
  refine ⟨Algebra.subset_adjoin (Or.inr ⟨gmTangent, gmTangent_mul, rfl⟩),
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨T 1, rfl⟩)), ?_⟩
  rw [mul_assoc, Polynomial.X_mul_C, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul,
    ← Polynomial.C_mul, e, hEnd]

end HopfAlgebra

namespace AlgebraicGeometry.Torus

variable (k : Type*) [Field k] {ι : Type*}

/-- The torus relation `∂_i z_j = z_j (δ_ij + ∂_i)` in `End_k(O(T))`.
Catalogue: rt-def-ring-differential-operators-torus. -/
theorem eulerOperator_mul_lmul [DecidableEq ι] (i j : ι) :
    eulerOperator k i * Algebra.lmul k (AddMonoidAlgebra k (ι →₀ ℤ))
        (AddMonoidAlgebra.single (Finsupp.single j 1) 1) =
      Algebra.lmul k (AddMonoidAlgebra k (ι →₀ ℤ))
          (AddMonoidAlgebra.single (Finsupp.single j 1) 1) *
        ((if i = j then (1 : k) else 0) • 1 + eulerOperator k i) := by
  have hE : ∀ (μ : ι →₀ ℤ) (c : k), eulerOperator k i (AddMonoidAlgebra.single μ c) =
      ((μ i : ℤ) : k) • AddMonoidAlgebra.single μ c := by
    intro μ c
    simp only [eulerOperator, LinearMap.coe_comp, Finsupp.coe_lsum, LinearMap.coe_smul,
      LinearEquiv.coe_coe, Function.comp_apply, AddMonoidAlgebra.coeffLinearEquiv_apply,
      AddMonoidAlgebra.coeff_single, Pi.smul_apply, AddMonoidAlgebra.lsingle_apply,
      AddMonoidAlgebra.single_zero, smul_zero, Finsupp.sum_single_index,
      AddMonoidAlgebra.smul_single, smul_eq_mul]
  refine AddMonoidAlgebra.lhom_ext' fun μ => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, AddMonoidAlgebra.lsingle_apply, Module.End.mul_apply,
    Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply]
  rw [AddMonoidAlgebra.single_mul_single, hE, hE, mul_add, mul_smul_comm, mul_smul_comm,
    AddMonoidAlgebra.single_mul_single, one_mul, ← add_smul, Finsupp.add_apply]
  congr 1
  rcases eq_or_ne i j with rfl | h
  · simp only [Finsupp.single_eq_same, Int.cast_add, Int.cast_one, ↓reduceIte]
  · simp only [ne_eq, h, not_false_eq_true, Finsupp.single_eq_of_ne, zero_add, ↓reduceIte]

/-- `∂_i` is a derivation of `O(T)`: `∂_i (f g) = f ∂_i g + (∂_i f) g`.
Catalogue: rt-def-ring-differential-operators-torus. -/
theorem eulerOperator_mul (i : ι) (f g : AddMonoidAlgebra k (ι →₀ ℤ)) :
    eulerOperator k i (f * g) = f * eulerOperator k i g + eulerOperator k i f * g := by
  have hE : ∀ (μ : ι →₀ ℤ) (c : k), eulerOperator k i (AddMonoidAlgebra.single μ c) =
      ((μ i : ℤ) : k) • AddMonoidAlgebra.single μ c := by
    intro μ c
    simp only [eulerOperator, LinearMap.coe_comp, Finsupp.coe_lsum, LinearMap.coe_smul,
      LinearEquiv.coe_coe, Function.comp_apply, AddMonoidAlgebra.coeffLinearEquiv_apply,
      AddMonoidAlgebra.coeff_single, Pi.smul_apply, AddMonoidAlgebra.lsingle_apply,
      AddMonoidAlgebra.single_zero, smul_zero, Finsupp.sum_single_index,
      AddMonoidAlgebra.smul_single, smul_eq_mul]
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp only [zero_mul, map_zero, add_zero]
  | add f f' hf hf' => simp only [add_mul, map_add, hf, hf']; abel
  | single m r =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp only [mul_zero, map_zero, add_zero]
    | add g g' hg hg' => simp only [mul_add, map_add, hg, hg']; abel
    | single n s =>
      rw [AddMonoidAlgebra.single_mul_single, hE, hE, hE, mul_smul_comm, smul_mul_assoc,
        AddMonoidAlgebra.single_mul_single, ← add_smul, Finsupp.add_apply]
      congr 1
      push_cast
      ring

/-- `D_T` of the rank-zero torus `T = Spec k` is commutative (it is `k`).
Catalogue: rt-def-ring-differential-operators-torus. -/
theorem diffOperators_commute_of_isEmpty [CharZero k] [IsEmpty ι]
    {a b : Module.End k (AddMonoidAlgebra k (ι →₀ ℤ))}
    (ha : a ∈ diffOperators k ι) (hb : b ∈ diffOperators k ι) : Commute a b := by
  have h : diffOperators k ι ≤ (Algebra.lmul k (AddMonoidAlgebra k (ι →₀ ℤ))).range := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, rfl⟩ | ⟨i, rfl⟩)
    · exact AlgHom.mem_range_self _ f
    · exact isEmptyElim i
  obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).1 (h ha)
  obtain ⟨g, rfl⟩ := (AlgHom.mem_range _).1 (h hb)
  change _ * _ = _ * _
  rw [← map_mul, ← map_mul, mul_comm]

/-- `D_T` is not commutative in positive rank: `∂_i` and `z_i` lie in `D_T` and
`∂_i z_i - z_i ∂_i = z_i ≠ 0`.
Catalogue: rt-def-ring-differential-operators-torus. -/
theorem diffOperators_not_commute [CharZero k] [DecidableEq ι] (i : ι) :
    eulerOperator k i ∈ diffOperators k ι ∧
      Algebra.lmul k (AddMonoidAlgebra k (ι →₀ ℤ))
        (AddMonoidAlgebra.single (Finsupp.single i 1) 1) ∈ diffOperators k ι ∧
      ¬ Commute (eulerOperator k i) (Algebra.lmul k (AddMonoidAlgebra k (ι →₀ ℤ))
        (AddMonoidAlgebra.single (Finsupp.single i 1) 1)) := by
  refine ⟨Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩), Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩),
    fun hc => ?_⟩
  have hr := eulerOperator_mul_lmul k i i
  rw [if_pos rfl, one_smul, mul_add, mul_one, hc.eq] at hr
  have h0 : Algebra.lmul k (AddMonoidAlgebra k (ι →₀ ℤ))
      (AddMonoidAlgebra.single (Finsupp.single i 1) 1) = 0 := by
    have h3 : Algebra.lmul k (AddMonoidAlgebra k (ι →₀ ℤ))
          (AddMonoidAlgebra.single (Finsupp.single i 1) 1) +
        Algebra.lmul k (AddMonoidAlgebra k (ι →₀ ℤ))
          (AddMonoidAlgebra.single (Finsupp.single i 1) 1) * eulerOperator k i -
        Algebra.lmul k (AddMonoidAlgebra k (ι →₀ ℤ))
          (AddMonoidAlgebra.single (Finsupp.single i 1) 1) * eulerOperator k i =
        Algebra.lmul k (AddMonoidAlgebra k (ι →₀ ℤ))
          (AddMonoidAlgebra.single (Finsupp.single i 1) 1) * eulerOperator k i -
        Algebra.lmul k (AddMonoidAlgebra k (ι →₀ ℤ))
          (AddMonoidAlgebra.single (Finsupp.single i 1) 1) * eulerOperator k i := by
      rw [← hr]
    rwa [add_sub_cancel_right, sub_self] at h3
  have h1 := LinearMap.congr_fun h0 1
  rw [LinearMap.zero_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one,
    AddMonoidAlgebra.single_eq_zero] at h1
  exact one_ne_zero h1

end AlgebraicGeometry.Torus

namespace MvPolynomial

variable (k : Type*) [Field k] {ι : Type*}

/-- The difference relation `ξ_i σ_j = σ_j (δ_ij + ξ_i)` in `End_k(k[t*])`,
`σ_j = σ_{e_j}`: `(σ_j f)(x) = f(x - e_j)`.
Catalogue: rt-def-ring-difference-operators. -/
theorem lmul_X_mul_shift [DecidableEq ι] (i j : ι) :
    Algebra.lmul k (MvPolynomial ι k) (X i) * (shift k (Finsupp.single j 1)).toLinearMap =
      (shift k (Finsupp.single j 1)).toLinearMap *
        ((if i = j then (1 : k) else 0) • 1 + Algebra.lmul k (MvPolynomial ι k) (X i)) := by
  refine LinearMap.ext fun p => ?_
  simp only [Module.End.mul_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply',
    LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, AlgHom.toLinearMap_apply,
    map_add, map_smul, map_mul, shift, aeval_X, Finsupp.single_apply]
  rcases eq_or_ne i j with rfl | h
  · simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, MonoidWithZeroHom.map_ite_one_zero,
      ↓reduceIte, one_smul, C_1]
    ring
  · simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, MonoidWithZeroHom.map_ite_one_zero, h,
      ↓reduceIte, zero_smul, Ne.symm h, C_0, sub_zero, zero_add]

/-- The shift `σ_j` is invertible in `Δ_{t*}`, with inverse `σ_{-e_j}` (the source's `σ_j^{±1}`).
Catalogue: rt-def-ring-difference-operators. -/
theorem isUnit_shift_differenceOperators [CharZero k] (j : ι) :
    ∃ b ∈ differenceOperators k ι, (shift k (Finsupp.single j 1)).toLinearMap * b = 1 ∧
      b * (shift k (Finsupp.single j 1)).toLinearMap = 1 := by
  have hinv : ∀ ν : ι →₀ ℤ, (shift k ν).comp (shift k (-ν)) = AlgHom.id k _ := by
    intro ν
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [shift, map_intCast, Finsupp.coe_neg, Pi.neg_apply, Int.cast_neg, C_neg,
      sub_neg_eq_add, AlgHom.coe_comp, Function.comp_apply, aeval_X, map_add, sub_add_cancel,
      AlgHom.coe_id, id_eq]
  refine ⟨(shift k (-Finsupp.single j 1)).toLinearMap,
    Algebra.subset_adjoin (Or.inr ⟨-Finsupp.single j 1, rfl⟩), ?_, ?_⟩
  · rw [Module.End.mul_eq_comp, ← AlgHom.comp_toLinearMap, hinv]
    exact AlgHom.toLinearMap_id
  · have := hinv (-Finsupp.single j 1)
    rw [neg_neg] at this
    rw [Module.End.mul_eq_comp, ← AlgHom.comp_toLinearMap, this]
    exact AlgHom.toLinearMap_id

/-- `Δ_{t*}` of rank zero (`t* = 0`) is commutative (it is `k`): every shift is the identity.
Catalogue: rt-def-ring-difference-operators. -/
theorem differenceOperators_commute_of_isEmpty [CharZero k] [IsEmpty ι]
    {a b : Module.End k (MvPolynomial ι k)}
    (ha : a ∈ differenceOperators k ι) (hb : b ∈ differenceOperators k ι) : Commute a b := by
  have h : differenceOperators k ι ≤ (Algebra.lmul k (MvPolynomial ι k)).range := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, rfl⟩ | ⟨ν, rfl⟩)
    · exact AlgHom.mem_range_self _ f
    · have hid : shift k ν = AlgHom.id k (MvPolynomial ι k) :=
        MvPolynomial.algHom_ext fun i => isEmptyElim i
      refine ⟨1, ?_⟩
      show Algebra.lmul k (MvPolynomial ι k) 1 = (shift k ν).toLinearMap
      rw [hid, AlgHom.toLinearMap_id, map_one]
      rfl
  obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).1 (h ha)
  obtain ⟨g, rfl⟩ := (AlgHom.mem_range _).1 (h hb)
  change _ * _ = _ * _
  rw [← map_mul, ← map_mul, mul_comm]

/-- `Δ_{t*}` is not commutative in positive rank: `ξ_i` and `σ_i` lie in `Δ_{t*}` and
`ξ_i σ_i - σ_i ξ_i = σ_i ≠ 0`.
Catalogue: rt-def-ring-difference-operators. -/
theorem differenceOperators_not_commute [CharZero k] [DecidableEq ι] (i : ι) :
    Algebra.lmul k (MvPolynomial ι k) (X i) ∈ differenceOperators k ι ∧
      (shift k (Finsupp.single i 1)).toLinearMap ∈ differenceOperators k ι ∧
      ¬ Commute (Algebra.lmul k (MvPolynomial ι k) (X i))
        (shift k (Finsupp.single i 1)).toLinearMap := by
  refine ⟨Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩),
    Algebra.subset_adjoin (Or.inr ⟨Finsupp.single i 1, rfl⟩), fun hc => ?_⟩
  have hr := lmul_X_mul_shift k i i
  rw [if_pos rfl, one_smul, mul_add, mul_one, hc.eq] at hr
  have h0 : (shift k (Finsupp.single i 1)).toLinearMap = 0 := by
    have h3 := congrArg (· - (shift k (Finsupp.single i 1)).toLinearMap *
      Algebra.lmul k (MvPolynomial ι k) (X i)) hr
    simpa only [sub_self, add_sub_cancel_right] using h3.symm
  have h1 := LinearMap.congr_fun h0 1
  rw [LinearMap.zero_apply, AlgHom.toLinearMap_apply, map_one] at h1
  exact one_ne_zero h1

end MvPolynomial
