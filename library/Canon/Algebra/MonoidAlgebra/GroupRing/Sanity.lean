import Canon.Algebra.MonoidAlgebra.GroupRing

open MulOpposite CategoryTheory TensorProduct

/-- The group ring of the trivial group is `ℤ`; the augmentation `ℤ[1] → ℤ` is an
isomorphism of rings with inverse the unit map. -/
theorem MonoidAlgebra.nonempty_punit_algEquiv_int :
    Nonempty (MonoidAlgebra ℤ PUnit.{1} ≃ₐ[ℤ] ℤ) := by
  refine ⟨AlgEquiv.ofAlgHom (MonoidAlgebra.lift ℤ ℤ PUnit 1) (Algebra.ofId ℤ _)
    (Subsingleton.elim _ _) ?_⟩
  refine MonoidAlgebra.algHom_ext (fun m => ?_) (Subsingleton.elim _ _)
  obtain rfl : m = 1 := Subsingleton.elim _ _
  simp [MonoidAlgebra.one_def]

/-- In the one-object category of a group every morphism is invertible, while in the
one-object category of the monoid `(ℕ, ·)` the morphism `2` is not. -/
theorem CategoryTheory.SingleObj.isIso_group_and_not_isIso_two_nat :
    (∀ (G : Type) [Group G] (f : SingleObj.star G ⟶ SingleObj.star G), IsIso f) ∧
      ¬ IsIso (show SingleObj.star ℕ ⟶ SingleObj.star ℕ from (2 : ℕ)) := by
  refine ⟨fun G _ f => inferInstance, fun h => ?_⟩
  obtain ⟨g, h1, -⟩ := h.out
  rw [SingleObj.comp_as_mul, SingleObj.id_as_one] at h1
  have key : ∀ n : ℕ, n * 2 ≠ 1 := fun n => by omega
  exact key g h1

namespace BalancedTensorProduct

/-- Characterisation (easiest instance): the universal map is balanced,
`(m · r) ⊗ n = m ⊗ (r · n)` in `M ⊗_R N`. -/
theorem tmul_op_smul {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    {N : Type*} [AddCommGroup N] [Module R N] (m : M) (r : R) (n : N) :
    tmul R (op r • m) n = tmul R m (r • n) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨⟨m, r, n⟩, rfl⟩)

/-- Test (balancing is over `R`, not `ℤ`): in `(ℤ × ℤ) ⊗_{ℤ × ℤ} (ℤ × ℤ)` the tensor of the
orthogonal idempotents `(1, 0) ⊗ (0, 1)` is zero (it is nonzero in `(ℤ × ℤ) ⊗_ℤ (ℤ × ℤ)`). -/
theorem tmul_orthogonal_idempotents :
    tmul (ℤ × ℤ) ((1, 0) : ℤ × ℤ) ((0, 1) : ℤ × ℤ) = 0 := by
  have h := tmul_op_smul (R := ℤ × ℤ) ((1, 0) : ℤ × ℤ) ((1, 0) : ℤ × ℤ) ((0, 1) : ℤ × ℤ)
  simp only [op_smul_eq_mul, smul_eq_mul, Prod.mk_mul_mk, mul_one, mul_zero] at h
  rw [h, Prod.mk_zero_zero]
  exact (Submodule.Quotient.mk_eq_zero _).2 (by rw [TensorProduct.tmul_zero]; exact zero_mem _)

/-- Test (recovers the classical answer): for every ring `R`, `R ⊗_R R ≅ R` by
`m ⊗ n ↦ m n`. -/
theorem exists_addEquiv_self (R : Type*) [Ring R] :
    ∃ e : BalancedTensorProduct R R R ≃+ R, ∀ m n : R, e (tmul R m n) = m * n := by
  let f := lift (R := R) (M := R) (N := R) (AddMonoidHom.mul)
    (fun m r n => by simp [mul_assoc])
  have hadd : ∀ a b : R, tmul R (1 : R) (a + b) = tmul R (1 : R) a + tmul R (1 : R) b :=
    fun a b => by simp only [tmul, TensorProduct.tmul_add, Submodule.Quotient.mk_add]
  refine ⟨⟨⟨f, (tmul R 1 ·), fun x => ?_, fun n => ?_⟩, map_add f⟩, fun m n => rfl⟩
  · refine Submodule.Quotient.induction_on _ x fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero =>
      change tmul R 1 (f 0) = _
      rw [map_zero, Submodule.Quotient.mk_zero]
      exact (Submodule.Quotient.mk_eq_zero _).2 (by rw [TensorProduct.tmul_zero]; exact zero_mem _)
    | tmul a b =>
      change tmul R (1 : R) (a * b) = tmul R a b
      have h := tmul_op_smul (R := R) (1 : R) a b
      simp only [op_smul_eq_mul, one_mul, smul_eq_mul] at h
      exact h.symm
    | add x y hx hy =>
      dsimp only at hx hy ⊢
      rw [Submodule.Quotient.mk_add, map_add, hadd, hx, hy]
  · change (1 : R) * n = n
    exact one_mul n

/-- Test (recovers Mathlib's tensor product): for a commutative ring `R` whose right action on
`M` is its left action (`IsCentralScalar`), `M ⊗_R N ≃+ M ⊗[R] N` by `m ⊗ n ↦ m ⊗ₜ n`. -/
theorem exists_addEquiv_tensorProduct (R : Type*) [CommRing R] (M N : Type*) [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Module R N] :
    ∃ e : BalancedTensorProduct R M N ≃+ M ⊗[R] N, ∀ m n, e (tmul R m n) = m ⊗ₜ[R] n := by
  let F : M →+ N →+ M ⊗[R] N :=
    AddMonoidHom.mk' (fun m => (TensorProduct.mk R M N m).toAddMonoidHom)
      (fun a b => by ext n; simp only [map_add, LinearMap.add_apply,
        LinearMap.toAddMonoidHom_coe, AddMonoidHom.add_apply])
  let f := lift (R := R) F (fun m r n => by
    change (op r • m) ⊗ₜ[R] n = m ⊗ₜ[R] (r • n)
    rw [op_smul_eq_smul, TensorProduct.smul_tmul])
  let G : M →+ N →+ BalancedTensorProduct R M N :=
    AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun n => tmul R m n)
      (fun a b => by simp only [tmul, TensorProduct.tmul_add, Submodule.Quotient.mk_add]))
      (fun a b => by ext n; simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply,
        tmul, TensorProduct.add_tmul, Submodule.Quotient.mk_add])
  let g := TensorProduct.liftAddHom (R := R) G (fun r m n => by
    change tmul R (r • m) n = tmul R m (r • n)
    rw [← op_smul_eq_smul, tmul_op_smul])
  refine ⟨⟨⟨f, g, fun x => ?_, fun y => ?_⟩, map_add f⟩, fun m n => rfl⟩
  · refine Submodule.Quotient.induction_on _ x fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
    | tmul a b => rfl
    | add x y hx hy =>
      rw [Submodule.Quotient.mk_add, map_add f, map_add g, hx, hy]
  · induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a b => rfl
    | add x y hx hy => rw [map_add g, map_add f, hx, hy]

end BalancedTensorProduct

namespace MonoidAlgebra

/-- Characterisation: in `LeftOfRight π M` the group element `g` acts as right multiplication
by `g⁻¹`, `g · z = z · g⁻¹`. -/
theorem of_smul_leftOfRight {π : Type*} [Group π] {M : Type*} [AddCommGroup M]
    [Module (MonoidAlgebra ℤ π)ᵐᵒᵖ M] (g : π) (z : M) :
    of ℤ π g • LeftOfRight.equiv π M z = LeftOfRight.equiv π M (op (of ℤ π g⁻¹) • z) := by
  change HopfAlgebra.antipodeAlgHomOp ℤ (MonoidAlgebra ℤ π) (of ℤ π g) • z = _
  simp only [HopfAlgebra.antipodeAlgHomOp_apply, of_apply, antipode_single,
    HopfAlgebra.antipode_one]
  rfl

/-- Test (right regular module): on `ℤ[π]` with right multiplication, the new left action is
`g · h = h g⁻¹`. -/
theorem of_smul_leftOfRight_of {π : Type*} [Group π] (g h : π) :
    of ℤ π g • LeftOfRight.equiv π (MonoidAlgebra ℤ π) (of ℤ π h) =
      LeftOfRight.equiv π (MonoidAlgebra ℤ π) (of ℤ π (h * g⁻¹)) := by
  rw [of_smul_leftOfRight, op_smul_eq_mul, ← map_mul]

end MonoidAlgebra

namespace Representation

/-- The generator `t` of `ℤ/2` as an element of `ℤ[ℤ/2]`. -/
local notation "τ" => MonoidAlgebra.of ℤ (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)

/-- On `ℤ₋` the generator of `ℤ/2` acts as multiplication by `-1`. -/
theorem intSign_generator_smul (x : IntSignModule) :
    intSign.asModuleEquiv (τ • x) = -intSign.asModuleEquiv x := by
  have h : zmodTwoSign (Multiplicative.ofAdd 1) = -1 := by decide
  rw [asModuleEquiv_map_smul, asAlgebraHom_of]
  simp [intSign, h, Units.smul_def]

/-- Characterisation: the norm element `1 + t` of `ℤ[ℤ/2]` annihilates `ℤ₋`. -/
theorem intSign_norm_smul (x : IntSignModule) : (1 + τ) • x = 0 := by
  apply intSign.asModuleEquiv.injective
  rw [add_smul, map_add, intSign_generator_smul, one_smul, add_neg_cancel, map_zero]

/-- On `ℤ₊` the generator of `ℤ/2` acts as the identity. -/
theorem intTrivial_generator_smul (x : IntTrivialModule) :
    (Representation.trivial ℤ (Multiplicative (ZMod 2)) ℤ).asModuleEquiv (τ • x) =
      (Representation.trivial ℤ (Multiplicative (ZMod 2)) ℤ).asModuleEquiv x := by
  rw [asModuleEquiv_map_smul, asAlgebraHom_of]
  simp

/-- Characterisation: the norm element `1 + t` of `ℤ[ℤ/2]` acts on `ℤ₊` as multiplication by
the augmentation `2`. -/
theorem intTrivial_norm_smul (x : IntTrivialModule) : (1 + τ) • x = 2 • x := by
  apply (Representation.trivial ℤ (Multiplicative (ZMod 2)) ℤ).asModuleEquiv.injective
  rw [add_smul, map_add, intTrivial_generator_smul, one_smul, two_smul, map_add]

end Representation
