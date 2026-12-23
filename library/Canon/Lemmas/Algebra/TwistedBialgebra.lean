import Canon.Algebra.TwistedBialgebra

/-!
# The twisted multiplication of a tensor square: basic lemmas

Values of `TwistedBialgebra.braiding` and `TwistedBialgebra.mul` on tensors of homogeneous
elements.
-/

open scoped TensorProduct DirectSum

namespace TwistedBialgebra

variable {R : Type*} [CommRing R] (q : Rˣ) {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ]
  (b : Γ →+ Γ →+ ℤ)
variable {B : Type*} [Ring B] [Algebra R B] (ℬ : Γ → Submodule R B) [GradedAlgebra ℬ]

/-- The twisted exchange on homogeneous elements: `y ⊗ x ↦ q ^ (-b μ ν) • x ⊗ y` for `y` of
degree `μ` and `x` of degree `ν`. -/
theorem braiding_tmul_of_mem {μ ν : Γ} {y x : B} (hy : y ∈ ℬ μ) (hx : x ∈ ℬ ν) :
    braiding q b ℬ (y ⊗ₜ[R] x) = ((q ^ (-b μ ν) : Rˣ) : R) • (x ⊗ₜ[R] y) := by
  have hy' : DirectSum.decomposeLinearEquiv ℬ y = DirectSum.lof R Γ (fun i => ℬ i) μ ⟨y, hy⟩ :=
    DirectSum.decompose_of_mem ℬ hy
  have hx' : DirectSum.decomposeLinearEquiv ℬ x = DirectSum.lof R Γ (fun i => ℬ i) ν ⟨x, hx⟩ :=
    DirectSum.decompose_of_mem ℬ hx
  simp only [braiding, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe, hy',
    hx', TensorProduct.directSum_lof_tmul_lof, DirectSum.toModule_lof, LinearMap.smul_apply,
    TensorProduct.comm_tmul, Submodule.subtype_apply]

/-- The twisted multiplication on pure tensors with homogeneous inner factors. -/
theorem mul_tmul_of_mem {μ ν : Γ} (x₁ : B) {x₂ x₁' : B} (x₂' : B) (h₂ : x₂ ∈ ℬ μ)
    (h₁' : x₁' ∈ ℬ ν) :
    mul q b ℬ (x₁ ⊗ₜ[R] x₂) (x₁' ⊗ₜ[R] x₂') =
      ((q ^ (-b μ ν) : Rˣ) : R) • ((x₁ * x₁') ⊗ₜ[R] (x₂ * x₂')) := by
  simp only [mul, TensorProduct.curry_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.tensorTensorTensorAssoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    braiding_tmul_of_mem q b ℬ h₂ h₁', TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    TensorProduct.tensorTensorTensorAssoc_symm_tmul, LinearMap.mul'_apply, smul_mul_assoc]

/-- A property of the elements of `B ⊗[R] B` holds for all of them if it holds for `0`, is
preserved by sums and holds for tensors of homogeneous elements. -/
theorem induction_of_mem {P : B ⊗[R] B → Prop} (h0 : P 0) (hadd : ∀ s t, P s → P t → P (s + t))
    (hmem : ∀ (μ ν : Γ) (x y : B), x ∈ ℬ μ → y ∈ ℬ ν → P (x ⊗ₜ[R] y)) (t : B ⊗[R] B) : P t := by
  induction t using TensorProduct.induction_on with
  | zero => exact h0
  | add s t hs ht => exact hadd s t hs ht
  | tmul x y =>
    induction x using DirectSum.Decomposition.inductionOn ℬ with
    | zero => rw [TensorProduct.zero_tmul]; exact h0
    | add x x' hx hx' => rw [TensorProduct.add_tmul]; exact hadd _ _ hx hx'
    | homogeneous x =>
      induction y using DirectSum.Decomposition.inductionOn ℬ with
      | zero => rw [TensorProduct.tmul_zero]; exact h0
      | add y y' hy hy' => rw [TensorProduct.tmul_add]; exact hadd _ _ hy hy'
      | homogeneous y => exact hmem _ _ _ _ x.2 y.2

/-- The twisted multiplication is associative. -/
theorem mul_assoc (s t u : B ⊗[R] B) :
    mul q b ℬ (mul q b ℬ s t) u = mul q b ℬ s (mul q b ℬ t u) := by
  induction s using induction_of_mem ℬ with
  | h0 => simp only [map_zero, LinearMap.zero_apply]
  | hadd s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | hmem μ₁ μ₂ x₁ x₂ hx₁ hx₂ =>
    induction t using induction_of_mem ℬ with
    | h0 => simp only [map_zero, LinearMap.zero_apply]
    | hadd t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
    | hmem ν₁ ν₂ y₁ y₂ hy₁ hy₂ =>
      induction u using induction_of_mem ℬ with
      | h0 => simp only [map_zero]
      | hadd u u' hu hu' => simp only [map_add, hu, hu']
      | hmem ρ₁ ρ₂ z₁ z₂ hz₁ hz₂ =>
        rw [mul_tmul_of_mem q b ℬ x₁ y₂ hx₂ hy₁, mul_tmul_of_mem q b ℬ y₁ z₂ hy₂ hz₁, map_smul,
          map_smul, LinearMap.smul_apply,
          mul_tmul_of_mem q b ℬ (x₁ * y₁) z₂ (SetLike.mul_mem_graded hx₂ hy₂) hz₁,
          mul_tmul_of_mem q b ℬ x₁ (y₂ * z₂) hx₂ (SetLike.mul_mem_graded hy₁ hz₁), smul_smul,
          smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, map_add, map_add,
          AddMonoidHom.add_apply, _root_.mul_assoc, _root_.mul_assoc]
        congr 3
        ring

/-- The tensor `1 ⊗ 1` is a left unit for the twisted multiplication. -/
theorem one_mul (t : B ⊗[R] B) : mul q b ℬ (1 ⊗ₜ[R] 1) t = t := by
  induction t using induction_of_mem ℬ with
  | h0 => simp only [map_zero]
  | hadd t t' ht ht' => simp only [map_add, ht, ht']
  | hmem μ ν x y hx hy =>
    rw [mul_tmul_of_mem q b ℬ 1 y SetLike.GradedOne.one_mem hx, map_zero,
      AddMonoidHom.zero_apply, neg_zero, zpow_zero, Units.val_one, one_smul, _root_.one_mul,
      _root_.one_mul]

/-- The tensor `1 ⊗ 1` is a right unit for the twisted multiplication. -/
theorem mul_one (t : B ⊗[R] B) : mul q b ℬ t (1 ⊗ₜ[R] 1) = t := by
  induction t using induction_of_mem ℬ with
  | h0 => simp only [map_zero, LinearMap.zero_apply]
  | hadd t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
  | hmem μ ν x y hx hy =>
    rw [mul_tmul_of_mem q b ℬ x 1 hy SetLike.GradedOne.one_mem, map_zero, neg_zero, zpow_zero,
      Units.val_one, one_smul, _root_.mul_one, _root_.mul_one]

/-- For `q = 1` the twisted multiplication is the multiplication of the tensor product of
algebras. -/
theorem mul_eq_mul_of_eq_one (s t : B ⊗[R] B) : mul 1 b ℬ s t = s * t := by
  induction s using induction_of_mem ℬ with
  | h0 => simp only [map_zero, LinearMap.zero_apply, zero_mul]
  | hadd s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs', add_mul]
  | hmem μ₁ μ₂ x₁ x₂ hx₁ hx₂ =>
    induction t using induction_of_mem ℬ with
    | h0 => simp only [map_zero, mul_zero]
    | hadd t t' ht ht' => simp only [map_add, ht, ht', mul_add]
    | hmem ν₁ ν₂ y₁ y₂ hy₁ hy₂ =>
      rw [mul_tmul_of_mem 1 b ℬ x₁ y₂ hx₂ hy₁, one_zpow, Units.val_one, one_smul,
        Algebra.TensorProduct.tmul_mul_tmul]

/-- For the zero pairing the twisted multiplication is the multiplication of the tensor product
of algebras. -/
theorem mul_eq_mul_of_pairing_eq_zero (s t : B ⊗[R] B) : mul q 0 ℬ s t = s * t := by
  induction s using induction_of_mem ℬ with
  | h0 => simp only [map_zero, LinearMap.zero_apply, zero_mul]
  | hadd s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs', add_mul]
  | hmem μ₁ μ₂ x₁ x₂ hx₁ hx₂ =>
    induction t using induction_of_mem ℬ with
    | h0 => simp only [map_zero, mul_zero]
    | hadd t t' ht ht' => simp only [map_add, ht, ht', mul_add]
    | hmem ν₁ ν₂ y₁ y₂ hy₁ hy₂ =>
      rw [mul_tmul_of_mem q 0 ℬ x₁ y₂ hx₂ hy₁, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply,
        neg_zero, zpow_zero, Units.val_one, one_smul, Algebra.TensorProduct.tmul_mul_tmul]

omit [DecidableEq Γ] [GradedAlgebra ℬ] in
/-- A tensor of homogeneous elements of degrees `μ` and `ν` lies in the part of degree `μ + ν`
of the tensor square. -/
theorem tmul_mem_iSup_range {μ ν ρ : Γ} (h : μ + ν = ρ) {x y : B} (hx : x ∈ ℬ μ)
    (hy : y ∈ ℬ ν) :
    x ⊗ₜ[R] y ∈ ⨆ p : {p : Γ × Γ // p.1 + p.2 = ρ},
      LinearMap.range (TensorProduct.map (ℬ p.1.1).subtype (ℬ p.1.2).subtype) :=
  Submodule.mem_iSup_of_mem ⟨(μ, ν), h⟩
    ⟨(⟨x, hx⟩ : ℬ μ) ⊗ₜ[R] (⟨y, hy⟩ : ℬ ν), by
      rw [TensorProduct.map_tmul, Submodule.subtype_apply, Submodule.subtype_apply]⟩

end TwistedBialgebra
