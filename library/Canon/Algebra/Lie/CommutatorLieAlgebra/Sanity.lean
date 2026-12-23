import Canon.Algebra.Lie.CommutatorLieAlgebra
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases

/-!
# Tests for the commutator Lie algebra

The bracket is `x * y - y * x`, the module structure is that of the algebra, and the Lie algebra
laws hold.  For algebras with a unit the structure is Mathlib's.

Read through the Lie algebra structure: the adjoint action is the commutator, the centre consists
of the elements that commute with everything, so that `L(B)` is abelian exactly when `B` is
commutative, and homomorphisms of algebras without unit are homomorphisms of Lie algebras.

Examples.  In the algebra of `2 × 2` rational matrices `⁅E₁₂, E₂₁⁆ = E₁₁ - E₂₂`.  The strictly
upper triangular `3 × 3` rational matrices form an algebra without unit; in its commutator Lie
algebra `⁅E₁₂, E₂₃⁆ = E₁₃`, the centre contains `E₁₃` and is not everything: it is the Heisenberg
Lie algebra.
-/

namespace CommutatorLieAlgebraSanity

section General

variable (A B : Type*) [CommRing A] [NonUnitalRing B] [Module A B] [IsScalarTower A B B]
  [SMulCommClass A B B]

attribute [local instance] commutatorLieRing commutatorLieAlgebra

/-- The bracket of the commutator Lie algebra is the commutator. -/
theorem lie_eq (x y : B) : ⁅x, y⁆ = x * y - y * x :=
  rfl

/-- The additive group of the commutator Lie ring is that of the ring. -/
theorem toAddCommGroup_eq :
    (commutatorLieRing B).toAddCommGroup = NonUnitalNonAssocRing.toAddCommGroup :=
  rfl

/-- The module underlying the commutator Lie algebra is the module underlying the algebra. -/
theorem toModule_eq : (commutatorLieAlgebra A B).toModule = ‹Module A B› :=
  rfl

/-- The bracket is alternating. -/
theorem lie_self' (x : B) : ⁅x, x⁆ = 0 :=
  lie_self x

/-- The bracket is antisymmetric. -/
theorem lie_skew' (x y : B) : ⁅x, y⁆ = -⁅y, x⁆ :=
  (lie_skew x y).symm

/-- The bracket satisfies the Jacobi identity. -/
theorem jacobi (x y z : B) : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 :=
  lie_jacobi x y z

/-- The bracket is linear over `A` in the first variable. -/
theorem smul_lie' (a : A) (x y : B) : ⁅a • x, y⁆ = a • ⁅x, y⁆ :=
  smul_lie a x y

/-- The bracket is linear over `A` in the second variable. -/
theorem lie_smul' (a : A) (x y : B) : ⁅x, a • y⁆ = a • ⁅x, y⁆ :=
  lie_smul a x y

/-- Two elements commute exactly when their bracket vanishes. -/
theorem lie_eq_zero_iff (x y : B) : ⁅x, y⁆ = 0 ↔ x * y = y * x :=
  sub_eq_zero

/-- The adjoint action of the commutator Lie algebra `L(B)` is the commutator of `B`. -/
theorem ad_apply (x y : B) : LieAlgebra.ad A B x y = x * y - y * x :=
  rfl

/-- An element lies in the centre of `L(B)` exactly when it commutes with every element of
`B`. -/
theorem mem_center_iff (x : B) : x ∈ LieAlgebra.center A B ↔ ∀ y : B, x * y = y * x := by
  rw [LieModule.mem_maxTrivSubmodule]
  exact forall_congr' fun y => by
    rw [show ⁅y, x⁆ = y * x - x * y from rfl, sub_eq_zero, eq_comm]

/-- The commutator Lie algebra `L(B)` is abelian, in the sense that its centre is everything,
exactly when `B` is commutative. -/
theorem center_eq_top_iff : LieAlgebra.center A B = ⊤ ↔ ∀ x y : B, x * y = y * x := by
  rw [eq_top_iff]
  constructor
  · intro h x
    exact (mem_center_iff A B x).1 (h (LieSubmodule.mem_top x))
  · intro h x _
    exact (mem_center_iff A B x).2 (h x)

/-- A homomorphism of associative algebras without unit is a homomorphism of their commutator
Lie algebras. -/
theorem exists_lieHom (C : Type*) [NonUnitalRing C] [Module A C] [IsScalarTower A C C]
    [SMulCommClass A C C] (f : B →ₙₐ[A] C) : ∃ φ : B →ₗ⁅A⁆ C, ∀ x, φ x = f x :=
  ⟨{ toFun := f
     map_add' := map_add f
     map_smul' := map_smul f
     map_lie' := fun {x y} => by
       change f (x * y - y * x) = f x * f y - f y * f x
       rw [map_sub, map_mul, map_mul] }, fun _ => rfl⟩

end General

/-- For a ring with a unit the commutator Lie ring is Mathlib's `LieRing.ofAssociativeRing`. -/
theorem commutatorLieRing_eq (B : Type*) [Ring B] :
    commutatorLieRing B = LieRing.ofAssociativeRing :=
  rfl

section Matrices

attribute [local instance] commutatorLieRing commutatorLieAlgebra

/-- For an algebra with a unit the commutator Lie algebra is Mathlib's
`LieAlgebra.ofAssociativeAlgebra`. -/
theorem commutatorLieAlgebra_eq (A B : Type*) [CommRing A] [Ring B] [Algebra A B] :
    commutatorLieAlgebra A B = LieAlgebra.ofAssociativeAlgebra :=
  rfl

/-- In the commutator Lie algebra of the `2 × 2` rational matrices `⁅E₁₂, E₂₁⁆ = E₁₁ - E₂₂`. -/
theorem lie_single_single :
    ⁅(Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ),
        (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ)⁆ =
      Matrix.single 0 0 1 - Matrix.single 1 1 1 := by
  rw [lie_eq, Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one]

/-- The commutator Lie algebra of the `2 × 2` rational matrices is not abelian. -/
theorem lie_single_single_ne_zero :
    ⁅(Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ),
        (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ)⁆ ≠ 0 := by
  rw [lie_single_single]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.single] at h00

/-- The commutator Lie algebra of a commutative algebra is abelian. -/
theorem lie_eq_zero_of_comm (B : Type*) [NonUnitalCommRing B] (x y : B) : ⁅x, y⁆ = 0 :=
  sub_eq_zero.2 (mul_comm x y)

/-- An algebra without unit: in the subalgebra of the `3 × 3` rational matrices generated, as an
algebra without unit, by the matrix units `E₁₂` and `E₂₃`, the bracket of the two generators is
`E₁₃`.  Its commutator Lie algebra is the Heisenberg Lie algebra. -/
theorem lie_adjoin_single_single
    (x y : NonUnitalAlgebra.adjoin ℚ
      {(Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) ℚ), Matrix.single 1 2 1})
    (hx : (x : Matrix (Fin 3) (Fin 3) ℚ) = Matrix.single 0 1 1)
    (hy : (y : Matrix (Fin 3) (Fin 3) ℚ) = Matrix.single 1 2 1) :
    ((⁅x, y⁆ : NonUnitalAlgebra.adjoin ℚ
      {(Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) ℚ), Matrix.single 1 2 1}) :
        Matrix (Fin 3) (Fin 3) ℚ) = Matrix.single 0 2 1 := by
  rw [lie_eq, NonUnitalSubalgebra.coe_sub, NonUnitalSubalgebra.coe_mul,
    NonUnitalSubalgebra.coe_mul, hx, hy, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne (h := by decide), sub_zero, mul_one]

/-- The same through the Lie algebra structure: in the commutator Lie algebra of the `2 × 2`
rational matrices, the adjoint action of `E₁₂` sends `E₂₁` to `E₁₁ - E₂₂`. -/
theorem ad_single_single :
    @LieAlgebra.ad ℚ (Matrix (Fin 2) (Fin 2) ℚ) _ (commutatorLieRing _)
        (commutatorLieAlgebra ℚ _) (Matrix.single 0 1 1) (Matrix.single 1 0 1) =
      Matrix.single 0 0 1 - Matrix.single 1 1 1 :=
  lie_single_single

/-- The strictly upper triangular `3 × 3` rational matrices: an associative algebra over `ℚ`
which has no unit. -/
def strictUpper : NonUnitalSubalgebra ℚ (Matrix (Fin 3) (Fin 3) ℚ) where
  carrier := {M | ∀ i j, j ≤ i → M i j = 0}
  add_mem' := fun {M N} hM hN i j h => by rw [Matrix.add_apply, hM i j h, hN i j h, add_zero]
  zero_mem' := fun _ _ _ => rfl
  mul_mem' := fun {M N} hM hN i j h => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases le_or_gt k i with hk | hk
    · rw [hM i k hk, zero_mul]
    · rw [hN k j (h.trans hk.le), mul_zero]
  smul_mem' := fun c {M} hM i j h => by rw [Matrix.smul_apply, hM i j h, smul_zero]

/-- The matrix unit `E₁₂`, as an element of the algebra of strictly upper triangular matrices. -/
def e₁₂ : strictUpper := ⟨Matrix.single 0 1 1, fun i j h => by
  fin_cases i <;> fin_cases j <;> simp_all [Matrix.single]⟩

/-- The matrix unit `E₂₃`, as an element of the algebra of strictly upper triangular matrices. -/
def e₂₃ : strictUpper := ⟨Matrix.single 1 2 1, fun i j h => by
  fin_cases i <;> fin_cases j <;> simp_all [Matrix.single]⟩

/-- The matrix unit `E₁₃`, as an element of the algebra of strictly upper triangular matrices. -/
def e₁₃ : strictUpper := ⟨Matrix.single 0 2 1, fun i j h => by
  fin_cases i <;> fin_cases j <;> simp_all [Matrix.single]⟩

/-- An algebra without unit.  The algebra of strictly upper triangular matrices has no unit, not
even a left unit, and in its commutator Lie algebra the adjoint action of `E₁₂` sends `E₂₃` to
`E₁₃`. -/
theorem not_exists_unit_and_ad_e₁₂_e₂₃ :
    (¬ ∃ e : strictUpper, ∀ x : strictUpper, e * x = x) ∧
      LieAlgebra.ad ℚ strictUpper e₁₂ e₂₃ = e₁₃ := by
  constructor
  · rintro ⟨e, he⟩
    have h := congrArg (fun x : strictUpper => (x : Matrix (Fin 3) (Fin 3) ℚ) 0 1) (he e₁₂)
    have h0 : ∀ k,
        (e : Matrix (Fin 3) (Fin 3) ℚ) 0 k * (e₁₂ : Matrix (Fin 3) (Fin 3) ℚ) k 1 = 0 := by
      intro k
      fin_cases k
      · have := e.2 0 0 le_rfl
        simp_all
      · simp [e₁₂, Matrix.single]
      · simp [e₁₂, Matrix.single]
    simp only [NonUnitalSubalgebra.coe_mul, Matrix.mul_apply, h0, Finset.sum_const_zero] at h
    simp [e₁₂, Matrix.single] at h
  · apply Subtype.ext
    change (e₁₂ : Matrix (Fin 3) (Fin 3) ℚ) * e₂₃ - e₂₃ * e₁₂ = e₁₃
    simp only [e₁₂, e₂₃, e₁₃]
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne (h := by decide), sub_zero,
      mul_one]

/-- The adjoint action of `E₁₂` on the commutator Lie algebra of the strictly upper triangular
matrices is not zero. -/
theorem ad_e₁₂_ne_zero : LieAlgebra.ad ℚ strictUpper e₁₂ ≠ 0 := by
  intro h
  have h1 := not_exists_unit_and_ad_e₁₂_e₂₃.2
  rw [h, LinearMap.zero_apply] at h1
  have h2 := congrArg (fun x : strictUpper => (x : Matrix (Fin 3) (Fin 3) ℚ) 0 2) h1
  simp [e₁₃, Matrix.single] at h2

/-- The commutator Lie algebra of the strictly upper triangular matrices is the Heisenberg Lie
algebra: it is not abelian, and `E₁₃` lies in its centre. -/
theorem center_strictUpper :
    LieAlgebra.center ℚ strictUpper ≠ ⊤ ∧ e₁₃ ∈ LieAlgebra.center ℚ strictUpper := by
  constructor
  · intro h
    have h1 : e₂₃ ∈ LieAlgebra.center ℚ strictUpper := h ▸ LieSubmodule.mem_top _
    rw [LieModule.mem_maxTrivSubmodule] at h1
    have h2 := h1 e₁₂
    have h3 : (⁅e₁₂, e₂₃⁆ : strictUpper) = e₁₃ := not_exists_unit_and_ad_e₁₂_e₂₃.2
    rw [h3] at h2
    have h4 := congrArg (fun x : strictUpper => (x : Matrix (Fin 3) (Fin 3) ℚ) 0 2) h2
    simp [e₁₃, Matrix.single] at h4
  · rw [LieModule.mem_maxTrivSubmodule]
    intro x
    apply Subtype.ext
    change (x : Matrix (Fin 3) (Fin 3) ℚ) * e₁₃ - e₁₃ * x = 0
    have hx := x.2
    ext i j
    simp only [e₁₃, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three,
      Matrix.single]
    have h00 := hx 0 0 le_rfl
    have h10 := hx 1 0 (by decide)
    have h20 := hx 2 0 (by decide)
    have h22 := hx 2 2 le_rfl
    have h21 := hx 2 1 (by decide)
    fin_cases i <;> fin_cases j <;> simp_all

end Matrices

end CommutatorLieAlgebraSanity
