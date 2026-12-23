import Canon.Algebra.Lie.Representation.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NoncommRing

/-!
# Tests for `LieAlgebra.Representation`

* `equivLieHom`: representations are Mathlib's Lie algebra homomorphisms `g →ₗ⁅k⁆ Module.End k V`;
* `ofLieModule`, `lieRingModule`, `lieModule`: representations on `V` and `g`-module structures on
  `V` determine each other;
* examples: the adjoint representation, the defining representation of `n × n` matrices on `n → k`
  and its dual `A ↦ -Aᵀ`, with values for `sl₂`-type matrices;
* a non-example: `A ↦ Aᵀ` reverses brackets and is not a representation.
-/

namespace LieAlgebra.Representation

section General

attribute [local instance] LieRing.ofAssociativeRing

variable {k g V : Type*} [Field k] [LieRing g] [LieAlgebra k g] [AddCommGroup V] [Module k V]

/-- The law on vectors: `ρ ⁅x, y⁆ v = ρ x (ρ y v) - ρ y (ρ x v)`. -/
theorem map_lie_apply (ρ : Representation k g V) (x y : g) (v : V) :
    ρ.toLinearMap ⁅x, y⁆ v = ρ.toLinearMap x (ρ.toLinearMap y v) -
      ρ.toLinearMap y (ρ.toLinearMap x v) := by
  rw [ρ.map_lie']
  rfl

/-- A representation is antisymmetric on brackets: `ρ ⁅x, y⁆ = -ρ ⁅y, x⁆`. -/
theorem map_lie_skew (ρ : Representation k g V) (x y : g) :
    ρ.toLinearMap ⁅x, y⁆ = -ρ.toLinearMap ⁅y, x⁆ := by
  rw [ρ.map_lie', ρ.map_lie', neg_sub]

/-- The law in bracket form: `ρ ⁅x, y⁆ = ⁅ρ x, ρ y⁆` for the commutator bracket of operators. -/
theorem map_lie_eq_bracket (ρ : Representation k g V) (x y : g) :
    ρ.toLinearMap ⁅x, y⁆ = ⁅ρ.toLinearMap x, ρ.toLinearMap y⁆ :=
  ρ.map_lie' x y

/-- Two representations with the same linear map are equal. -/
theorem ext_toLinearMap {ρ σ : Representation k g V} (h : ρ.toLinearMap = σ.toLinearMap) :
    ρ = σ := by
  cases ρ; cases σ; cases h; rfl

/-- A representation as a homomorphism of Lie algebras into `gl(V) = Module.End k V` with the
commutator bracket. -/
def toLieHom (ρ : Representation k g V) : g →ₗ⁅k⁆ Module.End k V :=
  { ρ.toLinearMap with map_lie' := fun {x y} => ρ.map_lie' x y }

/-- A homomorphism of Lie algebras into `gl(V)` as a representation. -/
def ofLieHom (f : g →ₗ⁅k⁆ Module.End k V) : Representation k g V :=
  ⟨f.toLinearMap, fun x y => f.map_lie x y⟩

/-- Representations of `g` on `V` are exactly the Lie algebra homomorphisms `g → gl(V)`. -/
def equivLieHom : Representation k g V ≃ (g →ₗ⁅k⁆ Module.End k V) where
  toFun := toLieHom
  invFun := ofLieHom
  left_inv _ := rfl
  right_inv _ := rfl

theorem equivLieHom_apply (ρ : Representation k g V) (x : g) :
    equivLieHom ρ x = ρ.toLinearMap x :=
  rfl

/-- A `g`-module `V` gives the representation `x ↦ (v ↦ ⁅x, v⁆)`. -/
def ofLieModule [LieRingModule g V] [LieModule k g V] : Representation k g V :=
  ofLieHom (LieModule.toEnd k g V)

theorem ofLieModule_apply [LieRingModule g V] [LieModule k g V] (x : g) (v : V) :
    (ofLieModule : Representation k g V).toLinearMap x v = ⁅x, v⁆ :=
  rfl

/-- A representation makes `V` a module over the Lie ring `g`, with `⁅x, v⁆ = ρ x v`. -/
@[reducible]
def lieRingModule (ρ : Representation k g V) : LieRingModule g V :=
  LieRingModule.compLieHom V ρ.toLieHom

theorem lieRingModule_bracket (ρ : Representation k g V) (x : g) (v : V) :
    ρ.lieRingModule.toBracket.bracket x v = ρ.toLinearMap x v :=
  rfl

/-- With that bracket `V` is a Lie module over the Lie algebra `g`. -/
theorem lieModule (ρ : Representation k g V) : @LieModule k g V _ _ _ _ _ ρ.lieRingModule :=
  LieModule.compLieHom V ρ.toLieHom

/-- The module structure of a representation gives the representation back. -/
theorem ofLieModule_lieRingModule (ρ : Representation k g V) :
    @ofLieModule k g V _ _ _ _ _ ρ.lieRingModule ρ.lieModule = ρ :=
  rfl

/-- The adjoint representation of `g` on itself, `x ↦ ⁅x, ·⁆`. -/
def adjoint : Representation k g g :=
  ofLieHom (LieAlgebra.ad k g)

theorem adjoint_apply (x y : g) : (adjoint : Representation k g g).toLinearMap x y = ⁅x, y⁆ :=
  rfl

/-- The law of the adjoint representation is the Jacobi identity. -/
theorem adjoint_map_lie_apply (x y z : g) :
    (adjoint : Representation k g g).toLinearMap ⁅x, y⁆ z = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ :=
  map_lie_apply _ x y z

/-- The zero map is a representation, the trivial one. -/
def trivial : Representation k g V :=
  ⟨0, fun x y => by simp⟩

theorem trivial_apply (x : g) (v : V) : (trivial : Representation k g V).toLinearMap x v = 0 :=
  rfl

/-- In a representation on a line, every bracket acts by zero, since operators on a line
commute. -/
theorem map_lie_eq_zero_of_commute (ρ : Representation k g V)
    (h : ∀ a b : Module.End k V, a * b = b * a) (x y : g) : ρ.toLinearMap ⁅x, y⁆ = 0 := by
  rw [ρ.map_lie', h, sub_self]

end General

section Matrix

attribute [local instance] LieRing.ofAssociativeRing

variable (k : Type*) [Field k] (n : Type*) [Fintype n] [DecidableEq n]

/-- The defining representation of the Lie algebra of `n × n` matrices on `n → k`: a matrix acts
by multiplication on column vectors. -/
noncomputable def matrixStd : Representation k (Matrix n n k) (n → k) :=
  ⟨(Matrix.toLin' : Matrix n n k ≃ₗ[k] _).toLinearMap, fun A B => by
    simp only [LinearEquiv.coe_coe, Ring.lie_def, map_sub, Matrix.toLin'_mul]
    rfl⟩

theorem matrixStd_apply (A : Matrix n n k) (v : n → k) :
    (matrixStd k n).toLinearMap A v = A.mulVec v :=
  rfl

/-- The dual of the defining representation: a matrix acts by minus its transpose. -/
noncomputable def matrixDual : Representation k (Matrix n n k) (n → k) :=
  ⟨(Matrix.toLin' : Matrix n n k ≃ₗ[k] _).toLinearMap ∘ₗ
      (-(Matrix.transposeLinearEquiv n n k k).toLinearMap), fun A B => by
    have h : -(⁅A, B⁆).transpose =
        (-A.transpose) * (-B.transpose) - (-B.transpose) * (-A.transpose) := by
      rw [Ring.lie_def, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
      noncomm_ring
    change Matrix.toLin' (-(⁅A, B⁆).transpose) =
      Matrix.toLin' (-A.transpose) * Matrix.toLin' (-B.transpose) -
        Matrix.toLin' (-B.transpose) * Matrix.toLin' (-A.transpose)
    rw [h, map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul]
    rfl⟩

theorem matrixDual_apply (A : Matrix n n k) (v : n → k) :
    (matrixDual k n).toLinearMap A v = -(A.transpose.mulVec v) := by
  change Matrix.toLin' (-A.transpose) v = _
  rw [Matrix.toLin'_apply, Matrix.neg_mulVec]

end Matrix

section Values

attribute [local instance] LieRing.ofAssociativeRing

/-- In the defining representation of `2 × 2` rational matrices the raising matrix sends the second
basis vector to the first. -/
theorem matrixStd_raise :
    (matrixStd ℚ (Fin 2)).toLinearMap !![0, 1; 0, 0] ![0, 1] = ![1, 0] := by
  rw [matrixStd_apply]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The bracket of the raising and lowering matrices acts as `diag(1, -1)`. -/
theorem matrixStd_lie_raise_lower (v : Fin 2 → ℚ) :
    (matrixStd ℚ (Fin 2)).toLinearMap ⁅(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ), !![0, 0; 1, 0]⁆ v =
      ![v 0, -v 1] := by
  rw [matrixStd_apply, Ring.lie_def]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The transpose `A ↦ Aᵀ` reverses brackets, so it is not a representation of the `2 × 2`
matrices on the plane. -/
theorem transpose_not_representation :
    ¬ ∃ ρ : Representation ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ),
      ∀ A : Matrix (Fin 2) (Fin 2) ℚ, ρ.toLinearMap A = Matrix.toLin' A.transpose := by
  rintro ⟨ρ, h⟩
  have key := ρ.map_lie' !![0, 1; 0, 0] !![0, 0; 1, 0]
  rw [h, h, h] at key
  have key2 := congrFun (LinearMap.congr_fun key ![1, 0]) 0
  simp [Matrix.toLin'_apply, Ring.lie_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.mul_apply] at key2
  norm_num at key2

end Values

end LieAlgebra.Representation
