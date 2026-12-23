import Canon.AlgebraicTopology.Spectrum.Diagram.Module
import Canon.AlgebraicTopology.Spectrum.Diagram.Module.Sanity
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

open CategoryTheory MonoidalCategory MonObj

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Diagram.Module

/-- The monoid `(M₂(ℤ), ·)` of `2 × 2` integer matrices, as a monoid in `Type`. -/
noncomputable abbrev matMon : Mon (Type) :=
  MonTypeEquivalenceMon.inverse.obj (MonCat.of (Matrix (Fin 2) (Fin 2) ℤ))

/-- The scalar matrices `n ↦ n • 1 : (ℕ, ·) ⟶ (M₂(ℤ), ·)`. -/
noncomputable def scalarMap : DiagramModuleSanity.natMon.X ⟶ matMon.X :=
  ↾fun n : ℕ => show Matrix (Fin 2) (Fin 2) ℤ from (n : ℤ) • 1

/-- Scalar matrices multiply as their scalars. -/
theorem scalar_mul (m n : ℕ) : (((m * n : ℕ) : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) =
    ((m : ℤ) • 1) * ((n : ℤ) • 1) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Nat.cast_mul, mul_comm]

/-- Scalar matrices are central. -/
theorem scalar_comm (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ((n : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) * A = A * ((n : ℤ) • 1) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

/-- The `2 × 2` integer matrices as an algebra over the commutative monoid `(ℕ, ·)` in `(Type, ×)`,
with unit the scalar matrices `n ↦ n • 1` (central, and a map of monoids); the algebra is not
commutative. -/
noncomputable def matrixAlgObj : AlgObj DiagramModuleSanity.natMon.X matMon.X where
  unit := scalarMap
  isMonHom :=
    ⟨by ext ⟨⟩; change ((1 : ℕ) : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1; simp,
     by
      ext ⟨m, n⟩
      exact scalar_mul m n⟩
  central := by
    ext ⟨n, A⟩
    exact scalar_comm n A

section FSP

variable (M : Type) [Monoid M]

/-- The `D`-space `d ↦ M × d` of `Type`, `M` a monoid. -/
def monoidRingSpace : Type ⥤ Type where
  obj d := M × d
  map f := ↾(Prod.map id f)

/-- The monoid ring `S[M]` of a monoid `M` as a `D`-FSP over the identity functor of `(Type, ×)`:
`X(d) = M × d`, unit `x ↦ (1, x)`, product `((m, x), (n, y)) ↦ (m n, (x, y))`. -/
def monoidRingFSP : FunctorWithSmashProduct (𝟭 (Type)) where
  X := monoidRingSpace M
  unit := { app d := ↾fun x : d => ((1 : M), x) }
  mul d e := ↾fun p : (M × d) × (M × e) => (p.1.1 * p.2.1, (p.1.2, p.2.2))
  mul_naturality_left := by
    intro d d' f e
    ext ⟨⟨m, x⟩, n, y⟩
    rfl
  mul_naturality_right := by
    intro d e e' g
    ext ⟨⟨m, x⟩, n, y⟩
    rfl
  mul_one := by
    intro d
    ext ⟨⟨m, x⟩, ⟨⟩⟩
    exact Prod.ext (_root_.mul_one m) rfl
  unit_tensor := by
    intro d e
    ext ⟨x, y⟩
    exact Prod.ext ((_root_.mul_one (1 : M)).symm) rfl
  mul_assoc := by
    intro d e f
    ext ⟨⟨⟨m, x⟩, n, y⟩, k, z⟩
    exact Prod.ext (_root_.mul_assoc m n k) rfl
  unit_central := by
    intro d e
    ext ⟨x, m, y⟩
    exact Prod.ext ((_root_.one_mul m).trans (_root_.mul_one m).symm) rfl

end FSP

/-- The monoid ring `S[M₂(ℤ)]`: the `D`-FSP `d ↦ M₂(ℤ) × d` over the identity functor of
`(Type, ×)`, a non-commutative `D`-FSP. -/
def matrixRingFSP : FunctorWithSmashProduct (𝟭 (Type)) :=
  monoidRingFSP (Matrix (Fin 2) (Fin 2) ℤ)

/-- `S[M₂(ℤ)]` is not commutative. -/
theorem matrixRingFSP_not_commutative : ¬ matrixRingFSP.IsCommutative := by
  intro h
  have h1 := congrArg Prod.fst (ConcreteCategory.congr_hom (CC := fun X ↦ X) (h PUnit PUnit)
    ((!![0, 1; 0, 0], PUnit.unit), (!![0, 0; 1, 0], PUnit.unit)))
  have h2 := congrFun (congrFun h1 0) 0
  revert h2
  decide

end HT.Witnesses.AlgebraicTopology.Spectrum.Diagram.Module

