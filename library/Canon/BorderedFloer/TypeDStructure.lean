/-
Type D structures over a differential algebra.
-/
import Canon.BorderedFloer.GroundedAlgebra
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Type D structures

A type D structure with a finite set of generators, each in one idempotent of the ground ring, is
a matrix `δ` over the algebra: the entry at `(x, y)` is the coefficient of `y` in `δ¹ x`.
Morphisms and homotopies are matrices too, and composites are products of matrices in the order
of application.

## Main definitions

* `BorderedFloer.TypeDStructure D`: type D structures over `D`.
* `BorderedFloer.TypeDStructure.iterate`: the maps `δ_k`.
* `BorderedFloer.TypeDStructure.IsBounded`: bounded type D structures.
* `BorderedFloer.TypeDStructure.IsMorphism`, `BorderedFloer.TypeDStructure.IsHomotopic`,
  `BorderedFloer.TypeDStructure.IsHomotopyEquivalent`: morphisms, homotopy, homotopy equivalence.
-/

open scoped TensorProduct

namespace BorderedFloer

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]

/-- A type D structure over the differential algebra `D`: finitely many generators, each in one
idempotent of the ground ring, and a matrix over the algebra compatible with the idempotents such
that `(μ₂ ⊗ 1)(1 ⊗ δ)δ + (μ₁ ⊗ 1)δ` vanishes.

See more: lot-bordered-heegaard-floer p.17
Convention: over a dg algebra over `F₂^I`, ungraded and finite dimensional, presented by a basis adapted to the idempotents. -/
structure TypeDStructure (D : GroundedDGA A I) where
  /-- The generators. -/
  Gen : Type
  [fintype : Fintype Gen]
  [decidableEq : DecidableEq Gen]
  /-- The idempotent of a generator. -/
  idem : Gen → I
  /-- At `(x, y)`: the coefficient of `y` in `δ¹ x`. -/
  δ : Matrix Gen Gen A
  /-- The coefficient of `y` in `δ¹ x` lies in `ι(x) A ι(y)`. -/
  idem_mul_δ_mul_idem : ∀ x y, D.ι (idem x) * δ x y * D.ι (idem y) = δ x y
  /-- The structure equation. -/
  relation : δ * δ + δ.map D.d = 0

namespace TypeDStructure

variable {D : GroundedDGA A I}

instance (N : TypeDStructure D) : Fintype N.Gen := N.fintype

instance (N : TypeDStructure D) : DecidableEq N.Gen := N.decidableEq

/-- The coefficient of `y` in `δ_k x`: the sum over the paths of length `k` from `x` to `y` of
the tensor products of the coefficients along them.

See more: lot-bordered-heegaard-floer p.18
Convention: read in the tensor power over `F₂`, which contains the tensor power over the ground ring as the span of the composable tensors. -/
noncomputable def iterate (N : TypeDStructure D) (k : ℕ) (x y : N.Gen) : ⨂[ZMod 2] _ : Fin k, A :=
  ∑ w : Fin (k + 1) → N.Gen, if w 0 = x ∧ w (Fin.last k) = y then
    PiTensorProduct.tprod (ZMod 2) fun j => N.δ (w j.castSucc) (w j.succ) else 0

/-- The type D structure is bounded: `δ_k x` vanishes for all sufficiently large `k`.

See more: lot-bordered-heegaard-floer p.18 -/
def IsBounded (N : TypeDStructure D) : Prop :=
  ∀ x, ∃ n, ∀ k, n ≤ k → ∀ y, N.iterate k x y = 0

/-- The matrix is a map of modules over the ground ring from the generators of `N` to the algebra
tensor those of `N'`. -/
def IsCompatible (N N' : TypeDStructure D) (f : Matrix N.Gen N'.Gen A) : Prop :=
  ∀ x y, D.ι (N.idem x) * f x y * D.ι (N'.idem y) = f x y

/-- The boundary of a map between two type D structures. -/
def boundary (N N' : TypeDStructure D) (f : Matrix N.Gen N'.Gen A) : Matrix N.Gen N'.Gen A :=
  N.δ * f + f * N'.δ + f.map D.d

/-- The matrix is a morphism of type D structures from `N` to `N'`.

See more: lot-bordered-heegaard-floer p.17 -/
def IsMorphism (N N' : TypeDStructure D) (f : Matrix N.Gen N'.Gen A) : Prop :=
  IsCompatible N N' f ∧ boundary N N' f = 0

/-- The identity morphism. -/
def identity (N : TypeDStructure D) : Matrix N.Gen N.Gen A :=
  Matrix.diagonal fun x => D.ι (N.idem x)

/-- Two maps are homotopic: their difference is the boundary of a compatible map.

See more: lot-bordered-heegaard-floer p.17
Convention: ungraded, and asked of any two matrices, not only of morphisms; a matrix homotopic to a morphism is itself a morphism. -/
def IsHomotopic (N N' : TypeDStructure D) (f g : Matrix N.Gen N'.Gen A) : Prop :=
  ∃ h, IsCompatible N N' h ∧ f - g = boundary N N' h

/-- Two type D structures are homotopy equivalent: morphisms in both directions have composites
homotopic to the identities.

See more: lot-bordered-heegaard-floer p.17
Convention: the composite, first `f` and then `g`, is the product `f * g` of matrices. -/
def IsHomotopyEquivalent (N N' : TypeDStructure D) : Prop :=
  ∃ f g, IsMorphism N N' f ∧ IsMorphism N' N g ∧
    IsHomotopic N N (f * g) (identity N) ∧ IsHomotopic N' N' (g * f) (identity N')

end TypeDStructure

end BorderedFloer
