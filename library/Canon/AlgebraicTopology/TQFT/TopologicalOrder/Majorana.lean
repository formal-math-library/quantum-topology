import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Lie.Classical
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Hamiltonian


open Complex

noncomputable section

/-- A family of self-adjoint involutions in a `*`-ring which anticommute in pairs: the algebraic
relations of Majorana operators, in which no member is distinguished. The Majorana operators of a
system of fermionic modes are `FermionicModes.majorana`.

See more: kitaev-anyons p.11
Convention: any index type and any `*`-ring are allowed; the `2n` operators of `n` modes form such a family, and a family indexed by pairs `(k, 0)`, `(k, 1)` in a complex `*`-algebra is the family of Majorana operators of a system of modes. -/
structure IsMajoranaFamily {ι A : Type*} [Ring A] [StarRing A] (c : ι → A) : Prop where
  star_eq : ∀ j, star (c j) = c j
  mul_self : ∀ j, c j * c j = 1
  anticomm : ∀ j l, j ≠ l → c j * c l = -(c l * c j)

structure FermionicModes (ι A : Type*) [DecidableEq ι] [Ring A] [StarRing A] where
  a : ι → A
  anticomm : ∀ j k, a j * a k + a k * a j = 0
  anticomm_star : ∀ j k, a j * star (a k) + star (a k) * a j = if j = k then 1 else 0

namespace FermionicModes

variable {ι A : Type*} [DecidableEq ι] [Ring A] [StarRing A] [Algebra ℂ A]

def majorana (F : FermionicModes ι A) (p : ι × Fin 2) : A :=
  ![F.a p.1 + star (F.a p.1), (-I) • (F.a p.1 - star (F.a p.1))] p.2

end FermionicModes

def quadraticMajoranaHamiltonian {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A]
    (c : ι → A) (M : LieAlgebra.Orthogonal.so ι ℝ) : A :=
  (I / 4) • ∑ j, ∑ k, (((M : Matrix ι ι ℝ) j k : ℝ) : ℂ) • (c j * c k)

/-- The four-Majorana representation of a family `J` of spins `1/2`, as the data from which all
of its operators are made: two fermionic modes `(j, 0)` and `(j, 1)` for every spin `j`, given
as matrices on `ℂ^κ`, where `κ` has `4 ^ |J|` elements, the dimension of the Fock space of
these `2 |J|` modes. For a single spin (`J` a point) this is a pair of modes on a space of
dimension four, the extended space. The four Majorana operators of the spin `j` are `b j 0`,
`b j 1`, `b j 2` and `c j`; their product is `gaugeOperator j`, and `physicalSubspace` is the
common eigenspace of the gauge operators for the eigenvalue `1`.

See more: kitaev-anyons p.11
Convention: the pair of modes on the extended space `M̃ = ℂ^κ`, for a family `J` of spins at once (the page: `J` one point, `κ` of four elements); `b^x, b^y, b^z`, `c` are `MajoranaSpinRep.b`, `MajoranaSpinRep.c`; `D` and the physical subspace `M` are `MajoranaSpinRep.physicalSubspace`. -/
structure MajoranaSpinRep (J κ : Type*) [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] where
  modes : FermionicModes (J × Fin 2) (Matrix κ κ ℂ)
  card_eq : Fintype.card κ = 4 ^ Fintype.card J

namespace MajoranaSpinRep

variable {J κ : Type*} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]
  (S : MajoranaSpinRep J κ)

def b (j : J) (α : Fin 3) : Matrix κ κ ℂ :=
  S.modes.majorana (![((j, 0), 0), ((j, 0), 1), ((j, 1), 0)] α)

def c (j : J) : Matrix κ κ ℂ := S.modes.majorana ((j, 1), 1)

def gaugeOperator (j : J) : Matrix κ κ ℂ := S.b j 0 * S.b j 1 * S.b j 2 * S.c j

def physicalSubspace : Submodule ℂ (κ → ℂ) :=
  ⨅ j, Module.End.eigenspace (Matrix.toLin' (S.gaugeOperator j)) 1

def pauli (j : J) (α : Fin 3) : Matrix κ κ ℂ := I • (S.b j α * S.c j)

def substitute : FreeAlgebra ℂ (J × Fin 3) →ₐ[ℂ] Matrix κ κ ℂ :=
  FreeAlgebra.lift ℂ fun p => S.pauli p.1 p.2

def threeMajoranaPauli (j : J) (α : Fin 3) : Matrix κ κ ℂ := (-I) • (S.b j (α + 1) * S.b j (α + 2))

def threeMajoranaSubstitute : FreeAlgebra ℂ (J × Fin 3) →ₐ[ℂ] Matrix κ κ ℂ :=
  FreeAlgebra.lift ℂ fun p => S.threeMajoranaPauli p.1 p.2

def gaugeProjector : Matrix κ κ ℂ :=
  (Finset.univ.toList.map fun j => (1 / 2 : ℂ) • (1 + S.gaugeOperator j)).prod

def gaugeSymmetrize (ψ : κ → ℂ) : κ → ℂ := S.gaugeProjector.mulVec ψ

end MajoranaSpinRep

section SpinSpace

variable {J : Type*} [Fintype J] [DecidableEq J]

def pauliAt (j : J) (α : Fin 3) : Matrix (J → Fin 2) (J → Fin 2) ℂ :=
  Matrix.of fun σ τ => if ∀ k, k ≠ j → σ k = τ k then
    (![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] α : Matrix (Fin 2) (Fin 2) ℂ) (σ j) (τ j)
  else 0

def pauliEval : FreeAlgebra ℂ (J × Fin 3) →ₐ[ℂ] Matrix (J → Fin 2) (J → Fin 2) ℂ :=
  FreeAlgebra.lift ℂ fun p => pauliAt p.1 p.2

end SpinSpace

end
