import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

universe u

open CategoryTheory Simplicial

namespace SSet

def HomotopyCoherentIso (A : SSet.{u}) [A.Quasicategory] : Type u :=
  coherentIso.{u} ⟶ A

namespace coherentIso

def alternatingSimplex (n : ℕ) (b : Bool) : coherentIso.{u} _⦋n⦌ :=
  Codiscrete.equivFun.symm fun k => ULift.up (b ^^ (k.val % 2 == 1))

def ePlus (n : ℕ) : coherentIso.{u}.Subcomplex :=
  Subcomplex.ofSimplex (alternatingSimplex n false)

def eMinus (n : ℕ) : coherentIso.{u}.Subcomplex :=
  Subcomplex.ofSimplex (alternatingSimplex n true)

end coherentIso

namespace stdSimplex

def twoOfSixMarking : (m : ℕ) → Set ((Δ[3] : SSet.{u}) _⦋m⦌)
  | 0 => ∅
  | 1 => {σ | σ 0 = σ 1 ∨ (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 3)}
  | _ + 2 => Set.univ

end stdSimplex

end SSet
