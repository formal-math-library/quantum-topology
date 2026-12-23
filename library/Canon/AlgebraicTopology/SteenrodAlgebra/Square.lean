import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Canon.AlgebraicTopology.SteenrodAlgebra.Basic

open CategoryTheory Simplicial

universe u

namespace AlgebraicTopology

def singularCochainCast {X : TopCat.{u}} {M : Type u} {p q : ℕ} (h : p = q)
    (c : (TopCat.toSSet.obj X) _⦋p⦌ → M) : (TopCat.toSSet.obj X) _⦋q⦌ → M :=
  h ▸ c

end AlgebraicTopology

namespace SteenrodAlgebra

def sqMonomial (I : List ℕ) : SteenrodAlgebra 2 :=
  (I.map (power 2)).prod

def powerMonomial (p : ℕ) [Fact p.Prime] (I : List (Bool × ℕ)) : SteenrodAlgebra p :=
  (I.map fun e => bockstein p ^ e.1.toNat * power p e.2).prod

def IsAdmissible (I : List ℕ) : Prop :=
  I.IsChain fun a b => 2 * b ≤ a

def IsOddAdmissible (p : ℕ) (I : List (Bool × ℕ)) : Prop :=
  I.IsChain fun a b => b.1.toNat + p * b.2 ≤ a.2

def excess (I : List ℕ) : ℤ :=
  match I with
  | [] => 0
  | [a] => a
  | a :: b :: l => ((a : ℤ) - 2 * b) + excess (b :: l)

/-- The excess `∑ⱼ (2iⱼ - 2p iⱼ₊₁ - εⱼ₊₁)` of `β^ε₁ P^i₁ β^ε₂ P^i₂ ⋯` for odd `p`. As in Hatcher's
book the leading `ε₁` does not count: the generators of the cohomology of `K(ℤ/p, n)` are then given
by the admissible monomials of excess less than `n`. Authors who count it have `ε₁` more. -/
def oddExcess (p : ℕ) (I : List (Bool × ℕ)) : ℤ :=
  match I with
  | [] => 0
  | [a] => 2 * (a.2 : ℤ)
  | a :: b :: l => (2 * (a.2 : ℤ) - 2 * p * b.2 - b.1.toNat) + oddExcess p (b :: l)

end SteenrodAlgebra
