import Canon.DerivedGeometry.HomotopyAlgebra
import Mathlib.RingTheory.FiniteType

/-!
# Animated algebras almost of finite type

The condition is read on the homotopy groups of an animated algebra.

## Main definitions

* `DerivedGeometry.animatedAlgebras.IsAlmostFiniteType A`: `π₀ A` is a finitely generated algebra
  and every `π_n A` a finitely generated module over it.
-/

universe u

open CategoryTheory Simplicial

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k] (A : (animatedAlgebras k) _⦋0⦌)

/-- An animated algebra is almost of finite type if its `π₀` is an algebra of finite type over
the ground ring and each of its homotopy groups is a finitely generated module over `π₀`.

See more: gaitsgory-rozenblyum-vol1 p.143
Convention: any ground ring is allowed, the source's being a field of characteristic zero; the condition for n = 0 holds by itself. -/
def IsAlmostFiniteType : Prop :=
  Algebra.FiniteType k ((piZeroChain A).obj (0 : Fin 1)) ∧
    ∀ n : ℕ, Module.Finite ((piZeroChain A).obj (0 : Fin 1)) (homotopyGroup n A (0 : Fin 1))

end DerivedGeometry.animatedAlgebras

end
