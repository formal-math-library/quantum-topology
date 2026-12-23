/-
Bounds on the projective dimension of finite-dimensional modules with nilpotent elements.
-/
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.SizeAlgebra
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Modules on which given elements act nilpotently

`HasNilpotentBound k S Z b` says that the finite-dimensional `S`-modules on which every element of
`Z` is nilpotent have projective dimension `< b`. The induction on the number of strands runs over
all pairs `(S, Z)`, with the spectator `S` tensored to a quiver Hecke algebra and `withDots` as the
new set of elements.
-/

noncomputable section

namespace FloerLinks.Webster.QuiverHecke

open CategoryTheory
open scoped TensorProduct

universe u v w

/-- The finite-dimensional modules on which `Z` acts nilpotently have projective dimension `< b`. -/
def HasNilpotentBound (k : Type v) [Field k] (S : Type w) [Ring S] [Algebra k S] (Z : Set S)
    (b : ℕ) : Prop :=
  ∀ (M : Type w) [AddCommGroup M] [Module S M] [Module k M] [IsScalarTower k S M]
    [FiniteDimensional k M], (∀ z ∈ Z, IsNilpotent (Algebra.lsmul k k M z)) →
      HasProjectiveDimensionLT (ModuleCat.of S M) b

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]

/-- The elements `Z` of the spectator and all dots. -/
def withDots (P : Canon.KLRParameters D k) {S : Type w} [Ring S] [Algebra k S] (Z : Set S)
    (n : ℕ) : Set (S ⊗[k] Canon.KLR.SizeAlgebra P n) :=
  (fun z => z ⊗ₜ 1) '' Z ∪ Set.range fun a => 1 ⊗ₜ Canon.KLR.SizeAlgebra.X P a

end FloerLinks.Webster.QuiverHecke

end
