/-
Belavin–Drinfeld triples on a labelled family of vectors in a space with a bilinear form.
-/
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Belavin–Drinfeld triples

Let `α : ι → V` be a family of labelled vectors, in practice the simple roots of a simple Lie
algebra, or the simple roots together with minus the highest root, in the dual of a Cartan
subalgebra with the form induced by an invariant form.  A Belavin–Drinfeld triple is a bijection
between two subsets of the labels that preserves inner products and has no infinite orbit.

## Main definitions

* `LieAlgebra.BelavinDrinfeldTriple B α`: the triples for the family `α` and the form `B`.
* `LieAlgebra.BelavinDrinfeldTriple.Maps`: the relation given by the additive extension of the
  bijection to the integer span of the first subset.
* `LieAlgebra.BelavinDrinfeldTriple.MapsPow`: the iterates of that relation.
-/

namespace LieAlgebra

variable {K V ι : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- A **Belavin–Drinfeld triple** `(Γ₁, Γ₂, T)` for a family `α` of labelled roots and a bilinear
form `B` on their space: sets of labels `Γ₁ = source` and `Γ₂ = target` and a bijection
`T = map` of `Γ₁` onto `Γ₂` which preserves the values of `B` on the labelled vectors and is
nilpotent, that is, starting from any label in `Γ₁` finitely many applications of `T`, at least
one, lead out of `Γ₁`.  For constant r-matrices the labels are the simple roots; for trigonometric
ones they are the simple roots and minus the highest root.

See more: Abedin and Burban, Algebraic geometry of Lie bialgebras defined by solutions of the classical
Yang–Baxter equation, §6.4 (after Belavin and Drinfeld, 1982); Etingof, Schedler, Schiffmann,
Explicit quantization of dynamical r-matrices for finite dimensional semisimple Lie algebras,
arXiv:math/9912009; Schiffmann, On classification of dynamical r-matrices, arXiv:q-alg/9706017
-/
structure BelavinDrinfeldTriple (B : LinearMap.BilinForm K V) (α : ι → V) where
  /-- The labels on which the bijection is defined. -/
  source : Finset ι
  /-- The labels that are values of the bijection. -/
  target : Finset ι
  /-- The bijection of the first set of labels onto the second. -/
  map : source ≃ target
  /-- The bijection preserves inner products. -/
  form_map : ∀ γ δ : source, B (α (map γ)) (α (map δ)) = B (α γ) (α δ)
  /-- Every orbit leaves the first set of labels. -/
  nilpotent : ∀ γ : source, ∃ (k : ℕ) (c : Fin (k + 1) → source), c 0 = γ ∧
    (∀ j : Fin k, (map (c j.castSucc) : ι) = c j.succ) ∧ (map (c (Fin.last k)) : ι) ∉ source

namespace BelavinDrinfeldTriple

variable {B : LinearMap.BilinForm K V} {α : ι → V} (T : BelavinDrinfeldTriple B α)

/-- The additive extension of `T` to the integer span of `Γ₁`, as a relation: `x` is an integer
combination of the vectors of `Γ₁` and `y` is the same combination of their images.  It is the
graph of a map when the vectors of `Γ₁` are linearly independent.

See more: Abedin and Burban, Algebraic geometry of Lie bialgebras defined by solutions of the classical
Yang–Baxter equation, §6.4 (after Belavin and Drinfeld, 1982); Etingof, Schedler, Schiffmann,
Explicit quantization of dynamical r-matrices for finite dimensional semisimple Lie algebras,
arXiv:math/9912009; Schiffmann, On classification of dynamical r-matrices, arXiv:q-alg/9706017
Convention: a relation, which is single valued exactly when every integer relation among the vectors of `Γ₁` also holds among their images, as it does when they are independent.
-/
def Maps (x y : V) : Prop :=
  ∃ c : T.source → ℤ, x = ∑ γ, c γ • α γ ∧ y = ∑ γ, c γ • α (T.map γ)

/-- The `k`-th iterate `T^k` of the additive extension, as a relation: `T^k` is defined at `x`
with value `y` when `x, T x, …, T^(k-1) x` lie in the integer span of `Γ₁` and `y = T^k x`. -/
def MapsPow : ℕ → V → V → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, MapsPow k x z ∧ T.Maps z y

end BelavinDrinfeldTriple

end LieAlgebra
