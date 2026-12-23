import Canon.BraidRep.HomRep
import Canon.JonesRep.Universal
import Mathlib.CategoryTheory.Simple
import Mathlib.RepresentationTheory.Irreducible

/-!
# Braiding universal anyons

An object `X` of a `ℂ`-linear braided monoidal category gives, for every number `n` of strands
and every object `Y`, a representation of the braid group `B_n` on `Hom(Y, X^{⊗n})`. The object
is braiding universal when, from some number `n₀` of strands on, the closure of the image of
the braid group contains the special unitary group of every irreducible subrepresentation of
the spaces `Hom(Y, X^{⊗n})` with `Y` simple, and one of these subrepresentations, for some
`n ≥ n₀`, is not a line. On a line the special unitary group is trivial: the second condition
keeps out the objects all of whose irreducible subrepresentations are lines, such as the unit
object and the invertible objects.

* `BraidRep.IsBraidingUniversal X`: the object `X` is braiding universal.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v u

/-- An object `X` of a `ℂ`-linear braided monoidal category, an anyon, is braiding universal:
some `n₀` has two properties. First, for all `n ≥ n₀`, every simple object `Y` and every
irreducible subrepresentation `W` of the braid group `B_n` acting on `Hom(Y, X^{⊗n})`, the
closed image of `B_n` contains the special unitary group of `W`, in the sense of
`JonesRep.ClosureContainsSU`. Second, for some `n ≥ n₀` and some simple object `Y`, the space
`Hom(Y, X^{⊗n})` has an irreducible subrepresentation of dimension greater than one.

See more: standard textbooks
Convention: `X` may be any object of a `ℂ`-linear braided monoidal category, the anyons of the source being the simple objects of unitary modular categories; the category carries no unitary structure, and the unitarity of the action enters through `JonesRep.ClosureContainsSU`, which asks for a basis in which the braid group acts by unitary matrices. -/
def IsBraidingUniversal {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] (X : C) : Prop :=
  ∃ n₀ : ℕ,
    (∀ n : ℕ, n₀ ≤ n → ∀ Y : C, Simple Y → ∀ W : Subrepresentation (homRep ℂ Y X n),
      W.toRepresentation.IsIrreducible → JonesRep.ClosureContainsSU W.toRepresentation) ∧
    ∃ n ≥ n₀, ∃ Y : C, Simple Y ∧ ∃ W : Subrepresentation (homRep ℂ Y X n),
      W.toRepresentation.IsIrreducible ∧ 1 < Module.finrank ℂ W.toSubmodule

end BraidRep
