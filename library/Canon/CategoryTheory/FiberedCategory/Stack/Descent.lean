/-
Stacks: fibred categories over a site with descent along coverings.
-/
import Canon.CategoryTheory.FiberedCategory.Stack.Descent.Restriction

/-!
# Stacks

A fibred category over a site is a stack if its objects and their morphisms glue along every
covering.

## Main definitions

* `CategoryTheory.Functor.IsStack`: stacks, by descent along covering sieves.

For a covering family whose members have fibre products over the covered object, descent along the
sieve that it generates is the same as descent with data on the members, their overlaps and their
triple overlaps: the functor `CategoryTheory.Functor.CartesianCube.forget` is an equivalence. The
tests of this file have the comparison.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

/-- A functor `p : 𝒳 ⥤ 𝒮` to a site is a **stack** if it is a fibred category and objects and
morphisms descend along every covering: for each covering sieve `R` of an object `D`, restriction
to `R` is an equivalence from the objects over `D`, each with a choice of its pullbacks, to the
descent data on `R`.

See more: standard textbooks
See more: schommer-pries-thesis-2d-extended-tqft p.296
Convention: the coverings are those of a Grothendieck topology, and a descent datum is a cartesian functor from the sieve, so that no fibre products are needed; where a covering family has fibre products, this is descent along the family in the form of the source, with cubes of cartesian arrows over the double and triple overlaps. -/
class IsStack (p : 𝒳 ⥤ 𝒮) (J : GrothendieckTopology 𝒮) : Prop extends IsFibered p where
  /-- Objects and morphisms descend along every covering sieve. -/
  isEquivalence_restrictToSieve {D : 𝒮} (R : Sieve D) (hR : R ∈ J D) :
    (ComplementaryLemmas.restrictToSieve p R).IsEquivalence

end CategoryTheory.Functor
