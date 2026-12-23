import Canon.Bordism.Higher.Framed
import Canon.HigherCat.DwyerKan

/-!
# The symmetric monoidal `(∞, n)`-category of framed bordisms

The `n`-framed bordisms that are cut along `n` directions form an `n`-fold simplicial space, and
their tuples of pairwise disjoint bordisms form a `Γ`-object, which records disjoint union.  The
symmetric monoidal `(∞, n)`-category `Bord^fr_n` is the completion of this `Γ`-object.  Only fold
Segal spaces are completed and their levels are Kan complexes, so the levels of the bordisms are
first replaced up to weak homotopy equivalence.  Neither step is unique, so this file says when a
map out of the framed bordisms, lifted to any universe, exhibits its target as that category.
The universe is a parameter because field theories take values in large higher categories.

## Main definitions

* `HigherBord.IsFramedBordismCategory k`: the map `k` exhibits its target as the symmetric
  monoidal `(∞, n)`-category of `n`-framed bordisms.
-/

universe w

open CategoryTheory HigherCat

namespace HigherBord

/-- The map `k`, from the `Γ`-object of `n`-framed bordisms lifted to the universe `w` to a
`Γ`-object `B` in `n`-uple simplicial spaces, exhibits `B` as `Bord^fr_n`, the symmetric monoidal
`(∞, n)`-category of `n`-framed bordisms under disjoint union: it is a map `j` to some
`Γ`-object `P`, which is a weak homotopy equivalence at every level of every `⟨m⟩`, followed by
a map `i` from `P` to `B`, which at every `⟨m⟩` exhibits the value of `B` as a completion of the
value of `P`.  The value of `B` at `⟨1⟩` is the `(∞, n)`-category itself.  That some `B` exists
for every `n` is a theorem of Calaque and Scheimbauer, the Segal property of the bordisms and the
existence of completions, stated as `HigherBord.isSymmetricMonoidal_of_isCompletion_pBordGamma`.

See more: lurie-classification-tft-cobordism-hypothesis p.37
See more: lurie-classification-tft-cobordism-hypothesis p.14
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: symmetric monoidal categories are functors on Segal's Γ (tuples of disjoint bordisms); completions are unique up to equivalence and bordism spaces are not Kan, so Bord^fr_n is any completion, value by value, of any levelwise weakly equivalent replacement, with its map; any universe; n = 0 allowed. -/
def IsFramedBordismCategory {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ B) :
    Prop :=
  ∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (j : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ P)
    (i : P ⟶ B),
    j ≫ i = k ∧ (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m, IsCompletion (i.app m)

end HigherBord
