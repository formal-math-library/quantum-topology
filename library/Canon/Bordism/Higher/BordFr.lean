import Canon.Bordism.Higher.Framed
import Canon.HigherCat.DwyerKan

/-!
# The `(∞, n)`-category of framed bordisms

An `n`-framing of a manifold of dimension at most `n` is a trivialisation of its tangent bundle
stabilised to rank `n`. The `n`-fold simplicial space `PBordFr n n` of `n`-framed bordisms
embedded in `ℝ^∞ × ℝ^n` presents an `(∞, n)`-category, but it need not be complete. The
`(∞, n)`-category of `n`-framed bordisms of Lurie is its `n`-fold completion, a complete
`n`-fold Segal space.

As for the bordisms without framings in `Canon.Bordism.Higher.Bord`, only an `n`-fold Segal
space is completed, and its levels are Kan complexes. The levels of the space of framed
bordisms are simplicial sets of smooth families, and with two intervals in some direction they
are not Kan complexes. So the space of framed bordisms is replaced first, by a space that
receives it by a weak homotopy equivalence at every level, and that space is completed.

A completion is fixed only up to equivalence, and so is the replacement, so the framed bordism
category is a structure here: a complete `n`-fold Segal space given with a map from the space
of framed bordisms that is such a replacement followed by a completion map.

## Main definitions

* `HigherBord.BordFr n`: the `(∞, n)`-category of `n`-framed bordisms, as a completion of the
  `n`-fold simplicial space of `n`-framed bordisms with its levels replaced up to weak homotopy
  equivalence.
-/

open CategoryTheory HigherCat

namespace HigherBord

/-- The `(∞, n)`-category of `n`-framed bordisms `Bord_n^fr`: the `n`-fold completion of the
`n`-fold simplicial space `PBord_n^fr` of bordisms embedded in `ℝ^∞ × ℝ^n` in which every
manifold carries an `n`-framing, a trivialisation of its tangent bundle stabilised to rank `n`,
the framings varying continuously in families. It consists of an `n`-uple simplicial space
`obj` and of a map `incl` to it from the space of framed bordisms. The map `incl` is the
composite of two maps, through some `n`-uple simplicial space `P`. The first, from the space of
framed bordisms to `P`, is a weak homotopy equivalence at every level. The second, from `P` to
`obj`, exhibits `obj` as a completion of `P`: the space `P` is an `n`-fold Segal space, `obj` is
a complete `n`-fold Segal space, and the map between them is a Dwyer–Kan equivalence. So `obj`
is an `(∞, n)`-category, in the sense of a complete `n`-fold Segal space, with the same objects
and morphisms up to equivalence as the space of framed bordisms.

See more: lurie-classification-tft-cobordism-hypothesis p.14
See more: lurie-classification-tft-cobordism-hypothesis p.37
See more: lurie-classification-tft-cobordism-hypothesis p.37
See more: lurie-classification-tft-cobordism-hypothesis p.14
Convention: the space of framed bordisms is Calaque and Scheimbauer's, cut along intervals where Lurie cuts at points; its levels are not Kan complexes and a completion is fixed only up to equivalence, so a term is any completion of any levelwise weakly equivalent replacement, with its map; n = 0 allowed. -/
structure BordFr (n : ℕ) where
  /-- The complete `n`-fold Segal space, the framed bordism category itself. -/
  obj : NUpleSimplicialSpace.{0} n
  /-- The map from the space of framed bordisms. -/
  incl : PBordFr n n ⟶ obj
  /-- The map is a weak homotopy equivalence at every level followed by a completion map. -/
  isCompletion : ∃ (P : NUpleSimplicialSpace.{0} n) (j : PBordFr n n ⟶ P) (c : P ⟶ obj),
    j ≫ c = incl ∧ (∀ K, IsWeakEquivalence (j.app K)) ∧ IsCompletion c

end HigherBord
