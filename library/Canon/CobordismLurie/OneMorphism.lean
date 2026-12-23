import Canon.HigherCat.Adjoints

/-!
# The 1-morphisms of an n-uple simplicial space

## Main definitions

* `CobordismLurie.OneMorphism X`: the points of the space of 1-morphisms of `X`.
-/

universe u

open CategoryTheory Simplicial HigherCat

namespace CobordismLurie

/-- The 1-morphisms of an n-uple simplicial space: the points of the space of 1-morphisms
`X_{1, 0, …, 0}`, read in the bisimplicial space of its 1- and 2-morphisms.

See more: calaque-scheimbauer-infinity-n-cobordisms p.13
See more: lurie-classification-tft-cobordism-hypothesis p.41
Convention: only where there is a direction: stated for n ≥ 1, for every n-uple simplicial space, Segal or not. -/
abbrev OneMorphism {N : ℕ} (X : NUpleSimplicialSpace.{u} (N + 1)) : Type u :=
  ((X.cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌

end CobordismLurie
