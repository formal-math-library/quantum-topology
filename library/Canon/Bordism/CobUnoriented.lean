/-
The unoriented topological bordism category as a complete Segal space.
-/
import Canon.Bordism.PreCobLimit
import Canon.HigherCat.DwyerKan
import Mathlib.AlgebraicTopology.SingularSet

/-!
# The unoriented topological bordism category

The bordisms that sit in `V × ℝ` for the finite-dimensional subspaces `V` of `ℝ^∞` form a
simplicial space. Its singular simplicial sets, one in each
degree, make a bisimplicial set, and a completion of that is a complete Segal space: the
unoriented topological bordism category, an `(∞, 1)`-category.

## Main definitions

* `HigherBord.preCobSing n`: the singular simplicial sets of the simplicial space of bordisms,
  as a simplicial space in one index.
* `HigherBord.CobUnoriented n`: a completion of it.
-/

open CategoryTheory HigherCat

noncomputable section

namespace HigherBord

variable (n : ℕ)

/-- The singular simplicial sets of the spaces of `n`-dimensional bordisms in the
finite-dimensional subspaces of `ℝ^∞`, indexed by the number of cuts. -/
def preCobSing : NUpleSimplicialSpace.{0} 1 :=
  (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ preCobLimit n ⋙ TopCat.toSSet

/-- The unoriented topological bordism `(∞, 1)`-category of dimension `n`: a complete Segal space
`obj` with a map `incl` from the singular simplicial space of bordisms, the composite of a
levelwise weak homotopy equivalence to some `P` and of a completion map of `P`, so that `P` is a
Segal space and the map from it to `obj` is a Dwyer–Kan equivalence.

See more: lurie-classification-tft-cobordism-hypothesis p.36
See more: lurie-classification-tft-cobordism-hypothesis p.36
Convention: a completion is fixed only up to equivalence, so a term is any completion of any levelwise weakly equivalent replacement, with the composite map; one exists by the source's claim that the space of bordisms is a Segal space. -/
structure CobUnoriented where
  /-- The complete Segal space. -/
  obj : NUpleSimplicialSpace.{0} 1
  /-- The map from the space of bordisms. -/
  incl : preCobSing n ⟶ obj
  /-- The map is a levelwise weak homotopy equivalence followed by a completion map. -/
  isCompletion : ∃ (P : NUpleSimplicialSpace.{0} 1) (j : preCobSing n ⟶ P) (c : P ⟶ obj),
    j ≫ c = incl ∧ (∀ K, IsWeakEquivalence (j.app K)) ∧ IsCompletion c

end HigherBord

end
