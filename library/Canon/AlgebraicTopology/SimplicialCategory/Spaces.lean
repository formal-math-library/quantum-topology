import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The infinity-category of spaces

## Main definitions

* `SSet.infinityCategoryOfSpaces`: the homotopy coherent nerve of the simplicial category of
  small Kan complexes.
-/

universe u

open CategoryTheory

/-- The ∞-category of spaces `S = N_Δ(Kan)`, `Kan = sSet^cf ⊆ sSet` the Kan complexes.

See more: lurie-htt p.69 ; lurie-htt p.70
Convention: the spaces are the small ones: for the universe `u` of the Kan complexes, `S` lies in the universe `u + 1`.
-/
noncomputable abbrev SSet.infinityCategoryOfSpaces : SSet.{u + 1} :=
  SimplicialNerve (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u}))
