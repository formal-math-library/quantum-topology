/-
The ∞-category of presheaves of spaces on a small ∞-category.
-/
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem
import Canon.AlgebraicTopology.Quasicategory.Colimit
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# The ∞-category of presheaves `Pre(C)`

For a small ∞-category `C`, the ∞-category of presheaves on `C` is the ∞-category of functors
from the opposite of `C` to the ∞-category `S` of spaces. Here `S` is
`SSet.kanComplexNerve`, the simplicial nerve of the simplicial category of Kan complexes, and
the functor ∞-category is the simplicial set of maps from `Cᵒᵖ` to `S`.

## Main definitions

* `SSet.presheaves C`: the simplicial set `Pre(C)` of maps from `Cᵒᵖ` to `S`.
* `SSet.presheaves.valueAt F c`: the Kan complex `F(c)` that a presheaf `F` on `C` assigns to an
  object `c` of `C`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace SSet

/-- The ∞-category of presheaves `Pre(C)` on a small ∞-category `C`: the functor ∞-category
`Fun(Cᵒᵖ, S)` from the opposite of `C` to the ∞-category `S` of spaces. It is the simplicial
set of maps from the opposite simplicial set `Cᵒᵖ` to the simplicial nerve `S` of the
simplicial category of Kan complexes: its `n`-simplices are the maps `Cᵒᵖ ⊗ Δ[n] ⟶ S`, and its
vertices are the maps of simplicial sets `Cᵒᵖ ⟶ S`, the presheaves of spaces on `C`.

See more: bgt-universal-k-theory p.14
See more: bgt-universal-k-theory p.17
See more: bgt-universal-k-theory p.14
Convention: `C` is any simplicial set in the universe of `S`, one level above that of the Kan complexes; a small ∞-category is one through its universe lift, and `C` need not be an ∞-category.
-/
noncomputable abbrev presheaves (C : SSet.{u + 1}) : SSet.{u + 1} :=
  (ihom C.op).obj kanComplexNerve.{u}

/-- The value `F(c)` of a presheaf `F` on `C` at an object `c` of `C`: the Kan complex that is
the image of `c`, as a vertex of `Cᵒᵖ`, under the functor `Cᵒᵖ ⟶ S` that the vertex `F` of
`Pre(C)` is. -/
noncomputable def presheaves.valueAt {C : SSet.{u + 1}} (F : (presheaves.{u} C) _⦋0⦌)
    (c : C _⦋0⦌) : SSet.{u} :=
  (((evalAt kanComplexNerve.{u} (opObjEquiv.symm c)).app _ F).obj ⟨⟨0⟩⟩).obj

end SSet
