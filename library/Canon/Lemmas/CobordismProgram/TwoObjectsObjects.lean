import Canon.CobordismProgram.HalfDualizable
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular

/-!
# The space of objects of the full sub-(∞,2)-category on two objects

At every level with first index `0` the full sub-(∞,2)-category on two objects has the two
labels as its objects: forgetting the point and the path is a weak homotopy equivalence onto
the discrete space on the labels.

## Main results

* `CobordismProgram.isWeakEquivalence_twoObjects_labels`
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismProgram

variable (X : NUpleSimplicialSpace.{0} 2) (x : Fin 2 → X.Obj)

/-- The label of an object in the level `(0, b)`. -/
noncomputable abbrev twoObjectsLabel (b : SimplexCategory) :
    (((twoObjects X x) _⦋0⦌).obj (op b)) ⟶
      (vertexPower.obj (op ⦋0⦌)).obj ((SimplicialObject.const Type).obj (Fin 2)) :=
  hoPullback.snd
    ((((vertexMaps 1).app ((splitFirst 1).obj X)).app (op ⦋0⦌)).app (op fun _ : Fin 1 => b))
    ((((vertexPowers 1).map (labelPoints X x)).app (op ⦋0⦌)).app (op fun _ : Fin 1 => b))

/-- **The objects of the sub-(∞,2)-category on two objects are the two labels**, with no loops. -/
theorem isWeakEquivalence_twoObjects_labels (b : SimplexCategory) :
    IsWeakEquivalence (twoObjectsLabel X x b) :=
  have := isIso_vertexMaps_app_app_zero ((splitFirst 1).obj X) (op fun _ : Fin 1 => b)
  isWeakEquivalence_hoPullback_snd_of_isIso _ _

end CobordismProgram
