import Canon.DerivedGeometry.DG.Comparison
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.Derivation

/-!
# The animated map of a map of semifree algebras

## Main definitions

* `DerivedGeometry.mapModel φ`: the animated map of `φ`.
-/

universe u

open CategoryTheory Simplicial

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The animated map given by a map of semifree algebras. -/
def mapModel {X Y : SemifreeObj k} (φ : X.1 ⟶ Y.1) : (animatedAlgebraMaps k) _⦋0⦌ :=
  SSet.diagramVertex (SSet.yonedaEquiv.symm ((toAnimated k).app _ (algebraEdge φ).edge))

end DerivedGeometry

end
