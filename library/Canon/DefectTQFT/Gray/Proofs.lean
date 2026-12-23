/-
The Gray category of a defect theory.
-/
import Canon.DefectTQFT.Gray.Statements
import Canon.Lemmas.DefectTQFT.Gray.LimitCategory

/-!
# A defect theory gives a linear Gray category

The balls of a presentation obey the laws of a Gray category up to isotopy, so every theory turns
them into a linear Gray category, and the 3-morphisms of the limit are its 3-morphisms.

## Main results

* `DefectTQFT.tPrime_isLinearGrayCategory_proved`.
-/

open CategoryTheory

namespace DefectTQFT

universe v u

/-- The structure of a defect theory of dimension three is a linear Gray category.

Route: the published proof takes the laws of compositions from isotopy invariance and functoriality
(`Presentation.vcomp_assoc`, `Presentation.hcomp_assoc`, `Presentation.interchange`,
`Presentation.box_assoc`, `Presentation.isLinearGrayCategory_operations`), the inverse of the
tensorator from the opposite crossing (`Presentation.crossing_invertible`) and the other axioms from
the pictures (`Presentation.crossing_natural`, `Presentation.crossing_comp_left`,
`Presentation.crossing_box_middle`), for representatives (`DefectTQFT.limitEquiv`). Departures:
representatives are constructed (`DefectTQFT.nonempty_presentation`); isotopies are explicit
piecewise linear isomorphisms of holed cubes relative to the boundary; the theory is first lifted to
the universe of the limits (`liftModules`). -/
theorem tPrime_isLinearGrayCategory_proved {k : Type v} [Field k] {D : DefectData.{u} 3}
    (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided] (O : Set ℤˣ) :
    (tPrime O Z).IsLinearGrayCategory :=
  isLinearGrayCategory_diagramOperations Z (LineLabel.isLineOrFold_glyphOn O)

end DefectTQFT
