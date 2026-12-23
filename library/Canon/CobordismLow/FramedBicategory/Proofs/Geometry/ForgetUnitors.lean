import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetArcs
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetExamples
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetUnder
import Canon.Other.Proofs.TQFT.Extended.StructureCells

/-!
# Arcs which insert an empty summand under the forgetful map

Arcs which move each point to its tag in a disjoint union with the empty object lie over bordisms
isomorphic to the unitors of the oriented bicategory.

## Main results

* `CobordismLow.FramedBordism.exists_underlies_rightUnitor`,
  `CobordismLow.FramedBordism.exists_underlies_leftUnitor_inv`: the two unitors.
-/

open CategoryTheory Set
open Canon (BordismPoints)

noncomputable section

namespace CobordismLow.FramedBordism

variable {a X Y : FramedPoints} {a' X' Y' : BordismPoints ℤˣ}

/-- Under arcs over a bijection lies a bordism isomorphic to the arcs over the same bijection of
signed points. -/
theorem exists_underlies_arcs {f : X.Bijection Y} (hX : X'.sheet = X.sheet.orientation)
    (hY : Y'.sheet = Y.sheet.orientation) (g : X'.DiffeoRep Y')
    (hg : EqOn g.toFun f.toFun X.carrier) :
    ∃ A : X' ⟶ Y', (arcs f).Underlies A ∧ Nonempty (A ≅ Canon.MooreBordism.arcs g) := by
  obtain rfl := X.eq_orientedPoints hX
  obtain rfl := Y.eq_orientedPoints hY
  exact ⟨_, .oriented _, (Underlies.oriented (arcs f)).nonempty_iso_arcs g hg⟩

/-- Under arcs which insert an empty second summand lies a bordism isomorphic to the right
unitor. -/
theorem exists_underlies_rightUnitor (ha : a'.sheet = a.sheet.orientation)
    (f : a.Bijection (a.disjUnion FramedPoints.empty))
    (hf : ∀ u ∈ a.carrier, f.toFun u = pointTag 0 u) :
    ∃ A : a' ⟶ a'.disjUnion BordismPoints.empty, (arcs f).Underlies A ∧
      Nonempty (A ≅ (BordismPoints.rightUnitorArcs a').hom) := by
  obtain rfl := a.eq_orientedPoints ha
  refine exists_underlies_arcs ha ?_ _ fun u hu ↦ (hf u hu).symm
  rw [← FramedPoints.orientedPoints_empty, ← FramedPoints.orientedPoints_disjUnion]
  exact (FramedPoints.orientation_sheet _).symm

/-- Under arcs which insert an empty first summand lies a bordism isomorphic to the inverse left
unitor. -/
theorem exists_underlies_leftUnitor_inv (ha : a'.sheet = a.sheet.orientation)
    (f : a.Bijection (FramedPoints.empty.disjUnion a))
    (hf : ∀ u ∈ a.carrier, f.toFun u = pointTag 1 u) :
    ∃ A : a' ⟶ BordismPoints.empty.disjUnion a', (arcs f).Underlies A ∧
      Nonempty (A ≅ (BordismPoints.leftUnitorArcs a').inv) := by
  obtain rfl := a.eq_orientedPoints ha
  refine exists_underlies_arcs ha ?_ _ fun u hu ↦ (hf u hu).symm
  rw [← FramedPoints.orientedPoints_empty, ← FramedPoints.orientedPoints_disjUnion]
  exact (FramedPoints.orientation_sheet _).symm

end CobordismLow.FramedBordism
