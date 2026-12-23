/-
The components of the edges of adjoint 1-morphisms.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ConjugateEdges
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedEdges

/-!
# The components of adjoint edges

When 1-morphisms between any objects of the bicategory of a label are over edges in one
component, they are conjugate, so their right adjoints are conjugate and over edges in one
component as well: a component of edges determines that of the right adjoints.

## Main results

* `FusionFieldTheory.Handles.π₀_pinnedι_eq_of_adjunctions`: **the components of right adjoints.**
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open HigherCat.Bridge (mapPoint pinnedι)
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {m : SegalGamma} {a b a' b' : LabelBicat hC m} {f : a ⟶ b} {g : b ⟶ a} {f' : a' ⟶ b'}
  {g' : b' ⟶ a'}

/-- **The components of right adjoints.** Left adjoints over edges in one component have right
adjoints over edges in one component. -/
theorem π₀_pinnedι_eq_of_adjunctions (adj : f ⊣ g) (adj' : f' ⊣ g')
    (h : SSet.π₀.mk (mapPoint (pinnedι ((C.obj m).cells 1)) f.edge) =
      SSet.π₀.mk (mapPoint (pinnedι ((C.obj m).cells 1)) f'.edge)) :
    SSet.π₀.mk (mapPoint (pinnedι ((C.obj m).cells 1)) g.edge) =
      SSet.π₀.mk (mapPoint (pinnedι ((C.obj m).cells 1)) g'.edge) := by
  obtain ⟨i, j, ⟨i', ⟨i₀⟩, ⟨i₁⟩⟩, ⟨j', ⟨j₀⟩, ⟨j₁⟩⟩, ⟨e⟩⟩ :=
    TwoDim.exists_conj_of_π₀_pinnedι_eq (hrows := isSegalSpace_cells_row hC m)
      (hcols := isSegalSpace_cells_column hC m) f f' h
  obtain ⟨adjᵢ⟩ := Bicategory.nonempty_adjunction_of_iso_id i₀ i₁
  obtain ⟨adjⱼ⟩ := Bicategory.nonempty_adjunction_of_iso_id j₀ j₁
  refine (Colour.π₀_pinnedι_eq_of_iso (Bicategory.conjugateIsoEquiv adj
    ((adjᵢ.comp (adj'.comp adjⱼ)).ofIsoLeft e.symm) (Iso.refl _))).trans ?_
  exact (Colour.π₀_pinnedι_comp_right _ ⟨i, ⟨i₁.symm⟩, ⟨i₀.symm⟩⟩).trans
    (Colour.π₀_pinnedι_comp_left ⟨j, ⟨j₁.symm⟩, ⟨j₀.symm⟩⟩ _)

end FusionFieldTheory.Handles
