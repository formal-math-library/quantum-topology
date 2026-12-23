import Canon.Bridge.Proofs.InfinityCat.Directions.BarTransfer
import Canon.Bridge.Proofs.InfinityCat.Directions.Diagonal

/-!
# Bar colimits do not depend on the direction

The restrictions of an `E_n`-monoidal quasicategory to the lines in two directions are linked by
levelwise categorical equivalences through the sections over the corners, so one has bar
colimits exactly when the other has.

## Main results

* `Canon.EnMonoidalQuasicategory.hasBarColimits_lineThrough_iff`
-/

open CategoryTheory Opposite Simplicial Limits

universe u

namespace Canon

open RelativeNerve MultiSimplex

namespace EnMonoidalQuasicategory

variable {n : ℕ} (C : EnMonoidalQuasicategory.{u} n)

/-- The value on a line as sections over its corepresented diagrams. -/
noncomputable def lineSections (i : Fin n) :
    (lineThrough i).op ⋙ C.diagram ⟶ (lineSet.{u} i).op ⋙ sections C.diagram where
  app x := pushSection C.diagram (op ((lineThrough i).obj x.unop))
  naturality _ _ φ := map_pushSection ((lineThrough i).map φ.unop).op

/-- A line has bar colimits exactly when the sections over the corners have. -/
theorem hasBarColimits_lineThrough_iff_corner {J : Finset (Fin n)} {i : Fin n} (hi : i ∈ J) :
    HasBarColimits ((lineThrough i).op ⋙ C.diagram) ↔
      HasBarColimits ((cornerSet.{u} J).op ⋙ sections C.diagram) := by
  have hG := C.isQuasicategory
  refine (hasBarColimits_iff_of_isCategoricalEquivalence (fun x ↦ hG _)
    (fun x ↦ quasicategory_sections hG _) (C.lineSections i) fun x ↦
      isCategoricalEquivalence_pushSection hG _).trans ?_
  exact (hasBarColimits_iff_of_isCategoricalEquivalence (fun x ↦ quasicategory_sections hG _)
    (fun x ↦ quasicategory_sections hG _)
    (Functor.whiskerRight (NatTrans.op (armSet.{u} hi)) (sections C.diagram))
    fun x ↦ C.isCategoricalEquivalence_sections_armSet hi x.unop).symm

/-- Bar colimits in one direction give them in every direction. -/
theorem hasBarColimits_lineThrough_iff (i j : Fin n) :
    HasBarColimits ((lineThrough i).op ⋙ C.diagram) ↔
      HasBarColimits ((lineThrough j).op ⋙ C.diagram) :=
  (C.hasBarColimits_lineThrough_iff_corner (Finset.mem_univ i)).trans
    (C.hasBarColimits_lineThrough_iff_corner (Finset.mem_univ j)).symm

end EnMonoidalQuasicategory

end Canon
