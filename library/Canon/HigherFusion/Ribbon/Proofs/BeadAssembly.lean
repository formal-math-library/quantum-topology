import Canon.HigherFusion.Ribbon.Proofs.BeadFamilyModel
import Canon.HigherFusion.Ribbon.Proofs.BeadIdentity
import Canon.HigherFusion.Ribbon.Proofs.CalculusTransport

/-!
# The calculus at standard cells from tangles with beads

A triple simplicial space of Kan complexes has the graphical calculus at a standard cell as soon as
evaluation of the coherent transformations out of the model of tangles with beads at the tangle of
the identity picture of the cell is a weak equivalence: pictures into the cell become their natural
families, these the tangles with beads in cells, and these those with any intervals.

## Main definitions

* `HigherFusion.identityBeads len`: the tangle with beads of the identity picture.

## Main results

* `HigherFusion.hasCalculusAt_standard_of_beadModel`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

/-- Along a map inverted by coherent transformations, evaluation at a vertex is a weak equivalence
exactly when it is at the image of the vertex. -/
theorem isWeakEquivalence_evalAt_iff_of_precomp {D : Type} [SmallCategory D]
    {F F' G : D ⥤ SSet.{0}} (α : F ⟶ F') (hα : IsWeakEquivalence (coherentNat.precomp α G))
    (d : D) (x : (F.obj d) _⦋0⦌) :
    IsWeakEquivalence (coherentNat.evalAt (G := G) d x) ↔
      IsWeakEquivalence (coherentNat.evalAt (G := G) d ((α.app d).app _ x)) := by
  rw [← coherentNat.precomp_evalAt]
  exact ⟨fun h => hα.comp h, fun h => hα.of_comp_left h⟩

/-- A family in a cell is not changed by cutting. -/
theorem cutBead_app_fromBeadCell {S : Type} {c : ℕ} (J : BoxCell) {L : SimplexCategoryᵒᵖ}
    (σ : ((beadTangleDiagram S c).obj (op J)).obj L) :
    ((cutBead S c).app (op J)).app L ((fromBeadCell S c J).app L σ) = σ := by
  exact congrArg (fun f => f.app L σ) (cutBead_fromBeadCell (S := S) (c := c) J)

variable (len : Fin 3 → ℕ)

/-- The tangle with beads of the identity picture of a standard cell, with its intervals. -/
def identityBeads : ((BeadTang (GapColour len) (len 2)).obj
    (op (BoxCell.toIndex.obj (show BoxCell from Cell.standard len)))) _⦋0⦌ :=
  BeadLabelled.ofCell (IntoSimplex.identity len OrderHom.id).beadTangle

/-- The framed pictures into a standard cell, read as elements. -/
def standardPicturesRead :
    picturesInto (FramedPictureCell.mk (Cell.standard len)) ⟶ framedStandardPictures len :=
  Functor.whiskerRight
    ({ app := fun _ => ↾fun q => q.down.unop
       naturality := fun _ _ _ => rfl } :
      BoxCell.toFramed.op ⋙ corepresented.{0} (op (FramedPictureCell.mk (Cell.standard len))) ⟶
        standardPictureSets len) discrete

/-- The reading is bijective. -/
theorem isWeakEquivalence_standardPicturesRead (J : BoxCellᵒᵖ) :
    IsWeakEquivalence ((standardPicturesRead len).app J) := by
  have : ∀ L, IsIso (((standardPicturesRead len).app J).app L) := fun L =>
    (isIso_iff_bijective _).2 ⟨fun q q' h => ULift.ext _ _ (Quiver.Hom.unop_inj h),
      fun f => ⟨ULift.up f.op, rfl⟩⟩
  have := NatIso.isIso_of_isIso_app ((standardPicturesRead len).app J)
  exact isWeakEquivalence_of_isIso _

variable {len}

/-- **The calculus at a standard cell from the model of tangles with beads.** -/
theorem hasCalculusAt_standard_of_beadModel {Y : NUpleSimplicialSpace.{0} 3}
    (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (hv : IsWeakEquivalence (coherentNat.evalAt
      (F := (Bead.beadModel (GapColour len) (len 2)).diagram) (G := Y)
      (op (BoxCell.toIndex.obj (show BoxCell from Cell.standard len)))
      (((beadTangToModel (GapColour len) (len 2)).app _).app _ (identityBeads len)))) :
    HasCalculusAt Y (Cell.standard len) := by
  let J₀ : BoxCell := Cell.standard len
  let Z := BoxCell.toIndex.op ⋙ Y
  have hZ : ∀ J, SSet.KanComplex (Z.obj J) := fun _ => hY _
  -- tangles with beads at multi-indices and on boxes
  have h₀ : IsWeakEquivalence (coherentNat.evalAt (F := BeadTang (GapColour len) (len 2)) (G := Y)
      (op (BoxCell.toIndex.obj J₀)) (identityBeads len)) :=
    (isWeakEquivalence_evalAt_iff_of_precomp (beadTangToModel (GapColour len) (len 2))
      (coherentNat.isWeakEquivalence_precomp _ (fun d => (isWeakEquivalence_beadTangToSmooth d).comp
        (Bead.isWeakEquivalence_smoothBeadRestrict _ _ d)) hY) _ _).2 hv
  have h₁ : IsWeakEquivalence (coherentNat.evalAt (F := beadValues (GapColour len) (len 2))
      (G := Z) (op J₀) (identityBeads len)) := by
    refine (isWeakEquivalence_reindex_toIndex hY (BeadTang (GapColour len) (len 2))).of_comp_left ?_
    erw [coherentNat.reindex_evalAt BoxCell.toIndex.op]
    exact h₀
  -- families over the parameters
  have h₂ := (isWeakEquivalence_evalAt_iff_of_precomp (G := Z)
    (constFamiliesMap boxParam (beadValues (GapColour len) (len 2)))
    (coherentNat.isWeakEquivalence_precomp _ (fun _ => isWeakEquivalence_constFamilies _ _) hZ)
    (op J₀) (identityBeads len)).1 h₁
  let p₂ : ((beadTangleDiagram (GapColour len) (len 2)).obj (op J₀)) _⦋0⦌ :=
    ((singularToBeadTangles len).app (op J₀)).app _
      (((singularUnit boxParam (framedStandardPictures len)).app (op J₀)).app (op ⦋0⦌)
        (𝟙 (FramedPictureCell.mk (Cell.standard len))))
  let p₃ : ((aroundBeadDiagram (GapColour len) (len 2)).obj (op J₀)) _⦋0⦌ :=
    (fromBeadCell (GapColour len) (len 2) J₀).app _ p₂
  have hp : ((aroundBeadInclusion (GapColour len) (len 2)).app (op J₀)).app _ p₃ =
      ((constFamiliesMap boxParam (beadValues (GapColour len) (len 2))).app (op J₀)).app _
        (identityBeads len) := by
    refine ParameterFamily.ext' fun p θ η => ?_
    obtain rfl : θ = η := OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
    exact (BeadLabelled.ofCell_restrict θ (p₂.2.2 0 p θ OrderHom.id OrderHom.id)).symm
  rw [← hp] at h₂
  -- tangles with beads in cells
  have h₃ := (isWeakEquivalence_evalAt_iff_of_precomp (G := Z) (cutBead (GapColour len) (len 2))
    (coherentNat.isWeakEquivalence_precomp _ (fun J => isWeakEquivalence_cutBead J) hZ)
    (op J₀) p₃).1 ((isWeakEquivalence_evalAt_iff_of_precomp _
      (coherentNat.isWeakEquivalence_precomp _
        (fun J => isWeakEquivalence_aroundBeadInclusion J) hZ) (op J₀) p₃).2 h₂)
  have e : ((cutBead (GapColour len) (len 2)).app (op J₀)).app _ p₃ = p₂ :=
    cutBead_app_fromBeadCell J₀ p₂
  rw [e] at h₃
  -- natural families of pictures, and pictures
  have h₄ := (isWeakEquivalence_evalAt_iff_of_precomp (G := Z)
    (singularUnit boxParam (framedStandardPictures len))
    (isWeakEquivalence_precomp_boxSingularUnit hY _) (op J₀) _).2
    ((isWeakEquivalence_evalAt_iff_of_precomp (singularToBeadTangles len)
      (coherentNat.isWeakEquivalence_precomp _
        (fun J => isWeakEquivalence_singularToBeadTangles_app len J) hZ)
      (op J₀) _).2 h₃)
  -- the operators
  refine ((corepresented.universalElement.{0} (op J₀)).isWeakEquivalence_evalAt Z).of_comp_right
    ?_
  rw [coherentNat.precomp_evalAt]
  refine (isWeakEquivalence_evalAt_iff_of_precomp (standardPicturesRead len)
    (coherentNat.isWeakEquivalence_precomp _ (isWeakEquivalence_standardPicturesRead len) hZ)
    (op J₀) _).2 ?_
  exact (congrArg (fun q => IsWeakEquivalence (coherentNat.evalAt
    (F := framedStandardPictures len) (G := Z) (op J₀) q))
    (congrArg Quiver.Hom.unop (BoxCell.toFramed.op.map_id (op J₀)))).mpr h₄

end HigherFusion

end
