import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairInstance
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.MemberValues

/-!
# Families of old data with regular boxes without critical points

When at every parameter a family of old data sends its two regular boxes to bordisms without
critical points, all its members are regular.  So over connected parameters the maps whose members
have unit configurations are those with a universal cap in the corner at one parameter.

## Main results

* `CobordismLow.DimensionTwo.DualPart.π₀_mk_cellValue_congr`
* `CobordismLow.Local.classesOver_insertParam_regularClasses`,
  `classesOver_pointClasses_adjunctionClasses`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.Generation (noCriticalSub)
open Canon (mapSpace)

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2} {s : LowerSet (Local.Face 1 Local.pairIndex)}

/-- Maps in one component have values in one component. -/
theorem π₀_mk_cellValue_congr {y y' : (mapSpace (Local.part s).toDiagram Z) _⦋0⦌}
    (e : SSet.π₀.mk y = SSet.π₀.mk y') {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (h : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ s) :
    SSet.π₀.mk (cellValue y α β h) = SSet.π₀.mk (cellValue y' α β h) := by
  let p : Local.corep (Local.Index.mk 1 (cellIndex a b)) ⟶ (Local.part s).toDiagram :=
    Local.Sub.lift (Local.corepMap (pairFace α β)) _ fun {d _} z ↦
      s.lower (Local.face_comp_le (d' := d) (pairFace α β) z) h
  let v := mapSpace.precomp p Z ≫ (mapSpace.evalCorep (Local.Index.mk 1 (cellIndex a b)) Z).hom
  have hv : ∀ o, v.app (op ⦋0⦌) o = cellValue o α β h := fun o ↦ by
    refine congrArg (fun q ↦ (o.app (Local.Index.mk 1 (cellIndex a b))).app (op ⦋0⦌) q) ?_
    exact Prod.ext (Subtype.ext (Category.comp_id (pairFace α β)))
      (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  rw [← hv, ← hv]
  exact (SSet.mapπ₀_mk v y).symm.trans ((congrArg (SSet.mapπ₀ v) e).trans (SSet.mapπ₀_mk v y'))

/-- Invertibility of the value at a box depends on the component alone. -/
theorem isIso_ofEdge_cellValue_congr (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {y y' : (mapSpace (Local.part s).toDiagram Z) _⦋0⦌} (e : SSet.π₀.mk y = SSet.π₀.mk y')
    {a : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌}
    {h : Local.face (d := Local.Index.mk 1 (cellIndex a 1)) (pairFace α β) ∈ s}
    (hy : (HoArrow.ofEdge (cellValue y α β h)).IsIso) :
    (HoArrow.ofEdge (cellValue y' α β h)).IsIso :=
  (HoArrow.isIso_ofEdge_iff _).2 ((isInvertible_congr_of_π₀_mk_eq
    (fun m ↦ (isSegalSpace_cells_row hZ (1 : ℕ) (op ⦋a⦌)).kanComplex_obj (op ⦋m⦌))
    (π₀_mk_cellValue_congr e h)).1 ((HoArrow.isIso_ofEdge_iff _).1 hy))

end CobordismLow.DimensionTwo.DualPart

namespace CobordismLow.Local

open DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {Y : Diagram 2} {L : SSet.{0}}
  (w : (part pairOld).toDiagram ⋙ tensorRight L ⟶ Y) (g : noCriticalSub.toDiagram ⟶ Y)

/-- The family sends the two regular boxes at every parameter to bordisms without critical
points. -/
def HasRegularBoxes : Prop :=
  ∀ t : L _⦋0⦌,
    (∃ z, (w.app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
        (⟨pairFace (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
          (SimplexCategory.δ (2 : Fin 3)), pairFace_mem_old (pairFace_mem (by decide) (by decide))
            (by decide) (by decide) (by decide)⟩, t) =
      (g.app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z) ∧
    ∃ z, (w.app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
        (⟨pairFace (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
          (SimplexCategory.δ (0 : Fin 3)), pairFace_mem_old (pairFace_mem (by decide) (by decide))
            (by decide) (by decide) (by decide)⟩, t) =
      (g.app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z

variable {w g}

/-- The members of such a family are regular. -/
theorem classesOver_insertParam_regularClasses (hC : IsSymmetricMonoidalComplete C)
    (hw : HasRegularBoxes w g) (t : L _⦋0⦌) :
    classesOver (insertParam (part pairOld).toDiagram t ≫ w) (regularClasses C) = Set.univ := by
  have hZ := isSymmetricMonoidalComplete_curry_model hC
  refine Set.eq_univ_of_forall fun c ↦ ?_
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨⟨z, hz⟩, z', hz'⟩ := hw t
  refine mk_mem_classesOver.2 fun o ho ↦ ⟨?_, ?_⟩
  · exact isIso_ofEdge_cellValue_congr hZ ho.symm (isIso_ofEdge_cellValue_member w t y hZ g hz)
  · exact isIso_ofEdge_cellValue_congr hZ ho.symm (isIso_ofEdge_cellValue_member w t y hZ g hz')

/-- **Over connected parameters the chosen families are those with a universal cap at one
parameter.** -/
theorem classesOver_pointClasses_adjunctionClasses (hC : IsSymmetricMonoidalComplete C)
    (hw : HasRegularBoxes w g) (hL : ∀ s t : L _⦋0⦌, SSet.π₀.mk s = SSet.π₀.mk t) (s : L _⦋0⦌) :
    classesOver w (pointClasses (adjunctionClasses hC) L) =
      classesOver (Sub.homOfLE (part_mono pairCorner_le_old) ≫
        insertParam (part pairOld).toDiagram s ≫ w) (capClasses hC) :=
  classesOver_pointClasses_eq_of_inter hL w (Sub.homOfLE (part_mono pairCorner_le_old)) _ s rfl
    (adjunctionClasses_inter_regularClasses hC) (classesOver_insertParam_regularClasses hC hw)

end CobordismLow.Local
