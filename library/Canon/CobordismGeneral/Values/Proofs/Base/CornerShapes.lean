import Canon.CobordismGeneral.Values.Proofs.Base.DimensionTwo
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.CubeCap
import Canon.CobordismGeneral.Values.Proofs.Pairs.Homotopy

/-!
# The base of the pairs form on the shapes of every dimension

Without cube the cube times the corner is the corner and its boundary that of the corner.  So a cap
on these shapes equal to the cap of dimension two gives the pairs form with the universal caps of
the shapes.

## Main results

* `CobordismGeneral.Values.isPairsForm_cubeCorner_zero`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat Canon.Bordism CobordismLow
open CobordismLow.Local (part part_mono Sub pairCorner cornerBoundary)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (regularSub directionSimplices)
open CobordismGeneral.Generation (cubeCorner cubeCornerBoundary cubeCornerBoundary_le cubeWith_zero)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The pairs form in dimension two on the cube times the corner.** -/
theorem isPairsForm_cubeCorner_zero (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (s : directionSimplices _⦋0⦌)
    {cap : (part (cubeCorner 0)).toDiagram ⟶ fieldBord (frameType 2 2)}
    {v : (part (cubeCornerBoundary 0)).toDiagram ⟶
      (regularSub (fieldStructure (frameType 2 2))).toDiagram}
    (w : v ≫ (regularSub (fieldStructure (frameType 2 2))).ι =
      Sub.homOfLE (part_mono (cubeCornerBoundary_le 0)) ≫ cap)
    (e : cubeAll pairCorner 0 ≫ cap = planeCap s) :
    IsPairsForm (Z := Local.model C) w
      (presentedCaps (B := (part (cubeCorner 0)).toDiagram) hC (cubeAll pairCorner 0)) := by
  have hF := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hb : cornerBoundary ≤ cubeCornerBoundary 0 :=
    (cubeWith_zero Local.cornerBoundary_le).ge
  let ψO : (part cornerBoundary).toDiagram ⟶ (part (cubeCornerBoundary 0)).toDiagram :=
    Sub.homOfLE (part_mono hb)
  have : IsIso ψO :=
    ⟨Sub.homOfLE (part_mono (cubeWith_zero Local.cornerBoundary_le).le), rfl, rfl⟩
  have hwe {X Y : Local.Diagram 2} (f : X ⟶ Y) [IsIso f] :
      Canon.IsWeakEquivalence (mapSpace.precomp f (Local.model C)) :=
    have : IsIso (mapSpace.precomp f (Local.model C)) := ⟨mapSpace.precomp (inv f) _,
      by rw [← Canon.mapSpace.precomp_comp, IsIso.inv_hom_id, Canon.mapSpace.precomp_id],
      by rw [← Canon.mapSpace.precomp_comp, IsIso.hom_inv_id, Canon.mapSpace.precomp_id]⟩
    .of_isIso _
  let ψB : (part pairCorner).toDiagram ⟶ (part (cubeCorner 0)).toDiagram :=
    cubeAll pairCorner 0
  have : IsIso ψB := isIso_cubeAll (t := pairCorner) 0
  have hi : Sub.homOfLE (part_mono Local.cornerBoundary_le) ≫ ψB =
      ψO ≫ Sub.homOfLE (part_mono (cubeCornerBoundary_le 0)) := Category.comp_id _
  refine (isPairsForm_precomp_iff hF (i' := Sub.homOfLE (part_mono Local.cornerBoundary_le))
    (planeCapBoundary_ι s) (ψO := ψO) (ψB := ψB) hi ?_ e (hwe _) (hwe _)
    (capClasses (j := 0) hC)).2 (isPairsForm_planeCap hC hD s)
  refine (cancel_mono (regularSub (fieldStructure (frameType 2 2))).ι).1 ?_
  rw [Category.assoc, w, planeCapBoundary_ι, ← e, ← Category.assoc, ← hi, Category.assoc]
  rfl

end CobordismGeneral.Values
