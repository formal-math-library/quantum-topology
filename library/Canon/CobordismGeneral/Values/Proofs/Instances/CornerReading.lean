import Canon.CobordismGeneral.Values.Proofs.Classes.Families
import Canon.CobordismGeneral.Values.Proofs.Instances.Exchange

/-!
# The corner of old data, read in the last three directions

A theory restricted to the corner of old data and read in the edge of the last three directions is
the theory, read there, restricted along one map of diagrams in two directions.  So the corners of
all theories carry units as soon as those of the restrictions along that map do.

## Main definitions

* `CobordismGeneral.Values.toEdge`: a map out of a cube, read in the edge of the last three
  directions.

## Main results

* `CobordismGeneral.Values.readEdge_precomp_ofHom`, `π₀_mk_toEdge_congr`
* `CobordismGeneral.Values.classesOver_cubeSide_unitClasses_eq_univ_of_toEdge`, and `_of_joined`:
  a path in the bordisms to a corner with units.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Generation (cubeOld cubeCorner cubeCorner_le_old)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ}

/-- A map out of a part of the configuration times the cube, read in the edge of the last three
directions. -/
def toEdge (j : ℕ) {s : LowerSet (Local.Face 1 Local.pairIndex)} {Y : Local.Diagram (j + 3)}
    (v : cubePart (j + 1) s ⟶ Y) :
    (Local.part s).toDiagram ⟶ fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Y :=
  toLastTwo (j + 1) v ≫
    eqToHom (congrArg (fun F : Local.Index 2 ⥤ Local.Index (j + 3) ↦ F ⋙ Y)
      (fixIndex_comp_lastThree j).symm)

/-- Restricting along a map and renaming the two directions. -/
theorem eqToHom_app_precomp_whiskerLeft {N : ℕ} {W : Local.Diagram 2} {Y Z : Local.Diagram N}
    {F G : Local.Index 2 ⥤ Local.Index N} (e : F = G) (v : W ⟶ F ⋙ Y) (f : Y ⟶ Z) :
    (eqToHom (congrArg (fun F : Local.Index 2 ⥤ Local.Index N ↦ mapSpace W (F ⋙ Z)) e)).app
        (op ⦋0⦌) ((mapSpace.precomp v (F ⋙ Z)).app (op ⦋0⦌)
          (mapSpace.ofHom (Functor.whiskerLeft F f))) =
      (mapSpace.precomp (v ≫ eqToHom (congrArg (fun F : Local.Index 2 ⥤ Local.Index N ↦ F ⋙ Y) e))
        (G ⋙ Z)).app (op ⦋0⦌) (mapSpace.ofHom (Functor.whiskerLeft G f)) := by
  subst e
  simp

/-- **A theory on a part, read in the edge**, is its reading restricted along `toEdge`. -/
theorem readEdge_precomp_ofHom {s : LowerSet (Local.Face 1 Local.pairIndex)}
    {Y Z : Local.Diagram (j + 3)} (v : cubePart (j + 1) s ⟶ Y) (f : Y ⟶ Z) :
    (readEdge j s Z).app (op ⦋0⦌) ((mapSpace.precomp v Z).app (op ⦋0⦌) (mapSpace.ofHom f)) =
      (mapSpace.precomp (toEdge j v) (fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Z)).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (fixIndex (.mk 1) 2)
          (Functor.whiskerLeft (lastThree j) f))) := by
  rw [readEdge, NatTrans.comp_app_apply, readPart_precomp_ofHom]
  exact eqToHom_app_precomp_whiskerLeft (fixIndex_comp_lastThree j).symm _ f

/-- **Joined maps out of a part give joined readings in the edge.** -/
theorem π₀_mk_toEdge_congr {s : LowerSet (Local.Face 1 Local.pairIndex)}
    {O Y : Local.Diagram (j + 3)} (q : cubePart (j + 1) s ⟶ O) {v v' : O ⟶ Y}
    (h : SSet.π₀.mk (mapSpace.ofHom v) = SSet.π₀.mk (mapSpace.ofHom v')) :
    SSet.π₀.mk (mapSpace.ofHom (toEdge j (q ≫ v))) =
      SSet.π₀.mk (mapSpace.ofHom (toEdge j (q ≫ v'))) := by
  have e : ∀ v : O ⟶ Y, (mapSpace.precomp q Y ≫ readEdge j s Y).app (op ⦋0⦌) (mapSpace.ofHom v) =
      mapSpace.ofHom (toEdge j (q ≫ v)) := fun v ↦ by
    rw [NatTrans.comp_app_apply, mapSpace.precomp_ofHom]
    have := readEdge_precomp_ofHom (Z := Y) (q ≫ v) (𝟙 Y)
    rw [mapSpace.precomp_ofHom, mapSpace.precomp_ofHom, Category.comp_id] at this
    exact this.trans (congrArg mapSpace.ofHom (Category.comp_id _))
  have h' := congrArg (SSet.mapπ₀ (mapSpace.precomp q Y ≫ readEdge j s Y)) h
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, e, e] at h'

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}

/-- **Regular old data carry units when the corner, read in the edge, does for every theory.** -/
theorem classesOver_cubeSide_unitClasses_eq_univ_of_toEdge
    (hC : IsSymmetricMonoidalComplete C) {R Y : Local.Diagram (j + 3)} {g : R ⟶ Y}
    (hR : IsConstantLast R) (u : (Local.part (cubeOld (j + 1))).toDiagram ⟶ Y)
    (hregular : HasRegularBoxes
      (toLastTwo (j + 1) (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) (j + 1) ≫ u))
      (Functor.whiskerLeft (lastTwo (j + 1)) g))
    (hunit : ∀ f : Y ⟶ Local.model C, IsUnitCorner
      ((mapSpace.precomp (toEdge j (cubeAll Local.pairCorner (j + 1) ≫
          Local.Sub.homOfLE (Local.part_mono (cubeCorner_le_old (j + 1))) ≫ u)) _).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (fixIndex (.mk 1) 2)
          (Functor.whiskerLeft (lastThree j) f))))
      (isSymmetricMonoidalComplete_edge_model hC)) :
    Local.classesOver (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) (j + 1) ≫ u)
      (unitClasses hC) = Set.univ :=
  classesOver_cubeSide_unitClasses_eq_univ_of_exchange hC hR u hregular fun y ↦ by
    obtain ⟨f, rfl⟩ := mapSpace.ofHom_surjective y
    refine ⟨_, ?_, rfl⟩
    rw [readEdge_precomp_ofHom]
    exact hunit f

/-- **Regular old data carry units when their corner is joined to one with units.** It suffices
that, among the diagrams read in the edge, the corner is in the component of a corner whose image
under every theory carries a unit. -/
theorem classesOver_cubeSide_unitClasses_eq_univ_of_joined
    (hC : IsSymmetricMonoidalComplete C) {R Y : Local.Diagram (j + 3)} {g : R ⟶ Y}
    (hR : IsConstantLast R) (u : (Local.part (cubeOld (j + 1))).toDiagram ⟶ Y)
    (hregular : HasRegularBoxes
      (toLastTwo (j + 1) (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) (j + 1) ≫ u))
      (Functor.whiskerLeft (lastTwo (j + 1)) g))
    (c : (Local.part Local.pairCorner).toDiagram ⟶ fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Y)
    (hc : SSet.π₀.mk (mapSpace.ofHom c) = SSet.π₀.mk (mapSpace.ofHom
      (toEdge j (cubeAll Local.pairCorner (j + 1) ≫
        Local.Sub.homOfLE (Local.part_mono (cubeCorner_le_old (j + 1))) ≫ u))))
    (hunit : ∀ f : Y ⟶ Local.model C, IsUnitCorner
      ((mapSpace.precomp c _).app (op ⦋0⦌) (mapSpace.ofHom (Functor.whiskerLeft (fixIndex (.mk 1) 2)
        (Functor.whiskerLeft (lastThree j) f))))
      (isSymmetricMonoidalComplete_edge_model hC)) :
    Local.classesOver (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) (j + 1) ≫ u)
      (unitClasses hC) = Set.univ :=
  classesOver_cubeSide_unitClasses_eq_univ_of_toEdge hC hR u hregular fun f ↦ by
    refine (hunit f).of_π₀_eq (isInjectivelyFibrant_fixIndex (isInjectivelyFibrant_lastThree j
      (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC))) _) ?_
    have h := congrArg (SSet.mapπ₀ (mapSpace.postcomp (Local.part Local.pairCorner).toDiagram
      (Functor.whiskerLeft (fixIndex (.mk 1) 2) (Functor.whiskerLeft (lastThree j) f)))) hc
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.postcomp_ofHom, mapSpace.postcomp_ofHom] at h
    rwa [mapSpace.precomp_ofHom, mapSpace.precomp_ofHom]

end CobordismGeneral.Values
