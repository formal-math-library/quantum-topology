import Canon.CobordismGeneral.Values.Proofs.Configuration.Boundary
import Canon.CobordismProgram.DomainWall.Proofs.Generators
import Canon.CobordismProgram.DomainWall.Proofs.Values
import Canon.CobordismProgram.Wall.Proofs.Base.CornerCap
import Canon.CobordismProgram.Wall.Proofs.Models.WallCap
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarBirths

/-!
# The step of the induction on the dimension of the wall

On the collared bordisms filtered by the index on the wall the cap attaches the first step and the
configurations of pairs the others, and every theory with adjoints puts them in the chosen
components.  So if evaluation at a crossing is a weak equivalence on the pairs of a theory with
regular wall and a universal cap and the collared bordisms map to those with a wall with a right
inverse up to local maps, evaluation at the crossing is a weak equivalence in that dimension and
every theory with a wall puts a universal cap on the corner.

## Main results

* `CobordismProgram.Wall.isWeakEquivalence_evalCrossing_of_base`: evaluation at the crossing.
* `CobordismProgram.Wall.π₀_mk_wallFrameCorner_mem`: the cap of a theory.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat CobordismLow
open Canon (mapSpace componentsSubcomplex)
open CobordismLow.Local (Sub IsLocal part part_mono insertParam)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Generation (cubeOld cubeCorner cubeCornerBoundary cubeCornerBoundary_le
  cubeCorner_le_old framingSimplices)
open CobordismGeneral.Values (presentedCaps cubeAll boundaryUnitClasses coordinateFraming)
open CobordismProgram.Collar (collarFiltration monotone_collarFiltration wallCap wallCapBoundary)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Walls (wallFrameCorner)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Wall

attribute [local instance] Collar.collarHost

/-- The two caps on the wall agree. -/
theorem wallCap_eq_collarCap (j : ℕ) : wallCap j = collarCap j := by
  have e : insertParam (part (cubeOld j)).toDiagram (coordinateFraming (Nat.le_add_left 1 j)) ≫
      Functor.whiskerLeft (part (cubeOld j)).toDiagram
        ((curriedTensor SSet).flip.map (levelWallIso j 0).hom) =
      insertParam (part (cubeOld j)).toDiagram (Collar.wallCoordinate j) :=
    NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
      change (z, (levelWallIso j 0).hom.app l ((framingSimplices 1 (j + 1)).map
          (SimplexCategory.const l.unop ⦋0⦌ 0).op (coordinateFraming (Nat.le_add_left 1 j)))) =
        (z, (Collar.wallSimplices j 0).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
          ((levelWallIso j 0).hom.app (op ⦋0⦌) (coordinateFraming (Nat.le_add_left 1 j))))
      rw [NatTrans.naturality_apply])
  refine congrArg (Sub.homOfLE (part_mono (cubeCorner_le_old j)) ≫ ·) ?_
  refine (congrArg (· ≫ Collar.wallPairOldMap j (Nat.le_add_left 1 j)) e.symm).trans
    ((Category.assoc _ _ _).trans ?_)
  exact congrArg (insertParam (part (cubeOld j)).toDiagram
      (coordinateFraming (Nat.le_add_left 1 j)) ≫ ·)
    (wallPairOldMap_eq (Nat.le_add_left 1 j) (Host.pairOldMap j 0) (Host.pairOldMap_ι j 0 _))

variable {j : ℕ}
variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}
  (φ : (collarFiltration (j + 2) (j + 3)).toDiagram ⟶ (sideSub (wallSide (j + 2))).toDiagram)

/-- **Evaluation at the crossing from the base.** -/
theorem isWeakEquivalence_evalCrossing_of_base [Host.IsConstantHost]
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    {Y : Local.Diagram (j + 3)} (ψ : Y ⟶ (collarFiltration (j + 2) (j + 3)).toDiagram)
    (hlocal : IsLocal (ψ ≫ φ))
    (x : ((collarFiltration (j + 2) 0).toDiagram.obj (crossingIndex (j + 2))) _⦋0⦌)
    (y : (Y.obj (crossingIndex (j + 2))) _⦋0⦌)
    (hx : SSet.π₀.mk ((ψ.app (crossingIndex (j + 2))).app (op ⦋0⦌) y) =
      SSet.π₀.mk (((Sub.homOfLE (monotone_collarFiltration (Nat.zero_le (j + 3)))).app
        (crossingIndex (j + 2))).app (op ⦋0⦌) x))
    (hy : SSet.π₀.mk (((ψ ≫ φ).app (crossingIndex (j + 2))).app (op ⦋0⦌) y) =
      SSet.π₀.mk (sideCrossing (j + 2)))
    (hbase : Canon.IsWeakEquivalence
      ((componentsSubcomplex (pullback (mapSpace.precomp (wallCapBoundary (j + 1)) (Local.model C))
        (mapSpace.precomp (Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
          (Local.model C))) (SSet.mapπ₀ (pullback.snd _ _) ⁻¹'
            presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
              (cubeAll Local.pairCorner (j + 1)))).ι ≫
        pullback.fst _ _ ≫ mapSpace.precomp (Slices.elementMap x) (Local.model C))) :
    HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing (j + 2) C) := by
  refine isWeakEquivalence_evalCrossing_of_generators (F := collarFiltration (j + 2))
    (cap := wallCap (j + 1)) (S := fun k ↦ framingSimplices (k + 1) (j + 2))
    (w := collarPairOldMap (j + 1)) (T₀ := boundaryUnitClasses hC) (Nat.le_add_left 1 (j + 1)) hC
    monotone_collarFiltration φ ψ hlocal x y hx hy (Collar.exists_attached_wallCap (j + 1))
    (fun k hk ↦ Transfer.isPairAttached_toCollar_pairOldMap hk (Host.pairOldMap (j + 1) k)
      (Host.pairOldMap_ι (j + 1) k _))
    (presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
      (cubeAll Local.pairCorner (j + 1)))
    hbase (CobordismGeneral.Values.extendsOver_pair_boundary hC) ?_
    (mk_mem_classesOver_collarPairOldMap_minimum j.succ_pos hC hd)
    fun k hk hkn ↦ mk_mem_classesOver_collarPairOldMap hC hd hk (Nat.lt_succ_iff.1 hkn)
  rw [wallCap_eq_collarCap]
  exact classesOver_collarPairOldMap_zero j.succ_pos hC

/-- **Every theory with a wall has a universal cap on the corner.** -/
theorem π₀_mk_wallFrameCorner_mem [Host.IsConstantHost]
    (hφ : φ ≫ (sideSub (wallSide (j + 2))).ι =
      (collarFiltration (j + 2) (j + 3)).ι ≫ CobordismGeneral.forgetLabels (j + 3))
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (c : (part (cubeCorner (j + 1))).toDiagram ⟶ (sideSub (wallSide (j + 2))).toDiagram)
    (hc : c ≫ (sideSub (wallSide (j + 2))).ι = wallFrameCorner (j + 1))
    (G : (mapSpace (sideSub (wallSide (j + 2))).toDiagram (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.precomp c (Local.model C)).app (op ⦋0⦌) G) ∈
      presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
        (cubeAll Local.pairCorner (j + 1)) := by
  let ι₂ := Sub.homOfLE (monotone_collarFiltration (n := j + 2) (show 2 ≤ j + 3 by omega))
  have h := mk_mem_classesOver_collarPairOldMap_minimum j.succ_pos hC hd
    ((mapSpace.precomp (ι₂ ≫ φ) (Local.model C)).app _ G)
  rw [Local.classesOver_comp, classesOver_collarPairOldMap_zero j.succ_pos hC,
    ← Local.classesOver_comp, Local.mk_mem_classesOver, ← NatTrans.comp_app_apply,
    ← Canon.mapSpace.precomp_comp] at h
  have e : c = (collarCap (j + 1) ≫
      Sub.homOfLE (monotone_collarFiltration (Nat.le_succ 1))) ≫ ι₂ ≫ φ := by
    refine (cancel_mono (sideSub (wallSide (j + 2))).ι).1 (hc.trans ?_)
    have e₁ : Sub.homOfLE (monotone_collarFiltration (Nat.le_succ 1)) ≫ ι₂ ≫
        (collarFiltration (j + 2) (j + 3)).ι = (collarFiltration (j + 2) 1).ι :=
      (congrArg (Sub.homOfLE (monotone_collarFiltration (Nat.le_succ 1)) ≫ ·)
        (Sub.homOfLE_ι _)).trans (Sub.homOfLE_ι _)
    rw [← Walls.wallCap_forgetLabels, ← wallCap_eq_collarCap, Category.assoc, Category.assoc,
      Category.assoc, hφ, ← e₁, Category.assoc, Category.assoc]
  rw [e]
  exact h

end CobordismProgram.Wall
