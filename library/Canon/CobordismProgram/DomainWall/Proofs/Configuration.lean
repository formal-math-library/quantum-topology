import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Step
import Canon.CobordismProgram.Host.Proofs.Models.PairClasses
import Canon.CobordismProgram.Wall.Proofs.Collar.Arctan.Host
import Canon.CobordismProgram.Wall.Proofs.Models.WallPairClasses

/-!
# The configuration on the wall and the one of the level models

The steps along the wall are attached by configurations with framings in the hyperplane and the
positions of the wall; values are computed on the configurations of the level models in the band,
whose parameters are framings of the hyperplane.  The two agree once the pullback along the
arctangent and the identification of the parameters are taken, so a step of pairs by either is one
by the other.

## Main definitions

* `CobordismProgram.Wall.levelWallIso j k`: the two spaces of parameters.

## Main results

* `CobordismProgram.Wall.wallPairOldMap_eq`: the old data agree.
* `CobordismProgram.Wall.isPairAttached_toCollar`: the steps agree.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat Canon.Bordism CobordismLow
open CobordismLow.Local (Sub IsPairAttached part part_mono)
open CobordismGeneral.Generation (cubeOld cubeRegion framingSimplices oldInclusion pairFamilies)
open CobordismProgram.Collar (collarSub collarFiltration monotone_collarFiltration bandFiltration
  toCollar wallSimplices wallPairOldMap)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Wall

/-- A step of pairs along isomorphic configurations. -/
theorem isPairAttached_of_iso {N : ℕ} {O O' L L' B B' X Y : Local.Diagram N} {w : O ⟶ X}
    {inc : X ⟶ Y} {l : O ⟶ L} {b : L ⟶ B} {l' : O' ⟶ L'} {b' : L' ⟶ B'}
    (eO : O' ⟶ O) (eL : L' ⟶ L) (eB : B' ⟶ B) [IsIso eO] [IsIso eL] [IsIso eB]
    (hl : eO ≫ l = l' ≫ eL) (hb : eL ≫ b = b' ≫ eB) (h : IsPairAttached w l b inc) :
    IsPairAttached (eO ≫ w) l' b' inc := by
  obtain ⟨P, Z, X', R, Y', a, w', b₁, w'', e, j, c, d, f, hP, hZ, he, hj, hk, hk', hY', hf, hd,
    rfl⟩ := h
  exact ⟨P, Z, X', R, Y', a, eL ≫ w', b₁, eB ≫ w'', e, j, c, d, f,
    (IsPushout.of_horiz_isIso ⟨hl⟩).paste_horiz hP, (IsPushout.of_horiz_isIso ⟨hb⟩).paste_horiz hZ,
    he, hj, hk, hk', hY', hf, hd, rfl⟩

variable (j k : ℕ)

/-- The framings of the hyperplane are the framings in the hyperplane. -/
def levelWallIso : framingSimplices (k + 1) (j + 1) ≅ wallSimplices j k :=
  TopCat.toSSet.mapIso (TopCat.isoOfHomeo (Relative.wallFramingEquiv (k + 1) (j + 1)))

/-- Read in the space they are the parameters of the level models. -/
theorem levelWallIso_hom_comp :
    (levelWallIso j k).hom ≫ Collar.framingsOfWall j k = levelSimplices (k + 1) (j + 1) :=
  (TopCat.toSSet.map_comp _ _).symm

variable {j k}

/-- The classes before the steps are those of the filtration. -/
theorem wallOld_collarSub_eq (n K : ℕ) :
    Relative.wallOld n K (collarSub n) = collarFiltration n K :=
  rfl

/-- **The old data agree**: any lift of those of the level models to the band, pulled back. -/
theorem wallPairOldMap_eq (hk : k + 1 ≤ j + 1)
    (v : (part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices (k + 1) (j + 1)) ⟶
      (bandFiltration (j + 1) (k + 1)).toDiagram)
    (hv : v ≫ (bandFiltration (j + 1) (k + 1)).ι =
      Host.levelOld j k ≫ oldInclusion j k ≫ pairFamilies j k (hk.trans (Nat.le_succ _))) :
    Functor.whiskerLeft (part (cubeOld j)).toDiagram
        ((curriedTensor SSet).flip.map (levelWallIso j k).hom) ≫ wallPairOldMap j hk =
      v ≫ toCollar (j + 1) (k + 1) := by
  refine NatTrans.ext (funext fun c ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    Subtype.ext ?_)
  let y' : (((part (cubeRegion j)).toDiagram ⋙ tensorRight (wallSimplices j k)).obj c).obj l :=
    (((Sub.homOfLE (part_mono ((CobordismGeneral.Generation.cubeOld_le j).trans
      (CobordismGeneral.Generation.cubeCell_le j)))).app c).app l y.1,
      (levelWallIso j k).hom.app l y.2)
  have hy : (((v.app c).app l y).1 :
      StructuredFamily (fieldStructure (CobordismGeneral.labelType (j + 2))) _ _ _) =
      (Collar.isProfileModel_wallPair hk y'.1).family
        (CobordismGeneral.Generation.framingLabel
          (Collar.wallPairFraming j k)).continuous.continuousOn
        ((Sites.singReading _).read y'.2) (a := l.unop) := by
    refine Eq.trans ?_ (Collar.pairFamilies_framingsOfWall hk y')
    have e := congrArg (fun f ↦ ((f.app c).app l) y) hv
    exact e.trans rfl
  change (((Collar.wallPairFamilies j hk).app c).app l y') =
    Collar.arctanStructured ((v.app c).app l y).1 _
  rw [Collar.wallPairFamilies_app]
  refine (((Collar.isWallModel_pairCubeGrid j hk).reindex _).family_eq_arctanStructured _ _ _
    (((Collar.isWallModel_pairCubeGrid j hk).reindex _).isInBand_family _ _ _)).trans ?_
  congr 1
  exact hy.symm

/-- **The steps agree.** -/
theorem isPairAttached_toCollar (hk : k + 1 ≤ j + 1)
    (v : (part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices (k + 1) (j + 1)) ⟶
      (bandFiltration (j + 1) (k + 1)).toDiagram)
    (hv : v ≫ (bandFiltration (j + 1) (k + 1)).ι =
      Host.levelOld j k ≫ oldInclusion j k ≫ pairFamilies j k (hk.trans (Nat.le_succ _)))
    {L B : Local.Diagram (j + 2)} {l : (part (cubeOld j)).toDiagram ⟶ L} {b : L ⟶ B}
    {Y : Local.Diagram (j + 2)} {inc : (collarFiltration (j + 1) (k + 1)).toDiagram ⟶ Y}
    (h : IsPairAttached (X := (collarFiltration (j + 1) (k + 1)).toDiagram) (wallPairOldMap j hk)
      (Functor.whiskerRight l (tensorRight (wallSimplices j k)))
      (Functor.whiskerRight b (tensorRight (wallSimplices j k))) inc) :
    IsPairAttached (v ≫ toCollar (j + 1) (k + 1))
      (Functor.whiskerRight l (tensorRight (framingSimplices (k + 1) (j + 1))))
      (Functor.whiskerRight b (tensorRight (framingSimplices (k + 1) (j + 1)))) inc := by
  rw [← wallPairOldMap_eq hk v hv]
  exact isPairAttached_of_iso _
    (Functor.whiskerLeft L ((curriedTensor SSet).flip.map (levelWallIso j k).hom))
    (Functor.whiskerLeft B ((curriedTensor SSet).flip.map (levelWallIso j k).hom))
    (NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
    (NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
    h

end CobordismProgram.Wall
