import Canon.HigherFusion.Ribbon.Proofs.ClassifyingUnit
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.LevelIndex
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.LevelRestriction
import Canon.Lemmas.HigherFusion.Ribbon.StackAssociator

/-!
# A double delooping read in the grid delooping

Comparisons of the two products of a connected triple Segal space along a functor to a braided
category give a map of triple simplicial spaces to the grid delooping: every level in the first
two directions goes to the classification diagram of its homotopy category and from there to that
of the grids, and both steps commute strictly with the operators.

## Main definitions

* `HigherFusion.levelUnit A hY hc a b`: the map of one level.
* `HigherFusion.readingMap A hY hc`: the map to the grid delooping.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {Y : NUpleSimplicialSpace.{0} (2 + 1)} {E : Type} [SmallCategory E] [MonoidalCategory E]
  [BraidedCategory E] {G : BraidedTruncation Y ⥤ E} (A : AlongComparisons G)
  (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y)

include hY hc in
/-- The objects of a level form a Kan complex. -/
theorem kanComplex_levelObjects (a b : SimplexCategory) :
    SSet.KanComplex (((firstDirection Y b).obj (op a)).zeroSlice _⦋0⦌) :=
  (isSegalObject_firstDirection hY hc b).kanComplex_obj (op a) _

/-- The map of one level to the classification diagram of the grids. -/
def levelUnit (a b : SimplexCategory) :
    ((firstDirection Y b).obj (op a)).zeroSlice ⟶ isoNerve (Grid E a b) :=
  letI := kanComplex_levelObjects hY hc a b
  (Ribbon.homotopyData ((firstDirection Y b).obj (op a))).toIsoNerve ≫
    isoNerveMap (levelReading a b A (A.isAssociator_stackIso hY hc))

/-- It commutes with the operators of the first two directions. -/
theorem levelUnit_natural {a b a' b' : SimplexCategory} (f : a' ⟶ a) (g : b' ⟶ b) :
    Ribbon.zeroSliceMapOf (biOperator Y f g) ≫ levelUnit A hY hc a' b' =
      levelUnit A hY hc a b ≫ isoNerveMap (Grid.restrict f g) := by
  let := kanComplex_levelObjects hY hc a b
  let := kanComplex_levelObjects hY hc a' b'
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (Ribbon.homotopyData_natural (biOperator Y f g))).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) ((isoNerveMap_comp _ _).symm.trans ((congrArg isoNerveMap
    (levelReading_restrict A (A.isAssociator_stackIso hY hc) f g)).trans (isoNerveMap_comp _ _)))

/-- An operator of the three entries acts on the levels as the operators of the last and of the
first two directions. -/
theorem map_levelIndexMap {a b a' b' c c' : SimplexCategory} (f : a' ⟶ a) (g : b' ⟶ b)
    (φ : c' ⟶ c) :
    Y.map ((consFunctor 2).map (Prod.mkHom f ((consFunctor 1).map (Prod.mkHom g
      ((consFunctor 0).map (Prod.mkHom φ (𝟙 (zeroIndex 0)))))))).op =
      ((firstDirection Y b).obj (op a)).zeroSlice.map φ.op ≫
        (Ribbon.zeroSliceMapOf (biOperator Y f g)).app (op c') := by
  change _ = Y.map ((consFunctor 2).map (Prod.mkHom (𝟙 a) ((consFunctor 1).map (Prod.mkHom (𝟙 b)
      ((consFunctor 0).map (Prod.mkHom φ (𝟙 (zeroIndex 0)))))))).op ≫
    Y.map ((consFunctor 2).map (Prod.mkHom f
      (𝟙 ((consFunctor 1).obj (b, (consFunctor 0).obj (c', zeroIndex 0)))))).op ≫
    Y.map ((consFunctor 2).map (Prod.mkHom (𝟙 a') ((consFunctor 1).map (Prod.mkHom g
      (𝟙 ((consFunctor 0).obj (c', zeroIndex 0))))))).op
  rw [← Y.map_comp, ← Y.map_comp]
  refine congrArg (fun u => Y.map (Quiver.Hom.op u)) ?_
  refine funext (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
  · exact ((congrArg (· ≫ 𝟙 a) (Category.id_comp f)).trans (Category.comp_id f)).symm
  · exact ((congrArg (· ≫ 𝟙 b) (Category.comp_id g)).trans (Category.comp_id g)).symm
  · exact ((congrArg (· ≫ φ) (Category.comp_id (𝟙 c'))).trans (Category.id_comp φ)).symm

/-- The value at a multi-index. -/
def readingMapApp (k : (Fin 3 → SimplexCategory)ᵒᵖ) : Y.obj k ⟶ (gridDelooping E).obj k :=
  Y.map (levelOperator k.unop (𝟙 (k.unop 2))).op ≫
    (levelUnit A hY hc (k.unop 0) (k.unop 1)).app (op (k.unop 2))

/-- **The map to the grid delooping.** -/
def readingMap : Y ⟶ gridDelooping E where
  app := readingMapApp A hY hc
  naturality {k k'} f := by
    have h₁ : Y.map f ≫ Y.map (levelOperator k'.unop (𝟙 (k'.unop 2))).op =
        Y.map (levelOperator k.unop (𝟙 (k.unop 2))).op ≫
          (((firstDirection Y (k.unop 1)).obj (op (k.unop 0))).zeroSlice.map (f.unop 2).op ≫
            (Ribbon.zeroSliceMapOf (biOperator Y (f.unop 0) (f.unop 1))).app
              (op (k'.unop 2))) := by
      refine Eq.trans ?_
        (congrArg (_ ≫ ·) (map_levelIndexMap (f.unop 0) (f.unop 1) (f.unop 2)))
      exact (Y.map_comp _ _).symm.trans ((congrArg (fun u => Y.map (Quiver.Hom.op u))
        (levelOperator_comp f.unop _ (f.unop 2) (𝟙 _)
          ((Category.id_comp _).trans (Category.comp_id _).symm))).trans
            (Y.map_comp (levelOperator k.unop (𝟙 (k.unop 2))).op _))
    have h₂ := congrArg (fun T => T.app (op (k'.unop 2)))
      (levelUnit_natural A hY hc (f.unop 0) (f.unop 1))
    have h₃ := (levelUnit A hY hc (k.unop 0) (k.unop 1)).naturality (f.unop 2).op
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ?_)
    exact Category.assoc _ _ _

end HigherFusion

end
