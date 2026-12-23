/-
Theories of curves of the two-level lax coslice, read in the undercategory of the first two
directions.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.UniversalBoundary
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Complete
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.ConstantRows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LineHorizontal

/-!
# Curves of the levels in the undercategory

A point of the total spaces of the levels over the grid without steps has an undercategory part.
It extends along the units to a map of the replacement of the first row of the two-level lax
coslice to the replacement of the undercategory of the first two directions, inverse to the first
row.  So any natural map on coloured curves to the levels has rows in the latter, naturally in the
colours, and where it is the family of a family of theories of the undercategory read through the
first row, they are in the component of that family.

## Main definitions

* `FusionFieldTheory.CosliceTwo.zeroUnder`: the undercategory parts over the grid without steps.
* `FusionFieldTheory.CircleValue.modelRows t`: the first rows of a natural map read in two
  directions.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_firstRowReading`: **the reading of the first row.**
* `FusionFieldTheory.CircleValue.π₀_mk_ofHom_modelRows_twoDirections`: **rows read back.**
* `FusionFieldTheory.CircleValue.π₀_mk_ofHom_colouredCurves`: **coloured curves over a family.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  CobordismLow
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (rowCells rowCellsFunctor decalage lineFunctor)

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- The index of a first row, read in one direction, is that index. -/
theorem rowUnit_comp_rowDegeneracy (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (d : Index 1) :
    (Functor.uncurry.obj (rowCells B)).map (rowUnit.app d) ≫
      (Colour.rowDegeneracy B).app (rowLevel.obj d) = 𝟙 _ := by
  let u : ((d.1, Codiagonal.rowPlace.op.obj (forgetLast.obj (rowLevel.obj d)).2) : Index 2) ⟶
      rowLevel.obj d := (𝟙 _, (Codiagonal.rowCollapse.app _).op)
  let v : ((d.1, Codiagonal.rowPlace.op.obj d.2) : Index 2) ⟶
      ((d.1, Codiagonal.rowPlace.op.obj (forgetLast.obj (rowLevel.obj d)).2) : Index 2) :=
    (𝟙 _, Codiagonal.rowPlace.op.map (rowUnit.app d).2)
  change (Functor.uncurry.obj B).map v ≫ (Functor.uncurry.obj B).map u = 𝟙 _
  rw [← (Functor.uncurry.obj B).map_comp, ← (Functor.uncurry.obj B).map_id]
  refine congrArg (Functor.uncurry.obj B).map (Prod.ext (Category.id_comp _)
    (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
  fin_cases i
  · exact Category.id_comp (𝟙 (d.2.unop 0))
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {F F' : Local.Diagram 1}

/-- The first rows of a natural map read in two directions. -/
def modelRows (t : forgetLast ⋙ F ⟶ model B) :
    F ⟶ Canon.InjectiveReplacement.obj (Functor.uncurry.obj (rowCells B)) :=
  (Functor.leftUnitor F).inv ≫ Functor.whiskerRight rowUnit F ≫ Functor.whiskerLeft rowLevel t ≫
    Canon.InjectiveReplacement.reindex rowLevel (Functor.uncurry.obj B)

/-- The first rows are natural in the source. -/
theorem comp_modelRows (i : F' ⟶ F) (t : forgetLast ⋙ F ⟶ model B) :
    i ≫ modelRows t = modelRows (Functor.whiskerLeft forgetLast i ≫ t) := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  simp only [modelRows, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.leftUnitor_inv_app, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (i.naturality _).symm).trans
    (Category.assoc _ _ _))

variable {U : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- A natural map of one direction read in two through a map to the first row. -/
def twoDirections (g : U ⟶ rowCells B)
    (s : F ⟶ Canon.InjectiveReplacement.obj (Functor.uncurry.obj U)) :
    forgetLast ⋙ F ⟶ model B :=
  Functor.whiskerLeft forgetLast s ≫
    Canon.InjectiveReplacement.reindex forgetLast (Functor.uncurry.obj U) ≫
      Canon.InjectiveReplacement.map (Functor.whiskerLeft forgetLast (Functor.uncurry.map g) ≫
        Colour.rowDegeneracy B)

/-- The family theory of a family read through the first row is its family theory read so. -/
theorem strictHom_familyTheory_rowTheories (g : U ⟶ rowCells B) {K : SSet.{0}}
    (l : K ⟶ coherentNat curves (Functor.uncurry.obj U)) :
    strictHom (F := (forgetLast ⋙ curves) ⋙ tensorRight K)
        (familyTheory (l ≫ Colour.rowTheories g)) =
      twoDirections g (strictHom (familyTheory l)) := by
  rw [Colour.rowTheories, ← Category.assoc, strictHom_familyTheory_postcomp,
    strictHom_familyTheory_reindex]
  exact Category.assoc _ _ _

/-- **Rows read back.** The rows of a natural map read in two directions through `g` are that map
followed by `g`. -/
theorem π₀_mk_ofHom_modelRows_twoDirections
    (hB : ∀ d, SSet.KanComplex ((Functor.uncurry.obj B).obj d)) (g : U ⟶ rowCells B)
    (s : F ⟶ Canon.InjectiveReplacement.obj (Functor.uncurry.obj U)) :
    SSet.π₀.mk (Canon.mapSpace.ofHom (modelRows (twoDirections g s))) =
      SSet.π₀.mk (Canon.mapSpace.ofHom
        (s ≫ Canon.InjectiveReplacement.map (Functor.uncurry.map g))) := by
  let η := Canon.InjectiveReplacement.unit (Functor.uncurry.obj U)
  have hs : ∀ {F₁ : Local.Diagram 1}
      (s : F₁ ⟶ Canon.InjectiveReplacement.obj (Functor.uncurry.obj U)),
      modelRows (twoDirections g s) = s ≫ modelRows (twoDirections g (𝟙 _)) := fun s ↦ by
    rw [comp_modelRows, twoDirections, twoDirections, Functor.whiskerLeft_id']
    exact congrArg (fun t ↦ modelRows (Functor.whiskerLeft forgetLast s ≫ t))
      (Category.id_comp _).symm
  rw [hs s]
  refine Canon.mapSpace.π₀_mk_ofHom_comp_left s (π₀_mk_ofHom_eq_of_comp η
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _)
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hB (rowLevel.obj x))
    (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) ?_))
  rw [← hs η, Canon.InjectiveReplacement.unit_map]
  have e : twoDirections g η = (Functor.whiskerLeft forgetLast (Functor.uncurry.map g) ≫
      Colour.rowDegeneracy B) ≫ Canon.InjectiveReplacement.unit _ := by
    rw [twoDirections, ← Category.assoc, Canon.InjectiveReplacement.whiskerLeft_unit_reindex,
      Canon.InjectiveReplacement.unit_map]
  refine NatTrans.ext (funext fun d ↦ ?_)
  rw [e]
  refine (Category.id_comp _).trans ?_
  have h := NatTrans.congr_app
    (Canon.InjectiveReplacement.whiskerLeft_unit_reindex rowLevel (Functor.uncurry.obj B)) d
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h))).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((Functor.uncurry.map g).naturality (rowUnit.app d))).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) (rowUnit_comp_rowDegeneracy B d)).trans (Category.comp_id _)

/-- The first rows preserve components. -/
theorem π₀_mk_ofHom_modelRows (hB : ∀ d, SSet.KanComplex ((Functor.uncurry.obj B).obj d))
    {t t' : forgetLast ⋙ F ⟶ model B}
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom t) = SSet.π₀.mk (Canon.mapSpace.ofHom t')) :
    SSet.π₀.mk (Canon.mapSpace.ofHom (modelRows t)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (modelRows t')) :=
  Canon.mapSpace.π₀_mk_ofHom_comp_left _ (Canon.mapSpace.π₀_mk_ofHom_comp_left _
    (Canon.mapSpace.π₀_mk_ofHom_comp_right (Canon.mapSpace.π₀_mk_ofHom_whiskerLeft rowLevel
      (Canon.InjectiveReplacement.isInjectivelyFibrant hB) h)
        (Canon.InjectiveReplacement.reindex rowLevel _)))

/-- **Rows of a family.** Rows of a natural map in the component of one read in two directions
through `g`, followed by a map inverse to `g`, are in the component of the original map. -/
theorem π₀_mk_ofHom_modelRows_comp (hB : ∀ d, SSet.KanComplex ((Functor.uncurry.obj B).obj d))
    (hU : ∀ d, SSet.KanComplex ((Functor.uncurry.obj U).obj d)) {g : U ⟶ rowCells B}
    {R : Canon.InjectiveReplacement.obj (Functor.uncurry.obj (rowCells B)) ⟶
      Canon.InjectiveReplacement.obj (Functor.uncurry.obj U)}
    (hR : Functor.uncurry.map g ≫ Canon.InjectiveReplacement.unit _ ≫ R =
      Canon.InjectiveReplacement.unit _)
    {t : forgetLast ⋙ F ⟶ model B} (i : F' ⟶ F)
    {s : F' ⟶ Canon.InjectiveReplacement.obj (Functor.uncurry.obj U)}
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom (Functor.whiskerLeft forgetLast i ≫ t)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (twoDirections g s))) :
    SSet.π₀.mk (Canon.mapSpace.ofHom (i ≫ modelRows t ≫ R)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom s) := by
  rw [← Category.assoc, comp_modelRows]
  refine (Canon.mapSpace.π₀_mk_ofHom_comp_right ((π₀_mk_ofHom_modelRows hB h).trans
    (π₀_mk_ofHom_modelRows_twoDirections hB g s)) R).trans ?_
  refine Eq.trans ?_ (congrArg (fun z ↦ SSet.π₀.mk (Canon.mapSpace.ofHom z)) (Category.comp_id s))
  rw [Category.assoc]
  refine Canon.mapSpace.π₀_mk_ofHom_comp_left s (π₀_mk_ofHom_eq_of_comp
    (Canon.InjectiveReplacement.unit _)
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _)
    (Canon.InjectiveReplacement.isInjectivelyFibrant hU) ?_)
  rw [← Category.assoc, Canon.InjectiveReplacement.unit_map, Category.assoc, hR, Category.comp_id]

end FusionFieldTheory.CircleValue

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3)

/-- The first factor of the pins over the grid without steps. -/
def zeroPart : (levels Z).flip ⋙ zeroGrid ⟶ byLength.obj (gridUnder Z) ⋙ zeroGrid :=
  Functor.whiskerRight ((flipFunctor _ _ _).map (toUnder Z)) zeroGrid

/-- The undercategory parts of the levels over the grid without steps. -/
def zeroUnder : ((levels Z).flip ⋙ zeroGrid) ⋙ lineEntry ⟶
    Codiagonal.obj (decalage (firstTwo.obj Z)) :=
  Functor.whiskerRight (zeroPart Z) lineEntry ≫
    (zeroLengthIso (gridUnder Z)).inv ≫ Codiagonal.underFunctor.map (gridPowerZeroIso Z).inv

/-- The sections over the grid without steps lie over the undercategory. -/
theorem zeroPinned_zeroUnder :
    Codiagonal.underFunctor.map (gridPowerZeroIso Z).hom ≫ (zeroLengthIso (gridUnder Z)).hom ≫
      Functor.whiskerRight (zeroPinned Z) lineEntry ≫ zeroUnder Z = 𝟙 _ := by
  have h : zeroPinned Z ≫ zeroPart Z = 𝟙 (byLength.obj (gridUnder Z) ⋙ zeroGrid) := by
    refine NatTrans.ext (funext fun r ↦ NatTrans.ext (funext fun n ↦ ?_))
    have h₀ : ((zeroPinned Z).app r).app n ≫ (((toUnder Z).app n).app r).app (op (zeroIndex 2)) =
        𝟙 (((byLength.obj (gridUnder Z) ⋙ zeroGrid).obj r).obj n) := by
      obtain ⟨n⟩ := n
      exact zeroPinned_toUnder Z r n
    exact h₀
  rw [zeroUnder, ← Functor.whiskerRight_comp_assoc, h, Functor.whiskerRight_id', Category.id_comp]
  refine (congrArg (Codiagonal.underFunctor.map _ ≫ ·)
    (Iso.hom_inv_id_assoc (zeroLengthIso (gridUnder Z)) _)).trans ?_
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg Codiagonal.underFunctor.map
    (gridPowerZeroIso Z).hom_inv_id).trans (CategoryTheory.Functor.map_id _ _))

/-- The cells over the grid without steps are distinct in the total space. -/
theorem mono_pointUnit (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (r : ℕ) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    Mono (((pointUnit T).app (r : SegalGamma)).app k) := by
  let C := T.obj (op (k.unop 0))
  have hp : IsIso (Codiagonal.planeHom (𝟙 (⦋0⦌ : SimplexCategory)) (𝟙 ⦋0⦌)) :=
    (isIso_pi_iff _).2 fun i ↦ by fin_cases i <;> exact inferInstanceAs (IsIso (𝟙 _))
  have := Codiagonal.mono_toLevels_app C r
  have : IsIso ((C.obj (r : SegalGamma)).map
      (Codiagonal.planeHom (𝟙 (⦋0⦌ : SimplexCategory)) (𝟙 ⦋0⦌)).op) := Functor.map_isIso _ _
  have h : Mono ((((pointUnit T).app (r : SegalGamma)).app k) ≫
      Codiagonal.restrict C r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)) :=
    (Codiagonal.ofSquares_restrict C r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)) ▸
      mono_comp ((C.obj (r : SegalGamma)).map
        (Codiagonal.planeHom (𝟙 (⦋0⦌ : SimplexCategory)) (𝟙 ⦋0⦌)).op) _
  exact @mono_of_mono _ _ _ _ _ _ _ h

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)

include hZ in
/-- **The reading of the first row**: the undercategory parts over the grid without steps extend
to the replacements, and the extension is inverse to the first row. -/
theorem exists_firstRowReading :
    ∃ R : Canon.InjectiveReplacement.obj
        (Functor.uncurry.obj (rowCells (familyObj (levels Z)))) ⟶
        CircleValue.underDiagram (firstTwo.obj Z),
      Functor.uncurry.map (pointUnit (levels Z)) ≫ Canon.InjectiveReplacement.unit _ ≫ R =
        Functor.uncurry.map (zeroUnder Z) ≫ Canon.InjectiveReplacement.unit _ ∧
      Functor.uncurry.map (firstRow Z) ≫ Canon.InjectiveReplacement.unit _ ≫ R =
        Canon.InjectiveReplacement.unit _ := by
  have hC : IsTarget (firstTwo.obj Z) :=
    CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
        (HigherCat.Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ))
  have hD : IsTarget (decalage (firstTwo.obj Z)) := Codiagonal.isTarget_decalage hC
  have hF : Canon.IsInjectivelyFibrant (CircleValue.underDiagram (firstTwo.obj Z)) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦
      Canon.mapSpace.kanComplex (Canon.InjectiveReplacement.isInjectivelyFibrant fun d ↦ hD.kan d)
  have : ∀ d, Mono ((Functor.uncurry.map (pointUnit (levels Z))).app d) := fun d ↦
    mono_pointUnit (levels Z) d.1 d.2
  have : Mono (Functor.uncurry.map (pointUnit (levels Z))) := NatTrans.mono_of_mono_app _
  obtain ⟨R, hR⟩ := hF (Functor.uncurry.map (pointUnit (levels Z)) ≫
      Canon.InjectiveReplacement.unit (Functor.uncurry.obj (rowCells (familyObj (levels Z)))))
    (@mono_comp _ _ _ _ _ _ ‹_› _ (CobordismGeneral.Values.mono_unit _))
    (fun d ↦ (Bridge.isWeakEquivalence_iff _).2 ((isWeakEquivalence_pointUnit _ d.1 d.2).comp
      ((Bridge.isWeakEquivalence_iff _).1
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ d))))
    (Functor.uncurry.map (zeroUnder Z) ≫ Canon.InjectiveReplacement.unit _)
  refine ⟨R, (Category.assoc _ _ _).symm.trans hR, ?_⟩
  let q := Codiagonal.underFunctor.map (gridPowerZeroIso Z).hom ≫
    (zeroLengthIso (gridUnder Z)).hom ≫ Functor.whiskerRight (zeroPinned Z) lineEntry
  have hq : q ≫ zeroUnder Z = 𝟙 _ :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans
      (zeroPinned_zeroUnder Z)
  have hf : firstRow Z = q ≫ pointUnit (levels Z) :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  refine (congrArg (· ≫ _) ((congrArg Functor.uncurry.map hf).trans
    (Functor.map_comp _ _ _))).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans hR)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Functor.map_comp _ _ _).symm.trans
    ((congrArg Functor.uncurry.map hq).trans (CategoryTheory.Functor.map_id _ _)))).trans ?_)
  exact Category.id_comp _

end FusionFieldTheory.CosliceTwo

namespace FusionFieldTheory.CircleValue

variable {Z : Canon.GammaSpace.{0} 3}
  {R : Canon.InjectiveReplacement.obj
    (Functor.uncurry.obj (rowCells (CosliceTwo.familyObj (CosliceTwo.levels Z)))) ⟶
      underDiagram (CosliceTwo.firstTwo.obj Z)}

/-- **Coloured curves over a family.** Where a natural map on coloured curves, read in two
directions, is a family of theories of the undercategory read through the first row, its rows are
that family. -/
theorem π₀_mk_ofHom_colouredCurves (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z)
    (hR : Functor.uncurry.map (CosliceTwo.firstRow Z) ≫ Canon.InjectiveReplacement.unit _ ≫ R =
      Canon.InjectiveReplacement.unit _)
    {F : Local.Diagram 1} (t : forgetLast ⋙ F ⟶ model (CosliceTwo.familyObj (CosliceTwo.levels Z)))
    {K : SSet.{0}} (i : curves ⋙ tensorRight K ⟶ F)
    (l : K ⟶ coherentNat curves
      (Functor.uncurry.obj (Codiagonal.obj (decalage (CosliceTwo.firstTwo.obj Z)))))
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom (Functor.whiskerLeft forgetLast i ≫ t)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (strictHom (F := (forgetLast ⋙ curves) ⋙ tensorRight K)
        (familyTheory (l ≫ Colour.rowTheories (CosliceTwo.firstRow Z)))))) :
    SSet.π₀.mk (Canon.mapSpace.ofHom (i ≫ modelRows t ≫ R)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (strictHom (familyTheory l))) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
    (CosliceTwo.isSymmetricMonoidalComplete_levels hZ hZ')
  have hD : IsTarget (decalage (CosliceTwo.firstTwo.obj Z)) :=
    Codiagonal.isTarget_decalage (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
        (HigherCat.Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ)))
  exact π₀_mk_ofHom_modelRows_comp
    (U := Codiagonal.obj (decalage (CosliceTwo.firstTwo.obj Z))) (fun d ↦ hT.kan d)
    (fun x ↦ Canon.mapSpace.kanComplex
      (Canon.InjectiveReplacement.isInjectivelyFibrant fun d ↦ hD.kan d)) hR i
    (h.trans (congrArg (fun z ↦ SSet.π₀.mk (Canon.mapSpace.ofHom z))
      (strictHom_familyTheory_rowTheories (CosliceTwo.firstRow Z) l)))

end FusionFieldTheory.CircleValue
