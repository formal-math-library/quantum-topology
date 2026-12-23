/-
The lift of a theory of curves to the décalage, with its track.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.Curves
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.StrictShift
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# The track of a lifted theory of curves

The outer faces of the cells of the décalage and the first rows of its projection to the base are
joined by the paths that the homotopy fibre product carries. So a theory in the undercategory
whose value at the point projects to that of a theory of curves has, in the total simplicial
space of the target, outer rows in the component of the rows of that theory collapsed onto the
squares: one path of theories, natural in the index of curves.

## Main definitions

* `FusionFieldTheory.CircleValue.outerCells`: the outer faces of the décalage.
* `FusionFieldTheory.CircleValue.collapseCells`: rows as cells degenerate in the second direction.

## Main results

* `FusionFieldTheory.CircleValue.mapπ₀_postcomp_eq_of_pathGamma`: maps joined by paths.
* `FusionFieldTheory.CircleValue.baseUnit_map_collapseCells`: a collapsed row is the row.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Canon.Bordism CobordismLow
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Codiagonal (decalage decalageLeg unitLeg decalageProj proj rowCells
  constantColumns baseUnit cellsAt cellsMap shiftTail rowCollapse)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

variable (C) in
/-- The outer faces of the cells of the décalage. -/
abbrev outerCells : decalage C ⟶ C :=
  plainHom (decalageShift C)

variable (C) in
/-- A row as cells degenerate in the second direction. -/
def collapseCells : constantColumns (rowCells C) ⟶ C where
  app r := Functor.whiskerRight (NatTrans.op rowCollapse) (C.obj r)
  naturality r r' f := by
    refine NatTrans.ext (funext fun q ↦ ?_)
    exact ((C.map f).naturality (rowCollapse.app q.unop).op).symm

/-- Maps of total simplicial spaces compose as the maps of diagrams do. -/
theorem codiagonalMap_comp {A B D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : A ⟶ B)
    (β : B ⟶ D) : Codiagonal.map (α ≫ β) = Codiagonal.map α ≫ Codiagonal.map β := by
  have h : Codiagonal.diagramMap (α ≫ β) = Codiagonal.diagramMap α ≫ Codiagonal.diagramMap β := by
    refine NatTrans.ext (funext fun x ↦ ?_)
    rw [NatTrans.comp_app]
    simp only [Codiagonal.diagramMap, Codiagonal.modelMap, CategoryTheory.Functor.map_comp,
      Canon.InjectiveReplacement.map_comp, Canon.mapSpace.postcomp_comp]
    rfl
  rw [Codiagonal.map, h, CategoryTheory.Functor.map_comp]
  rfl

/-- The identity of a diagram gives that of its total simplicial space. -/
theorem codiagonalMap_id (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    Codiagonal.map (𝟙 A) = 𝟙 (Codiagonal.obj A) := by
  have h : Codiagonal.diagramMap (𝟙 A) = 𝟙 (Codiagonal.diagram A) := by
    refine NatTrans.ext (funext fun x ↦ ?_)
    rw [NatTrans.id_app]
    simp only [Codiagonal.diagramMap, Codiagonal.modelMap, CategoryTheory.Functor.map_id,
      Canon.InjectiveReplacement.map_id, Canon.mapSpace.postcomp_id]
    rfl
  exact (congrArg Functor.curry.map h).trans (Functor.curry.map_id _)

/-- **Natural maps joined by natural paths induce the same map on components of theories.** -/
theorem mapπ₀_postcomp_eq_of_pathGamma
    (hC : ∀ d : CobordismLow.Local.Index 2, SSet.KanComplex ((Functor.uncurry.obj C).obj d))
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (H : D ⟶ pathGamma C)
    (F : CobordismLow.Local.Diagram 1) :
    SSet.mapπ₀ (coherentNat.postcomp F
        (Functor.uncurry.map (Codiagonal.map (H ≫ pathGamma.ev C 0)))) =
      SSet.mapπ₀ (coherentNat.postcomp F
        (Functor.uncurry.map (Codiagonal.map (H ≫ pathGamma.ev C 1)))) := by
  let k : C ⟶ pathGamma C :=
    { app := fun m ↦
        { app := fun M ↦ pathSpace.const ((C.obj m).obj M)
          naturality := fun _ _ φ ↦ (pathSpace.const_map ((C.obj m).map φ)).symm }
      naturality := fun _ _ f ↦ by
        refine NatTrans.ext (funext fun M ↦ ?_)
        exact (pathSpace.const_map ((C.map f).app M)).symm }
  let P := Functor.uncurry.map (Codiagonal.map k)
  have hk : ∀ i, k ≫ pathGamma.ev C i = 𝟙 C := fun i ↦ by
    refine NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun M ↦ ?_))
    exact pathSpace.const_ev _ i
  have hY : ∀ d : CobordismLow.Local.Index 2,
      SSet.KanComplex ((Functor.uncurry.obj (pathGamma C)).obj d) := fun d ↦
    have : SSet.KanComplex ((C.obj d.1).obj d.2) := hC d
    kanComplex_pathSpace ((C.obj d.1).obj d.2)
  have kan : ∀ {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2},
      (∀ d, SSet.KanComplex ((Functor.uncurry.obj B).obj d)) →
      ∀ x, SSet.KanComplex ((Functor.uncurry.obj (Codiagonal.obj B)).obj x) := fun hB x ↦
    Canon.mapSpace.kanComplex (Canon.InjectiveReplacement.isInjectivelyFibrant hB)
  have hP : IsWeakEquivalence (coherentNat.postcomp F P) := by
    refine Bridge.isWeakEquivalence_postcomp F (fun x ↦ ?_) (kan hC) (kan hY)
    exact (Bridge.isWeakEquivalence_iff _).1
      (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
        (fun d ↦ (Bridge.isWeakEquivalence_iff _).2 (Bridge.isWeakEquivalence_obj_map
          (β := Functor.uncurry.map k) (fun d' ↦ isWeakEquivalence_pathSpace_const _) d))
        (Canon.InjectiveReplacement.isInjectivelyFibrant hC)
        (Canon.InjectiveReplacement.isInjectivelyFibrant hY) _)
  have hcomp : ∀ (i : Fin 2), Functor.uncurry.map (Codiagonal.map (H ≫ pathGamma.ev C i)) =
      Functor.uncurry.map (Codiagonal.map H) ≫
        Functor.uncurry.map (Codiagonal.map (pathGamma.ev C i)) := fun i ↦ by
    rw [codiagonalMap_comp, Functor.map_comp]
  have hsec : ∀ (i : Fin 2) y, SSet.mapπ₀ (coherentNat.postcomp F
      (Functor.uncurry.map (Codiagonal.map (pathGamma.ev C i))))
        (SSet.mapπ₀ (coherentNat.postcomp F P) y) = y := fun i y ↦ by
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine congrArg SSet.π₀.mk ?_
    have e : P ≫ Functor.uncurry.map (Codiagonal.map (pathGamma.ev C i)) = 𝟙 _ := by
      rw [← Functor.map_comp]
      rw [← codiagonalMap_comp, hk, codiagonalMap_id]
      exact Functor.uncurry.map_id _
    exact congrArg (fun β ↦ (coherentNat.postcomp F β).app (op ⦋0⦌) y) e
  funext z
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
  obtain ⟨y, hy⟩ := hP.bijective_mapπ₀.2 (SSet.mapπ₀ (coherentNat.postcomp F
    (Functor.uncurry.map (Codiagonal.map H))) (SSet.π₀.mk z))
  have key : ∀ i : Fin 2, SSet.mapπ₀ (coherentNat.postcomp F
      (Functor.uncurry.map (Codiagonal.map (H ≫ pathGamma.ev C i)))) (SSet.π₀.mk z) = y :=
    fun i ↦ by
      refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ (coherentNat.postcomp F
        (Functor.uncurry.map (Codiagonal.map (pathGamma.ev C i))))) hy.symm).trans (hsec i y))
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, hcomp]
      rfl
  exact (key 0).trans (key 1).symm

variable (C) in
/-- The paths of the homotopy fibre product, in the cells without the first vertex. -/
def pathCells : hoPullbackFunctor (decalageLeg C) (unitLeg C) ⟶ cellsAt C (𝟭 _) ⋙ ihom Δ[1] where
  app d := hoPullback.path ((decalageLeg C).app d) ((unitLeg C).app d) ≫
    (ihom Δ[1]).map ((fst (cellsAt C (𝟭 _)) (cellsAt C Codiagonal.colLevels)).app d)
  naturality d d' f := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (hoPullback.map_path _ _ _ ((decalageLeg C).naturality f).symm
        ((unitLeg C).naturality f).symm)).trans
      ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
    exact congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).symm.trans
      ((congrArg (ihom Δ[1]).map ((fst (cellsAt C (𝟭 _)) _).naturality f)).trans
        (Functor.map_comp _ _ _)))

variable (C) in
/-- The paths between the outer faces of the décalage and the collapsed first rows. -/
def decalagePath : decalage C ⟶ pathGamma C :=
  Functor.curry.map (pathCells C) ≫ (Functor.currying.unitIso.app (pathGamma C)).inv

/-- The paths start at the outer faces and end at the collapsed first rows. -/
theorem decalagePath_ev :
    decalagePath C ≫ pathGamma.ev C 0 = outerCells C ∧
      decalagePath C ≫ pathGamma.ev C 1 = decalageProj C ≫ collapseCells C := by
  constructor <;> refine NatTrans.ext (funext fun r ↦ NatTrans.ext (funext fun q ↦ ?_))
  · refine (congrArg (· ≫ pathSpace.ev _ 0) (Category.comp_id _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathSpace.map_ev _ 0)).trans
        ((Category.assoc _ _ _).symm.trans ?_)))
    refine (congrArg (· ≫ _) (hoPullback.condition₀ _ _).symm).trans
      ((Category.assoc _ _ _).trans ?_)
    exact congrArg (hoPullback.fst _ _ ≫ ·) (lift_fst _ _)
  · refine (congrArg (· ≫ pathSpace.ev _ 1) (Category.comp_id _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathSpace.map_ev _ 1)).trans
        ((Category.assoc _ _ _).symm.trans ?_)))
    refine (congrArg (· ≫ _) (hoPullback.condition₁ _ _).symm).trans
      ((Category.assoc _ _ _).trans (Eq.trans ?_ (congrArg (· ≫ _) (Category.comp_id _)).symm))
    refine (congrArg (hoPullback.snd _ _ ≫ ·) (tensorHom_fst _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg
        ((hoPullback.snd _ _ ≫ fst _ _) ≫ ·) ?_))
    change (C.map (𝟙 r)).app _ ≫ _ = _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rfl

/-- The value of a collapsed row is the row, as a simplex of the total simplicial space. -/
theorem baseUnit_map_collapseCells (x : CobordismLow.Local.Index 1) :
    (Functor.uncurry.map (baseUnit (rowCells C) ≫ Codiagonal.map (collapseCells C))).app x =
      (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app (rowLevel.obj x) ≫
        (rowFill C).app x := by
  let p := Codiagonal.planeFunctor.obj x
  let tri := (CobordismLow.Local.part (Codiagonal.triangle x.1 (x.2.unop 0))).ι
  have hnat : CobordismLow.Local.levelMap (constantColumns (rowCells C)) p ≫
      Canon.mapSpace.postcomp (CobordismLow.Local.corep p)
        (Codiagonal.modelMap (collapseCells C)) =
      (Functor.uncurry.map (collapseCells C)).app p ≫ CobordismLow.Local.levelMap C p := by
    refine (cancel_mono (CobordismLow.Local.evalModel C p).hom).1 ?_
    rw [CobordismLow.Local.levelMap, CobordismLow.Local.levelMap]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine (congrArg (fun t ↦ _ ≫ _ ≫ t)
      (Canon.mapSpace.postcomp_evalCorep p (Codiagonal.modelMap (collapseCells C)))).trans ?_
    refine (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans ?_
    exact congrArg (fun t ↦ NatTrans.app t p)
      (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map (collapseCells C)))
  have hpre : Canon.mapSpace.precomp tri (CobordismLow.Local.model (constantColumns (rowCells C))) ≫
      Canon.mapSpace.postcomp _ (Codiagonal.modelMap (collapseCells C)) =
      Canon.mapSpace.postcomp _ (Codiagonal.modelMap (collapseCells C)) ≫
        Canon.mapSpace.precomp tri (CobordismLow.Local.model C) := rfl
  refine Eq.trans (b := (Functor.uncurry.obj C).map (rowSquare.app x) ≫
    CobordismLow.Local.levelMap C p ≫ Canon.mapSpace.precomp tri (CobordismLow.Local.model C)) ?_ ?_
  · change (((Codiagonal.squaresIso (rowCells C)).hom.app x.1).app x.2 ≫
      (CobordismLow.Local.levelMap (constantColumns (rowCells C)) p ≫
        Canon.mapSpace.precomp tri _)) ≫ Canon.mapSpace.postcomp _ _ = _
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hpre).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat).trans
        (Category.assoc _ _ _)))))).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine congrArg (· ≫ _) ?_
    change (C.obj x.1).map _ ≫ (C.obj x.1).map _ = (C.map (𝟙 x.1)).app _ ≫ (C.obj x.1).map _
    rw [← Functor.map_comp, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    refine congrArg (C.obj x.1).map (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i
    · rfl
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))
  · exact (congrArg ((Functor.uncurry.obj C).map (rowSquare.app x) ≫ ·)
      (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).naturality
          (rowSquare.app x))).trans (Category.assoc _ _ _)))

end FusionFieldTheory.CircleValue
