/-
The hubs of the last objects of carried values.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.DeadFold
import Canon.Lemmas.HigherCat.LoopGammaMonoidal

/-!
# The last objects in the hubs

Values which follow the changes of label carry the last objects from the label zero.  There the
hub has one component, so at the label of one circle the last object of every family lies in the
hub in the component of the identity, that is of the regular bimodule category.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.exists_mark_lastObj`: carried last objects.
* `FusionFieldTheory.CosliceTwo.SquareValues.nonempty_lastObj_equivalence`: **the regular label.**
-/

open CategoryTheory CategoryTheory.Limits Bicategory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open TensorCat TensorCat.FinBimodCat
open CartesianMonoidalCategory (lift)
open FusionFieldTheory.Codiagonal (IsBelow)
open FusionFieldTheory.Dualizable (pt objMark)
open FusionFieldTheory.Boundary (cellsMarkMap)
open FusionFieldTheory.Handles (labelHubMap markMapToHub stepSpaceMap_closedLabel_hub)
open TensorCat.FinTensorCat (vect)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The images of a retraction. -/
theorem map_comp_eq_id {C D : Type*} [Category C] [Category D] (K : C ⥤ D) {a b : C} {f : a ⟶ b}
    {g : b ⟶ a} (h : f ≫ g = 𝟙 a) : K.map f ≫ K.map g = 𝟙 _ := by
  rw [← K.map_comp, h, K.map_id]

/-- The arrows with ends at a point have points: the degenerate arrows with constant paths. -/
theorem nonempty_endsDomain {Z : Canon.GammaSpace.{0} 3} {m : ℕ}
    (x : ((levelsModel Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) : Nonempty (((endsDomain Z m x).obj q) _⦋0⦌) := by
  let S : levelsFamily Z ⦋0⦌ ⟶ levelsFamily Z ⦋1⦌ := Functor.curry.map (modelFunctor.map
    ((levels Z).map (SimplexCategory.σ (0 : Fin 1)).op))
  have hS : ∀ e, S ≫ vertexFamily Z e = 𝟙 _ := fun e ↦ by
    have h : (SimplexCategory.σ (0 : Fin 1)).op ≫ (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op =
        𝟙 (op ⦋0⦌) :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact map_comp_eq_id (levels Z ⋙ modelFunctor ⋙ Functor.curry) h
  let s : levelsModel Z m ⦋0⦌ ⟶ levelsModel Z m ⦋1⦌ := S.app (m : SegalGamma)
  have hs : ∀ e, s ≫ vertexModel Z m e = 𝟙 _ := fun e ↦
    NatTrans.congr_app (hS e) (m : SegalGamma)
  have hb : (pointMapOf _ x ≫ s) ≫ bothEnds Z m = lift (pointMapOf _ x) (pointMapOf _ x) := by
    rw [CartesianMonoidalCategory.comp_lift, Category.assoc, Category.assoc, hs, hs,
      Category.comp_id]
  let t : 𝟙_ _ ⟶ endsDomain Z m x :=
    hoPullbackMk (pointMapOf _ x ≫ s) (𝟙 _) (lift (pointMapOf _ x) (pointMapOf _ x) ≫ constPaths _)
      (by rw [Category.assoc, constPaths_eval, Category.comp_id, hb])
      (by rw [Category.assoc, constPaths_eval, Category.comp_id, Category.id_comp])
  exact ⟨(t.app q).app (op ⦋0⦌) PUnit.unit⟩

/-- A transported identity keeps its component. -/
theorem π₀_mk_eq_idHom_of_eq {X : NUpleSimplicialSpace.{0} 3} {x g : X.Obj} (h : x = g)
    {a : (X.homSpace x x).Obj} {b : (X.homSpace g g).Obj} (hab : b ≍ a)
    (ha : SSet.π₀.mk a = SSet.π₀.mk (X.idHom x)) : SSet.π₀.mk b = SSet.π₀.mk (X.idHom g) := by
  subst h
  obtain rfl := eq_of_heq hab
  exact ha

/-- Marks of objects follow maps. -/
theorem mapPoint_cellsMap_objMark {X X' : NUpleSimplicialSpace.{0} 2} (φ : X ⟶ X') (x : X.Obj) :
    mapPoint (HigherCat.Bridge.cellsMap 1 φ) (objMark X x) = objMark X' (objMap φ x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (φ.naturality (toZero ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌))).op) (op ⦋0⦌)) x

/-- The loops at the label zero have one component of marks. -/
theorem π₀_mk_mark_loops_eq {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidal A) (e : (A.obj (0 : ℕ)).Obj)
    (a b : levelPoint (((A.obj (0 : ℕ)).homSpace (gammaBase A e (0 : ℕ))
      (gammaBase A e (0 : ℕ))).cells 1) 0) : SSet.π₀.mk a = SSet.π₀.mk b := by
  refine ((hA.loopGamma (n := 2) (k := 1) e).isWeakEquivalence_toUnit_obj_zero
    (op ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)))).bijective_mapπ₀.1 ?_
  exact (SSet.mapπ₀_mk _ a).trans (SSet.mapπ₀_mk _ b).symm

namespace SquareValues

/-- The last objects of values which receive carried values are images of marks. -/
theorem exists_mark_lastObj {F Y F' Y' : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    {V : SquareValues F Y} {V' : SquareValues F' Y'} {φ : F ⟶ F'} {ψ : Y ⟶ Y'}
    (h : IsCarried V V' φ ψ) (x : (F.obj (op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌))) _⦋0⦌) {N : ℕ}
    {hW' : IsMarked (pinnedMark (stepSpace Y'))} (D : RectangleData F' ⦋N⦌) :
    ∃ b : levelPoint (stepSpace Y) 0,
      (V'.lastObj D : MarkedBicat hW').mark = mapPoint (stepSpaceMap ψ) b := by
  let l := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1
  refine ⟨show levelPoint (stepSpace Y) 0 from
    (show (Y.obj (op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌))) _⦋0⦌ from V.valueAt l x), ?_⟩
  refine (V'.markAt_rowPoint D l _ _ _ 0).trans ?_
  have e := (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h.value
    (op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌))) (op ⦋0⦌)) ((l, x) :
      (⦋0⦌ ⟶ ⦋1⦌) × ((F.obj (op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌))) _⦋0⦌)))
  refine Eq.trans ?_ e
  have hl : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 ≫ l = l := SimplexCategory.const_comp _ _ _
  exact (V'.rectValue_congr D hl rfl rfl (isBelow_self _) (isBelow_self _)).trans
    ((V'.valueAt_last _).trans (V'.valueAt_last _).symm)

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  {V : ∀ m : ℕ, SquareValues (endsDomain Z m (totalPoint Z m (unitPointAt z₀ m)))
    (closedSteps (Z := Z) m (unitStep y m))}
  (hV : ∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)),
    IsCarried (V m) (V m')
      (endsLabel f (levelsFamily_map_totalPoint f (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)))
      (closedLabel f y))
  {k : Type} [Field k] [PerfectField k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
  {e : (A.obj (0 : ℕ)).Obj} (hobj : P.obj (vect k) = gammaBase A e (1 : ℕ))
  (L : FinBimodCat k (vect k) (vect k) →
    ((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
  (hL : ∀ M, L M ≍ P.one M)
  {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (hC : ∀ m : SegalGamma, IsCompleteNFoldSegal (relHom (F.map (SegalGamma.unitHom m))))
  {Θ : ∀ m : SegalGamma, (A.obj m).homSpace (gammaBase A e m) (gammaBase A e m) ⟶
    relHom (F.map (SegalGamma.unitHom m))}
  (hΘ : ∀ m K, IsWeakEquivalence ((Θ m).app K))
  (hΘn : ∀ {m m' : SegalGamma} (f : m ⟶ m'), labelHubMap e f ≫ Θ m' =
    Θ m ≫ relHomMap (𝟙 _) (F.map f) (Handles.map_unitHom_comp F f))
  (ω : HigherCat.Bridge.ofGammaSpace Z ⟶ F)

include hV hobj hL hΘ hΘn in
/-- **The last objects lie in the component of the regular label** in the hub of one circle. -/
theorem nonempty_lastObj_equivalence {N : ℕ}
    (D : RectangleData (endsDomain Z 1 (totalPoint Z 1 (unitPointAt z₀ 1))) ⦋N⦌) :
    Nonempty (Bicategory.Equivalence
      ((cellsMarkMap (isCompleteNFoldSegal_homSpace P.complete _ _) (hC (1 : ℕ))
          (Θ (1 : ℕ))).pseudofunctor.obj
        (pt (isCompleteNFoldSegal_homSpace P.complete _ _) (L (regular (vect k)))))
      ((markMapToHub (hC (1 : ℕ)) (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).1
          (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).2
          (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1
            (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _)))).pseudofunctor.obj
        ((V 1).lastObj D))) := by
  refine ⟨(Extension.nonempty_equivalence_of_π₀_eq
    (fun a ↦ (hC (1 : ℕ)).1.1.isSegalSpace_cells_row (by omega) a)
    (fun b ↦ (hC (1 : ℕ)).1.1.isSegalSpace_cells_column one_pos (by omega) b) ?_).some⟩
  let u := gammaBase A e
  let f : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ) := SegalGamma.unitHom (1 : ℕ)
  obtain ⟨x⟩ := nonempty_endsDomain (totalPoint Z 0 (unitPointAt z₀ 0))
    (op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌))
  obtain ⟨b, hb⟩ := exists_mark_lastObj (hW' := isMarked_pinned
    (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).1
    (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).2) (hV f) x D
  let ψ₀ := hubLabel 0 y ≫ HigherCat.Bridge.cellsMap 1
    (relHomMap (ω.app (0 : ℕ)) (ω.app (0 : ℕ)) (ω.naturality _))
  let i₀ := objMark _ ((A.obj (0 : ℕ)).idHom (u (0 : ℕ)))
  obtain ⟨c, hc⟩ := (hΘ (0 : ℕ) (op ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)))).bijective_mapπ₀.2
    (SSet.π₀.mk (mapPoint ψ₀ b))
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  have hb₀ : SSet.π₀.mk (mapPoint ψ₀ b) =
      SSet.π₀.mk (mapPoint (HigherCat.Bridge.cellsMap 1 (Θ (0 : ℕ))) i₀) :=
    hc.symm.trans ((SSet.mapπ₀_mk _ _).trans
      (π₀_mk_app_eq _ (π₀_mk_mark_loops_eq P.monoidal.1 e c i₀)))
  have hreg : SSet.π₀.mk (L (regular (vect k))) =
      SSet.π₀.mk ((A.obj (1 : ℕ)).idHom (u (1 : ℕ))) :=
    π₀_mk_eq_idHom_of_eq hobj (hL _) ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace P.complete _ _) _ _).1 (P.one_regular (vect k)))
  change SSet.π₀.mk (mapPoint (HigherCat.Bridge.cellsMap 1 (Θ (1 : ℕ)))
    (objMark _ (L (regular (vect k))))) = SSet.π₀.mk (mapPoint _ ((V 1).lastObj D).mark)
  rw [hb]
  refine (π₀_mk_app_eq _ (π₀_mk_app_eq _ hreg)).trans ?_
  refine Eq.symm (Eq.trans (congrArg (fun t ↦ SSet.π₀.mk (mapPoint t b))
    (stepSpaceMap_closedLabel_hub ω y f)) ?_)
  refine (π₀_mk_app_eq _ hb₀).trans ?_
  refine (congrArg (fun t ↦ SSet.π₀.mk (mapPoint (HigherCat.Bridge.cellsMap 1 t) i₀))
    (hΘn f).symm).trans (congrArg SSet.π₀.mk ?_)
  refine (mapPoint_cellsMap_objMark _ _).trans
    (Eq.trans (congrArg (objMark _) ?_) (mapPoint_cellsMap_objMark _ _).symm)
  exact Eq.trans (b := objMap (Θ (1 : ℕ)) (objMap (labelHubMap e f)
      ((A.obj (0 : ℕ)).idHom (u (0 : ℕ))))) rfl
    (congrArg (objMap (Θ (1 : ℕ))) (objMap_homSpaceMapOfEq_idHom _ _))

end SquareValues

end FusionFieldTheory.CosliceTwo
