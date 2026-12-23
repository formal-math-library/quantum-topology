import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.Strings
import Canon.Lemmas.HigherCat.EvaluationInvertible

/-!
# Arrows as modules over the trivial algebra

Every arrow from `x` to `y` is a left module over the identity monad of a unit object, tensored with
the identity of `y`. With the unit as right module it has the constant bar resolution at itself.

## Main definitions

* `HigherFusion.ArrowModules.arrowLeftModule`: an arrow as a left module.
* `HigherFusion.ArrowModules.unitRightModule`: the unit as a right module.

## Main results

* `HigherFusion.ArrowModules.isBarDiagram_arrow`: the constant bar resolution.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.ArrowModules

open CellStrings ModulePairs

/-- Images of objects under composites. -/
theorem objMap_comp_apply {n : ℕ} {X Y Z : NUpleSimplicialSpace.{0} n} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X.Obj) : objMap (f ≫ g) x = objMap g (objMap f x) :=
  rfl

/-- The cell of the walking arrow under a cell of the walking modules: the module object `0` lies
over the source, the others over the target. -/
def arrowCell {K : (Fin 3 → SimplexCategory)ᵒᵖ} (w : (moduleCells Set.univ).obj K) :
    K.unop ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2) :=
  Fin.cases (SimplexCategory.Hom.mk ⟨fun i => if w.1.obj i = 0 then (0 : Fin 2) else 1,
      fun i j h => by
        by_cases hj : w.1.obj j = 0
        · have hi : w.1.obj i = 0 := Fin.le_zero_iff.1 ((w.1.obj_monotone h).trans_eq hj)
          simp [hi, hj]
        · simp only [hj]
          exact Fin.le_last _⟩)
    fun _ => SimplexCategory.const _ _ 0

/-- An arrow as a left module over the trivial algebra: the coherent map out of the walking
modules through the walking arrow. -/
def arrowModules {X : NUpleSimplicialSpace.{0} 3}
    (a : (X.obj (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))) _⦋0⦌) : moduleShape ⟶ X where
  app K :=
    { app := fun Δ => ↾fun (w : (moduleCells Set.univ).obj K) =>
        (X.obj K).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
          ((X.map (arrowCell w).op).app (op ⦋0⦌) a)
      naturality := fun Δ Δ' g => by
        refine ConcreteCategory.hom_ext _ _ fun (w : (moduleCells Set.univ).obj K) => ?_
        refine Eq.trans ?_ (ConcreteCategory.congr_hom ((X.obj K).map_comp _ g) _)
        refine congrArg (fun t => (X.obj K).map t _) ?_
        exact Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _) }
  naturality K K' g := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _
      fun (w : (moduleCells Set.univ).obj K) => ?_)
    have h : (arrowCell ((moduleCells Set.univ).map g w)).op = (arrowCell w).op ≫ g := by
      refine Quiver.Hom.unop_inj (funext fun j => ?_)
      induction j using Fin.cases with
      | zero => exact SimplexCategory.Hom.ext _ _ rfl
      | succ j => exact SimplexCategory.isTerminalZero.hom_ext _ _
    change (X.obj K').map _ ((X.map (arrowCell ((moduleCells Set.univ).map g w)).op).app _ a) =
      (X.map g).app Δ ((X.obj K).map _ ((X.map (arrowCell w).op).app (op ⦋0⦌) a))
    rw [h, X.map_comp]
    exact (ConcreteCategory.congr_hom ((X.map g).naturality _) _).symm

/-- The values of `arrowModules`. -/
theorem app_arrowModules {X : NUpleSimplicialSpace.{0} 3}
    (a : (X.obj (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))) _⦋0⦌)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) (w : (moduleCells Set.univ).obj K) :
    ((arrowModules a).app K).app (op ⦋0⦌) w = (X.map (arrowCell w).op).app (op ⦋0⦌) a := by
  change (X.obj K).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
  rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id]
  exact ConcreteCategory.congr_hom ((X.obj K).map_id _) _
/-- An arrow as a left module over the trivial algebra. -/
def arrowLeftModule {X : NUpleSimplicialSpace.{0} 3} {x y : X.Obj} (f : (X.homSpace x y).Obj) :
    CoherentMap leftModuleShape X :=
  coherentNat.ofNatTrans (leftModuleIncl ≫ arrowModules (objMap (homSpaceArrow X x y) f))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The unit, next to `y`, as the trivial right module. -/
def unitRightModule (y : (C.obj (1 : ℕ)).Obj) : CoherentMap rightModuleShape (C.obj (1 : ℕ)) :=
  constDiagram _ _
    (objMap (C.map (SegalGamma.segalMorphism 2 0)) (objMap (C.map inclSecond) y))

/-- The generating arrow of the left module given by an arrow is that arrow. -/
theorem cellValue_arrowLeftModule {X : NUpleSimplicialSpace.{0} 3} {x y : X.Obj}
    (f : (X.homSpace x y).Obj) :
    cellValue (arrowLeftModule f) _ leftLetter = objMap (homSpaceArrow X x y) f := by
  let a : StringOf X 1 arrow := objMap (homSpaceArrow X x y) f
  refine (coherentNat.evalAt_ofNatTrans _ _ _).trans ((app_arrowModules a _ _).trans ?_)
  have e : arrowCell (⟨leftLetter.1, fun _ => trivial⟩ : (moduleCells Set.univ).obj
      (stringIndex 1 arrow)) = 𝟙 _ := by
    funext j
    induction j using Fin.cases with
    | zero =>
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
      fin_cases i <;> rfl
    | succ j => exact SimplexCategory.isTerminalZero.hom_ext _ _
  exact (congrArg (fun g : (consFunctor 2).obj (⦋1⦌, zeroIndex 2) ⟶ _ =>
    (X.map g.op).app (op ⦋0⦌) a) e).trans (congrArg (fun t => t.app (op ⦋0⦌) a) (X.map_id _))

/-- For every arrow `f` from `x` to `y`, as a left module over the identity monad of a unit, and the
unit as the right module the bar resolution is constant at `f`. -/
theorem isBarDiagram_arrow (hC : IsSymmetricMonoidalComplete C)
    {Alg : CoherentMap monadShape (C.obj (1 : ℕ)) → Prop}
    (hA : ∀ u, IsUnitObj C u → Alg (constDiagram monadShape (C.obj (1 : ℕ)) u))
    {x y : (C.obj (1 : ℕ)).Obj} (f : ((C.obj (1 : ℕ)).homSpace x y).Obj) :
    IsBarDiagram C Alg x y (arrowLeftModule f) (unitRightModule y)
      (constDiagram (chainShape BarIndex) ((C.obj (1 : ℕ)).homSpace x y) f) := by
  let X := C.obj (1 : ℕ)
  let a : (X.obj (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))) _⦋0⦌ :=
    objMap (homSpaceArrow X x y) f
  let v (i : Fin 2) : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2) :=
    Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) fun _ => SimplexCategory.const _ _ 0
  let t : X.Obj := (X.map (v 1).op).app (op ⦋0⦌) a
  have hv : ∀ i : Fin 2, toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2)) ≫ v i =
      (consFunctor 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
        ((⦋0⦌, zeroIndex 2) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶
          (⦋1⦌, zeroIndex 2)) := fun i => funext fun j => by
    induction j using Fin.cases with
    | zero =>
      exact (congrArg (· ≫ v i 0) (Subsingleton.elim
        (α := ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)) _ (𝟙 _))).trans (Category.id_comp _)
    | succ j => exact Subsingleton.elim (α := ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)) _ _
  have ends : ∀ (i : Fin 2) (z : X.Obj),
      SSet.π₀.mk ((X.map ((consFunctor 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
        ((⦋0⦌, zeroIndex 2) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶
          (⦋1⦌, zeroIndex 2))).op).app (op ⦋0⦌) a) =
        SSet.π₀.mk ((X.map (toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2))).op).app (op ⦋0⦌) z) →
      SSet.π₀.mk ((X.map (v i).op).app (op ⦋0⦌) a) = SSet.π₀.mk z := fun i z h => by
    let r : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋0⦌, zeroIndex 2) :=
      Fin.cases (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) fun _ => SimplexCategory.const _ _ 0
    have hr : r ≫ toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2)) = 𝟙 _ :=
      hom_zeroIndex_ext _ _
    rw [← hv i] at h
    have hc : ∀ {J J' J'' : Fin 3 → SimplexCategory} (g : J ⟶ J') (g' : J' ⟶ J'')
        (q : (X.obj (op J'')) _⦋0⦌), (X.map g.op).app (op ⦋0⦌) ((X.map g'.op).app (op ⦋0⦌) q) =
          (X.map (g ≫ g').op).app (op ⦋0⦌) q := fun g g' q => by
      rw [op_comp, X.map_comp]
      rfl
    have h' := (SSet.mapπ₀_mk _ _).symm.trans
      ((congrArg (SSet.mapπ₀ (X.map r.op)) h).trans (SSet.mapπ₀_mk _ _))
    have eL : r ≫ toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2)) ≫ v i = v i := by
      rw [← Category.assoc, hr, Category.id_comp]
    refine Eq.trans ?_ (h'.trans (congrArg SSet.π₀.mk ?_))
    · exact congrArg SSet.π₀.mk (((hc _ _ a).trans
        (congrArg (fun g => (X.map g.op).app (op ⦋0⦌) a) eL)).symm)
    · refine (hc _ _ z).trans ?_
      rw [hr, op_id, X.map_id]
      rfl
  have ht : SSet.π₀.mk t = SSet.π₀.mk y :=
    ends 1 y (X.π₀_mk_target_homSpaceFst x y _ f)
  have hs : SSet.π₀.mk ((X.map (v 0).op).app (op ⦋0⦌) a) = SSet.π₀.mk x :=
    ends 0 x (X.π₀_mk_source_homSpaceFst x y _ f)
  have h₁ := inclSecond_comp_segalMorphism_one
  have h₂ := inclSecond_comp_foldMorphism
  obtain ⟨z, h₀⟩ : ∃ z, inclSecond ≫ SegalGamma.segalMorphism 2 0 =
      z ≫ SegalGamma.unitHom (1 : ℕ) :=
    ⟨_, inclSecond_comp_segalMorphism_zero⟩
  let p := objMap (C.map inclSecond) y
  let u := objMap (C.map (SegalGamma.segalMorphism 2 0)) p
  have hu : IsUnitObj C u := by
    refine ⟨hC.1, objMap (C.map z) y, ?_⟩
    have e : u = objMap (C.map (SegalGamma.unitHom (1 : ℕ))) (objMap (C.map z) y) := by
      change objMap (C.map _) (objMap (C.map _) y) = _
      rw [← objMap_comp_apply, ← C.map_comp, h₀, C.map_comp, objMap_comp_apply]
    exact e ▸ IsEquivalentObj.refl _ _
  refine ⟨_, constDiagram _ _ p, coherentNat.ofNatTrans (arrowModules a),
    hA u hu, ⟨?_, fun w => ?_, ?_, ?_, ?_⟩,
    congrArg SSet.π₀.mk (coherentNat.precomp_ofNatTrans _ _), fun w hw => ?_, ?_⟩
  · exact congrArg SSet.π₀.mk (precomp_constDiagram _ _)
  · unfold unitRightModule
    erw [cellValue_constDiagram_zero]
    exact hu
  · rw [postcomp_constDiagram]
    rfl
  · rw [postcomp_constDiagram]
    refine π₀_constDiagram_eq (congrArg SSet.π₀.mk ?_)
    rw [← objMap_comp_apply, ← C.map_comp, h₁, C.map_id]
    rfl
  · rw [postcomp_constDiagram]
    refine Eq.trans (π₀_constDiagram_eq ?_) (congrArg SSet.π₀.mk
      (?_ : constDiagram rightModuleShape X t = _))
    · rw [← objMap_comp_apply, ← C.map_comp, h₂, C.map_id]
      exact ht.symm
    · refine Eq.trans ?_ (coherentNat.precomp_ofNatTrans _ _).symm
      refine congrArg coherentNat.ofNatTrans ?_
      refine NatTrans.ext (funext fun K => NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext
        _ _ fun (w : (moduleCells ({0}ᶜ : Set (Fin 3))).obj K) => ?_))
      change (SSet.const ((X.map (toZero K.unop).op).app (op ⦋0⦌) t)).app Δ _ =
        (X.obj K).map _ ((X.map (arrowCell _).op).app (op ⦋0⦌) a)
      have e : (v 1).op ≫ (toZero K.unop).op =
          (arrowCell (⟨w.1, fun _ => trivial⟩ : (moduleCells Set.univ).obj K)).op := by
        refine Quiver.Hom.unop_inj (funext fun j => ?_)
        induction j using Fin.cases with
        | zero =>
          refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
          exact (if_neg (w.2 i)).symm
        | succ j => exact SimplexCategory.isTerminalZero.hom_ext _ _
      refine Eq.trans ?_ (congrArg (fun g => (X.obj K).map
        (SimplexCategory.const Δ.unop ⦋0⦌ 0).op ((X.map g).app (op ⦋0⦌) a)) e)
      rw [X.map_comp]
      rfl
  · refine (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2 (Eq.trans ?_ hs)
    refine congrArg SSet.π₀.mk ((coherentNat.evalAt_ofNatTrans _ _ _).trans
      ((app_arrowModules a _ w).trans ?_))
    refine congrArg (fun g => (X.map g).app (op ⦋0⦌) a) (Quiver.Hom.unop_inj (funext fun j => ?_))
    induction j using Fin.cases with
    | zero =>
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
      exact if_pos hw
    | succ j => exact SimplexCategory.isTerminalZero.hom_ext _ _
  · rw [postcomp_constDiagram]
    refine congrArg SSet.π₀.mk ?_
    change coherentNat.ofNatTrans _ = (coherentNat.precomp barIncl _).app (op ⦋0⦌)
      (coherentNat.ofNatTrans (Functor.whiskerLeft arrowIndexFunctor (arrowModules a)))
    refine Eq.trans ?_ (coherentNat.precomp_ofNatTrans _ _).symm
    refine congrArg coherentNat.ofNatTrans ?_
    refine NatTrans.ext (funext fun K => NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _
      fun σ => ?_))
    change (SSet.const (((X.curry _⦋1⦌).map (toZero K.unop).op).app (op ⦋0⦌) a)).app Δ _ =
      (X.obj _).map _ ((X.map (arrowCell _).op).app (op ⦋0⦌) a)
    have e : arrowIndexFunctor.map (toZero K.unop).op =
        (arrowCell ((barIncl.app K).app Δ σ : (moduleCells Set.univ).obj
          (arrowIndexFunctor.obj K))).op := by
      refine Quiver.Hom.unop_inj (funext fun j => ?_)
      induction j using Fin.cases with
      | zero =>
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
        fin_cases i <;> rfl
      | succ j => exact SimplexCategory.isTerminalZero.hom_ext _ _
    exact congrArg (fun g => (X.obj (arrowIndexFunctor.obj K)).map
      (SimplexCategory.const Δ.unop ⦋0⦌ 0).op ((X.map g).app (op ⦋0⦌) a)) e

end HigherFusion.ArrowModules
