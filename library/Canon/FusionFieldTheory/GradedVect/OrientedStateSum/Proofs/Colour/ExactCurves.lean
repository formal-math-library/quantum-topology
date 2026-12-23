import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ArcValue
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.DecalageBoxes

/-!
# Lifts with exact boxes

Shifted cells in the model of a target with first column exactly the unit and outer faces exactly
one family of rows, pushed along a map of the model to another target, are lifts of one theory
there with a constant path. Their value at a curve restricts on each rectangle to the cell of the
décalage with constant paths of the pushed shifted cell at the join, so on an interval it is the
edge of the two boxes.

## Main definitions

* `FusionFieldTheory.CircleValue.pushModel`: the map of targets of a map out of the model.
* `FusionFieldTheory.CircleValue.exactLifts`: **the lifts.**

## Main results

* `FusionFieldTheory.CircleValue.exactLifts_evalAt_restrict`: **their values on rectangles.**
* `FusionFieldTheory.CircleValue.exactLifts_evalAt_edge`: **their values on an interval.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord CobordismLow
open CobordismLow.Local (Index model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (joinIndex onLevels shiftLevels colLevels rowLevels shiftTail
  shiftHead
  rowCollapse decalage decalageLeg decalageMap decalageCell pairIndex pointIndex lineIndex
  unitLeg unitColumn restrict toLevels IsBelow lifts proj baseFunctor cellsMap cellsOf)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The map of targets of a map out of the model. -/
def pushModel (ρ : model C ⟶ Functor.uncurry.obj B) : modelCells C ⟶ B :=
  Functor.curry.map ρ ≫ (Functor.currying.unitIso.app B).inv

/-- The map of targets of a map out of the model is that map on cells. -/
theorem pushModel_app (ρ : model C ⟶ Functor.uncurry.obj B) (m : SegalGamma)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ((pushModel ρ).app m).app q = ρ.app (m, q) := by
  simp [pushModel]

/-- The join of a rectangle in an interval, at a curve. -/
abbrev joinPoint (r : ℕ) {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g)
    (y : (curves.obj (lineIndex r n)) _⦋0⦌) : (joinCurves.obj (Index.mk r (pairIndex a b))) _⦋0⦌ :=
  (curves.map (Codiagonal.triangleJoin (x := lineIndex r n)
    (Local.vertexIndex r (Codiagonal.planeHom f g))
    ((Codiagonal.mem_triangle_iff _).2 fun _ _ ↦ h _ _))).app (op ⦋0⦌) y

/-- The value of a family of natural maps at a point. -/
theorem familyOfHom_evalAt {K : SSet.{0}} {G : Local.Index 1 ⥤ SSet.{0}}
    (ψ : curves ⋙ tensorRight K ⟶ G) (d : Local.Index 1) (q : (curves.obj d) _⦋0⦌) :
    familyOfHom ψ ≫ coherentNat.evalAt d q = lift (SSet.const q) (𝟙 K) ≫ ψ.app d := by
  rw [← counit_strictHom_familyTheory, strictHom_familyOfHom, NatTrans.comp_app, Category.assoc,
    Canon.InjectiveReplacement.unit_counit]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

variable (ρ : model C ⟶ Functor.uncurry.obj B)

/-- The map of theories in the undercategories. -/
abbrev pushUnder : underTheories (modelCells C) ⟶ underTheories B :=
  coherentNat.postcomp curves (Functor.uncurry.map (Codiagonal.map (decalageMap (pushModel ρ))))

/-- The map of theories in the bases. -/
abbrev pushBase : baseTheories (modelCells C) ⟶ baseTheories B :=
  coherentNat.postcomp curves (Functor.uncurry.map (baseFunctor.map (pushModel ρ)))

/-- The maps of theories commute with the projections. -/
theorem projTheories_pushBase :
    projTheories (modelCells C) ≫ pushBase ρ = pushUnder ρ ≫ projTheories B := by
  rw [pushBase, pushUnder, projTheories, projTheories, ← coherentNat.postcomp_comp,
    ← coherentNat.postcomp_comp]
  exact congrArg (coherentNat.postcomp curves) ((Functor.uncurry.map_comp _ _).symm.trans
    ((congrArg Functor.uncurry.map (Codiagonal.projNat.naturality (pushModel ρ)).symm).trans
      (Functor.uncurry.map_comp _ _)))

/-- The one theory in the base, pushed. -/
def exactBase (φ : forgetLast ⋙ curves ⟶ model C) : (baseTheories B) _⦋0⦌ :=
  (pushBase ρ).app (op ⦋0⦌) (rowsBase φ)

variable {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {K : SSet.{0}}
  (W : joinCurves ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ model C)
  {φ : forgetLast ⋙ curves ⟶ model C}
  (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
  (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ rowTrack φ)

/-- The pushed theories lie over one theory. -/
theorem exactLifts_spec :
    (strictTheories W hh ht ≫ pushUnder ρ) ≫ projTheories B =
      SSet.stdSimplex.isTerminalObj₀.from K ≫ SSet.const (exactBase ρ φ) := by
  rw [Category.assoc, ← projTheories_pushBase, ← Category.assoc, strictTheories_proj,
    SSet.const_comp, SSet.comp_const]
  rfl

/-- **The lifts of the pushed cells**, with constant path. -/
def exactLifts : K ⟶ lifts (proj B) (exactBase ρ φ) :=
  hoPullback.lift (exactLifts_spec ρ W hh ht)

/-- Their theories. -/
theorem exactLifts_ι :
    exactLifts ρ W hh ht ≫ hoFiber.ι _ _ = strictTheories W hh ht ≫ pushUnder ρ :=
  hoPullback.lift_fst _

/-- The shifted cell at a curve. -/
abbrev exactShift (d : Index 2) (j : (joinCurves.obj d) _⦋0⦌) :
    K ⟶ (Functor.uncurry.obj B).obj ((onLevels shiftLevels).obj d) :=
  lift (SSet.const j) (𝟙 K) ≫ W.app d ≫ ρ.app _

/-- The row at a curve. -/
abbrev exactRow (φ : forgetLast ⋙ curves ⟶ model C) (d : Index 2)
    (j : (joinCurves.obj d) _⦋0⦌) :
    K ⟶ (Functor.uncurry.obj B).obj ((onLevels rowLevels).obj d) :=
  SSet.const ((ρ.app _).app (op ⦋0⦌) (((rowsAt φ).app d).app (op ⦋0⦌) j))

/-- The point over no labels. -/
abbrev exactPoint (p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌) :
    K ⟶ (B.obj (0 : ℕ)).obj (op pointIndex) :=
  SSet.const ((ρ.app (((0 : ℕ) : SegalGamma), op pointIndex)).app (op ⦋0⦌) (modelUnit p))

/-- The parts of the cells over the rows and the unit, at a curve. -/
theorem rowsUnit_app (d : Index 2) (j : (joinCurves.obj d) _⦋0⦌) :
    lift (SSet.const j) (𝟙 K) ≫ (lift (Canon.mapSpace.proj joinCurves K ≫ rowsAt φ)
        (pointFrom _ ≫ (Functor.const (Index 2)).map (SSet.const (modelUnit p)))).app d ≫
      (Codiagonal.pairOf (cellsOf (pushModel ρ) rowLevels)
        (Codiagonal.unitOf (pushModel ρ))).app d =
      lift (exactRow ρ φ d j) (exactPoint ρ p) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine Eq.trans ?_ (lift_fst _ _).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (tensorHom_fst _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (NatTrans.congr_app (lift_fst
          (Canon.mapSpace.proj joinCurves K ≫ rowsAt φ) _) d)))))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (rowsAt φ).app d) (lift_fst _ _)).trans
        (SSet.const_comp _ _)))).trans ((SSet.const_comp _ _).trans ?_))
    exact congrArg SSet.const (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pushModel_app ρ _ _) (op ⦋0⦌)) _)
  · refine Eq.trans ?_ (lift_snd _ _).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (tensorHom_snd _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (NatTrans.congr_app (lift_snd _
          (pointFrom (joinCurves ⋙ tensorRight K) ≫
            (Functor.const (Index 2)).map (SSet.const (modelUnit p)))) d)))))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((Category.assoc _ _ _).symm.trans (SSet.comp_const _ _))).trans
        ((SSet.const_comp _ _).trans ?_))
    exact congrArg SSet.const (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pushModel_app ρ _ _) (op ⦋0⦌)) _)

include hh ht in
/-- The shifted cells lie exactly over their rows and the point. -/
theorem exactShift_decalageLeg (d : Index 2) (j : (joinCurves.obj d) _⦋0⦌) :
    exactShift ρ W d j ≫ (decalageLeg B).app d =
      lift (exactRow ρ φ d j) (exactPoint ρ p) ≫ (unitLeg B).app d := by
  have h₁ : (W.app d ≫ ρ.app _) ≫ (decalageLeg B).app d =
      ((W ≫ cellsOfModel C shiftLevels) ≫ decalageLeg (modelCells C)).app d ≫
        (Codiagonal.pairOf (cellsOf (pushModel ρ) (𝟭 _))
          (cellsOf (pushModel ρ) colLevels)).app d := by
    rw [← NatTrans.comp_app, Category.assoc _ (decalageLeg (modelCells C)),
      Codiagonal.decalageLeg_cellsOf]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ _) ((congrArg (W.app d ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    exact ((Category.id_comp _).trans (pushModel_app ρ _ _)).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  rw [strictCells_spec W hh ht, NatTrans.comp_app, Category.assoc,
    show (unitLeg (modelCells C)).app d ≫ _ = _ from
      NatTrans.congr_app (Codiagonal.unitLeg_cellsOf (pushModel ρ)) d]
  refine (congrArg (lift _ _ ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (rowsUnit_app ρ d j)))

variable (r : ℕ) {q : Fin 2 → SimplexCategory} (j : (joinCurves.obj (Index.mk r q)) _⦋0⦌)

include hh ht in
/-- The outer face of a shifted cell is its row. -/
theorem exactShift_tail :
    exactShift ρ W (Index.mk r q) j ≫
        (B.obj (r : SegalGamma)).map (shiftTail.app q).op =
      exactRow ρ φ (Index.mk r q) j ≫ (B.obj (r : SegalGamma)).map (rowCollapse.app q).op := by
  rw [← Codiagonal.cellsMap_app r shiftTail q, ← Codiagonal.cellsMap_app r rowCollapse q]
  have h := congrArg (· ≫ fst _ _) (exactShift_decalageLeg ρ W hh ht (Index.mk r q) j)
  refine Eq.trans ?_ (h.trans ?_)
  · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_fst _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_fst _ _))))

include hh ht in
/-- The first column of a shifted cell is the unit. -/
theorem exactShift_head :
    exactShift ρ W (Index.mk r q) j ≫
        (B.obj (r : SegalGamma)).map (shiftHead.app q).op =
      exactPoint ρ p ≫ (unitColumn B).app (Index.mk r q) := by
  rw [← Codiagonal.cellsMap_app r shiftHead q]
  have h := congrArg (· ≫ snd _ _) (exactShift_decalageLeg ρ W hh ht (Index.mk r q) j)
  refine Eq.trans ?_ (h.trans ?_)
  · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_snd _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_snd _ _))))

/-- **The pushed cell of the décalage.** -/
abbrev exactCell : K ⟶ ((decalage B).obj (r : SegalGamma)).obj (op q) :=
  decalageCell (exactShift ρ W (Index.mk r q) j) (exactRow ρ φ (Index.mk r q) j) (exactPoint ρ p)
    (exactShift_tail ρ W hh ht r j) (exactShift_head ρ W hh ht r j)

/-- The strict cells push to the cells with constant paths. -/
theorem strictCells_decalageMap :
    lift (SSet.const j) (𝟙 K) ≫ (strictCells W hh ht).app (Index.mk r q) ≫
        (Functor.uncurry.map (decalageMap (pushModel ρ))).app (Index.mk r q) =
      exactCell ρ W hh ht r j := by
  change lift _ _ ≫ (hoPullback.lift (NatTrans.congr_app (strictCells_spec W hh ht) _) ≫ 𝟙 _) ≫
    hoPullback.map _ _ _
    (NatTrans.congr_app (Codiagonal.decalageLeg_cellsOf (pushModel ρ)) (Index.mk r q))
    (NatTrans.congr_app (Codiagonal.unitLeg_cellsOf (pushModel ρ)) (Index.mk r q)) =
      hoPullback.lift _
  refine (congrArg (fun t ↦ lift _ _ ≫ t ≫ _) (Category.comp_id _)).trans ?_
  refine (congrArg (lift _ _ ≫ ·) (hoPullback.lift_map _ _ _ _ _ _)).trans
    ((hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _ ?_ (rowsUnit_app ρ _ j)))
  refine congrArg (lift _ _ ≫ ·) ?_
  exact (Category.assoc _ _ _).trans (congrArg (W.app _ ≫ ·)
    ((Category.id_comp _).trans (pushModel_app ρ _ _)))

/-- The value of the strict theories at a curve, restricted to a rectangle. -/
theorem strictTheories_evalAt_restrict {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) (y : (curves.obj (lineIndex r n)) _⦋0⦌) :
    strictTheories W hh ht ≫ coherentNat.evalAt (lineIndex r n) y ≫
        restrict (decalage (modelCells C)) r f g h =
      lift (SSet.const (joinPoint r f g h y)) (𝟙 K) ≫
        (strictCells W hh ht).app (Index.mk r (pairIndex a b)) ≫
          (Canon.InjectiveReplacement.unit _).app (Index.mk r (pairIndex a b)) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (familyOfHom_evalAt _ _ _)).trans ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (fun t ↦ lift _ _ ≫ t ≫ _) (Category.comp_id _)).trans ?_
  refine (congrArg (_ ≫ ·) (Codiagonal.joinTranspose_restrict _ r f g h)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (whiskerRight_fst _ _)).trans ?_)
    refine (lift_fst_assoc _ _ _).trans ((SSet.const_comp _ _).trans ?_)
    exact (lift_fst _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (whiskerRight_snd _ _)).trans ?_)
    exact (lift_snd _ _).trans (lift_snd _ _).symm

/-- The pushed theories at a curve. -/
theorem exactLifts_evalAt (d : Local.Index 1) (y : (curves.obj d) _⦋0⦌) :
    exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫ coherentNat.evalAt d y =
      (strictTheories W hh ht ≫ coherentNat.evalAt d y) ≫
        (Functor.uncurry.map (Codiagonal.map (decalageMap (pushModel ρ)))).app d := by
  rw [← Category.assoc, exactLifts_ι, Category.assoc, coherentNat.postcomp_evalAt, Category.assoc]

/-- **Their values on rectangles** are the cells with constant paths at the joins. -/
theorem exactLifts_evalAt_restrict {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) (y : (curves.obj (lineIndex r n)) _⦋0⦌) :
    (exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫ coherentNat.evalAt (lineIndex r n) y) ≫
        restrict (decalage B) r f g h =
      exactCell ρ W hh ht r (joinPoint r f g h y) ≫
        (toLevels (decalage B) r).app (op (pairIndex a b)) := by
  rw [exactLifts_evalAt, ← strictCells_decalageMap]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((CosliceTwo.restrictNat r f g h).naturality (decalageMap (pushModel ρ)))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans
    (strictTheories_evalAt_restrict W hh ht r f g h y))).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (lift _ _ ≫ ·) ((Category.assoc _ _ _).trans (Eq.trans ?_
    (Category.assoc _ _ _).symm))
  exact congrArg (_ ≫ ·) (NatTrans.congr_app
    (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map (decalageMap (pushModel ρ))))
      (Index.mk r (pairIndex a b)))

/-- The cells with constant paths move with the operators. -/
theorem exactCell_map {q' : Fin 2 → SimplexCategory} (u : q' ⟶ q) :
    exactCell ρ W hh ht r j ≫ ((decalage B).obj (r : SegalGamma)).map u.op =
      exactCell ρ W hh ht r ((joinCurves.map (X := Index.mk r q) (Y := Index.mk r q')
        (𝟙 _, u.op)).app (op ⦋0⦌) j) := by
  let v : (Index.mk r q : Index 2) ⟶ Index.mk r q' := (𝟙 _, u.op)
  have e : (Functor.uncurry.obj (decalage B)).map v =
      ((decalage B).obj (r : SegalGamma)).map u.op := by
    change ((decalage B).map (𝟙 _)).app _ ≫ _ = _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rw [← strictCells_decalageMap, ← strictCells_decalageMap, ← e]
  refine (Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·) ((strictCells W hh ht ≫
    Functor.uncurry.map (decalageMap (pushModel ρ))).naturality v).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (lift_whiskerRight _ _ _).trans (congrArg (lift · _) (SSet.const_comp _ _))

/-- Values at joins in a triangle move along maps of indices. -/
theorem map_triangleJoin_apply {x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ} {d d' : Index 2}
    {σ : Codiagonal.planeFunctor.obj x ⟶ d} {σ' : Codiagonal.planeFunctor.obj x ⟶ d'}
    {v : d ⟶ d'} (hσ : Local.face σ ∈ Codiagonal.triangle x.1 (x.2.unop 0))
    (hσ' : Local.face σ' ∈ Codiagonal.triangle x.1 (x.2.unop 0)) (e : σ ≫ v = σ')
    (y : (curves.obj x) _⦋0⦌) :
    (curves.map (joinIndex.map v)).app (op ⦋0⦌)
        ((curves.map (Codiagonal.triangleJoin σ hσ)).app (op ⦋0⦌) y) =
      (curves.map (Codiagonal.triangleJoin σ' hσ')).app (op ⦋0⦌) y := by
  subst e
  rw [Codiagonal.triangleJoin_comp σ hσ v hσ', curves.map_comp]
  rfl

/-- The joins move with the operators. -/
theorem joinPoint_map {n a b a' b' : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g)
    (f₀ : a' ⟶ a) (g₀ : b' ⟶ b) (h' : IsBelow (f₀ ≫ f) (g₀ ≫ g))
    (y : (curves.obj (lineIndex r n)) _⦋0⦌) :
    (joinCurves.map (X := Index.mk r (pairIndex a b)) (Y := Index.mk r (pairIndex a' b'))
        (𝟙 _, (Codiagonal.pairHom f₀ g₀).op)).app (op ⦋0⦌) (joinPoint r f g h y) =
      joinPoint r (f₀ ≫ f) (g₀ ≫ g) h' y := by
  refine map_triangleJoin_apply ((Codiagonal.mem_triangle_iff _).2 fun _ _ ↦ h _ _)
    ((Codiagonal.mem_triangle_iff _).2 fun _ _ ↦ h' _ _) ?_ y
  exact Prod.ext (Category.comp_id _)
    (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl))

/-- The two boxes at a curve meet. -/
theorem exactCell_meet (y : (curves.obj (lineIndex r ⦋1⦌)) _⦋0⦌) :
    exactCell ρ W hh ht r (joinPoint r (𝟙 ⦋1⦌) _ (Codiagonal.isBelow_const_zero _ _) y) ≫
        ((decalage B).obj (r : SegalGamma)).map
          (Codiagonal.pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op =
      exactCell ρ W hh ht r (joinPoint r _ (𝟙 ⦋1⦌) (Codiagonal.isBelow_const_last _ _) y) ≫
        ((decalage B).obj (r : SegalGamma)).map
          (Codiagonal.pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op := by
  have h₀ : IsBelow (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    fun _ _ ↦ Fin.zero_le _
  rw [exactCell_map, exactCell_map]
  congr 1
  rw [joinPoint_map r _ _ _ _ _ h₀, joinPoint_map r _ _ _ _ _ h₀]
  congr 1

/-- **Their values on an interval** are the edges of the two boxes. -/
theorem exactLifts_evalAt_edge (y : (curves.obj (lineIndex r ⦋1⦌)) _⦋0⦌) :
    exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫ coherentNat.evalAt (lineIndex r ⦋1⦌) y =
      Codiagonal.edgeOfSides r _ _ (exactCell_meet ρ W hh ht r y) :=
  Codiagonal.eq_edgeOfSides r _ _ _ (exactLifts_evalAt_restrict ρ W hh ht r _ _ _ y)
    (exactLifts_evalAt_restrict ρ W hh ht r _ _ _ y)

end FusionFieldTheory.CircleValue
