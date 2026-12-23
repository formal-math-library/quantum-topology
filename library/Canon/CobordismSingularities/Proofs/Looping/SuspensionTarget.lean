import Canon.CobordismSingularities.Proofs.Looping.DualsTarget
import Canon.CobordismSingularities.Proofs.Looping.SuspensionLoop

/-!
# The looped target sees what the target sees after suspension

The right Kan extension of a diagram maps to its strict looping.  For the model of a symmetric
monoidal complete target both are equivalent to the looping with no base point: the strict one
because the ends of the arrows form a fibration.  So a target sees the suspension of a map as an
equivalence exactly when the looped target sees the map as one.

## Main definitions

* `CobordismSingularities.Looping.loopRanToLoopStrict M`: the comparison.

## Main results

* `CobordismSingularities.Looping.isWeakEquivalence_loopRanToLoopStrict_app`
* `CobordismSingularities.Looping.isEquivFor_arrowSusp_iff`: the transfer.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat CobordismLow HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Looping

variable {d : ℕ}

/-! ### The comparison -/

/-- The cell of the arrows over an index. -/
def arrowCellHom (Y : Local.Index d) : Y ⟶ (deloopIndex d).obj ((consIndex d ⦋1⦌).obj Y) :=
  Prod.mkHom (SegalGamma.oneSmashRightIso.inv.app Y.1) (𝟙 _)

/-- The base of the objects over an index with no labels. -/
def baseCellHom (Y : Local.Index d) :
    Y ⟶ (deloopIndex d).obj ((consIndex d ⦋0⦌).obj ((zeroPart d).obj Y)) :=
  Prod.mkHom (toOrigin Y.1 _) (𝟙 _)

/-- The cell is natural. -/
theorem arrowCellHom_naturality {Y Y' : Local.Index d} (g : Y ⟶ Y') :
    g ≫ arrowCellHom Y' = arrowCellHom Y ≫ (deloopIndex d).map ((consIndex d ⦋1⦌).map g) := by
  refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
  refine (SegalGamma.oneSmashRightIso.inv.naturality g.1).trans ?_
  refine congrArg (SegalGamma.oneSmashRightIso.inv.app Y.1 ≫ ·) ?_
  refine ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ?_))
  refine ((SegalGamma.smashRight.obj Y'.1).map_id _).symm.trans
    (congrArg (SegalGamma.smashRight.obj Y'.1).map ?_)
  exact (SegalGamma.ofSimplex.map_id (op ⦋1⦌)).symm

/-- The base is natural. -/
theorem baseCellHom_naturality {Y Y' : Local.Index d} (g : Y ⟶ Y') :
    g ≫ baseCellHom Y' =
      baseCellHom Y ≫ (deloopIndex d).map ((consIndex d ⦋0⦌).map ((zeroPart d).map g)) :=
  Prod.ext (hom_ext_of_eq_zero (Nat.zero_mul _) _ _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- An end of the cell is the base with the base labels. -/
theorem arrowCellHom_end (Y : Local.Index d) (i : Fin 2) :
    arrowCellHom Y ≫
        (deloopIndex d).map ((consIndexMap d (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).app Y) =
      baseCellHom Y ≫ (deloopIndex d).map ((consIndex d ⦋0⦌).map ((baseLabel d).app Y)) :=
  Prod.ext (hom_ext_of_eq_zero (Nat.zero_mul _) _ _) rfl

variable (M : Local.Diagram (d + 1))

/-- The counit at an index. -/
def counitValue (X : Local.Index (d + 1)) :
    (loopRan M).obj ((deloopIndex d).obj X) ⟶ M.obj X :=
  ((loopRanAdjunction d).counit.app M).app X

/-- The value of the right Kan extension along a map into a delooped index. -/
def ranValue {Y : Local.Index d} {X : Local.Index (d + 1)} (c : Y ⟶ (deloopIndex d).obj X) :
    (loopRan M).obj Y ⟶ M.obj X :=
  (loopRan M).map c ≫ counitValue M X

/-- Values along maps are natural. -/
theorem ranValue_map {Y : Local.Index d} {X X' : Local.Index (d + 1)}
    (c : Y ⟶ (deloopIndex d).obj X) (g : X ⟶ X') :
    ranValue M c ≫ M.map g = ranValue M (c ≫ (deloopIndex d).map g) := by
  rw [ranValue, ranValue, Category.assoc, Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (((loopRanAdjunction d).counit.app M).naturality g).symm

/-- The right Kan extension mapped to the strict looping. -/
def loopRanToLoopStrict : loopRan M ⟶ (loopStrict d).obj M where
  app Y :=
    { app := fun l ↦ ↾fun a : ((loopRan M).obj Y).obj l ↦
        (⟨((ranValue M (arrowCellHom Y)).app l a, fun _ ↦ (ranValue M (baseCellHom Y)).app l a),
          fun i ↦ ConcreteCategory.congr_hom (NatTrans.congr_app
            ((ranValue_map M _ _).trans ((congrArg (ranValue M) (arrowCellHom_end Y i)).trans
              (ranValue_map M _ _).symm)) l) a⟩ : LoopPair M Y l)
      naturality := fun l l' w ↦ ConcreteCategory.hom_ext _ _
        fun a : ((loopRan M).obj Y).obj l ↦ by
          refine Subtype.ext (Prod.ext ?_ (funext fun _ ↦ ?_))
          · exact NatTrans.naturality_apply (ranValue M (arrowCellHom Y)) w a
          · exact NatTrans.naturality_apply (ranValue M (baseCellHom Y)) w a }
  naturality Y Y' g := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun a : ((loopRan M).obj Y).obj l ↦ by
      have key : ∀ {X X' : Local.Index (d + 1)} (c : Y ⟶ (deloopIndex d).obj X)
          (c' : Y' ⟶ (deloopIndex d).obj X') (h : X ⟶ X'),
          g ≫ c' = c ≫ (deloopIndex d).map h →
          (ranValue M c').app l (((loopRan M).map g).app l a) =
            (M.map h).app l ((ranValue M c).app l a) := fun c c' h e ↦ by
        refine ConcreteCategory.congr_hom (NatTrans.congr_app
          (show (loopRan M).map g ≫ ranValue M c' = ranValue M c ≫ M.map h from ?_) l) a
        rw [ranValue_map, ← e, ranValue, ranValue, Functor.map_comp, Category.assoc]
      refine Subtype.ext (Prod.ext ?_ (funext fun _ ↦ ?_))
      · exact key _ _ _ (arrowCellHom_naturality g)
      · exact key _ _ _ (baseCellHom_naturality g)

/-! ### The strict looping as a homotopy fibre product -/

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)}

/-- The ends of the arrows of the model of a target form a fibration. -/
theorem fibration_lift_map_endAt (hC : Local.IsTarget C) (m : ℕ) (K : Fin d → SimplexCategory) :
    Fibration (lift ((Local.model C).map (endAt K m 0)) ((Local.model C).map (endAt K m 1))) := by
  let P := fun _ : Fin 2 ↦ Local.corep (Local.Index.mk m ((consFunctor d).obj (⦋0⦌, K)))
  let Z := fun i : Fin 2 ↦ Canon.mapSpace (P i) (Local.model C)
  let o := Local.Index.mk m ((consFunctor d).obj (⦋0⦌, K))
  let ev := Local.evalModel C
  let κ := Pi.lift fun i : Fin 2 ↦ Canon.mapSpace.precomp
    (Local.sigmaι (X := P) i) (Local.model C)
  have : IsIso κ := Local.isIso_mapSpace_sigma P (Local.model C)
  have := isIso_lift_piTwo Z
  have : Mono (endsMap K m) := by
    have : ∀ x, Mono ((endsMap K m).app x) := fun x ↦ by
      have : ∀ l, Mono (((endsMap K m).app x).app l) := fun l ↦
        (mono_iff_injective _).2 (endsMap_injective K m)
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  have := Local.fibration_precomp_model (endsMap K m) hC
  have e : lift ((Local.model C).map (endAt K m 0)) ((Local.model C).map (endAt K m 1)) =
      (ev (Local.Index.mk m ((consFunctor d).obj (⦋1⦌, K)))).inv ≫
        Canon.mapSpace.precomp (endsMap K m) (Local.model C) ≫
          (κ ≫ lift (Pi.π Z 0) (Pi.π Z 1) ≫ ((ev o).hom ⊗ₘ (ev o).hom)) := by
    rw [Iso.eq_inv_comp]
    have hι : ∀ i, Canon.mapSpace.precomp (endsMap K m) (Local.model C) ≫
        Canon.mapSpace.precomp (Local.sigmaι (X := P) i) (Local.model C) =
        Canon.mapSpace.precomp (Local.corepMap (endAt K m i)) (Local.model C) := fun i ↦ by
      rw [← Canon.mapSpace.precomp_comp]
      rfl
    rw [lift_map, comp_lift, comp_lift, comp_lift]
    have hπ : ∀ i, Canon.mapSpace.precomp (endsMap K m) (Local.model C) ≫ κ ≫ Pi.π Z i ≫
        (ev o).hom = (ev _).hom ≫ (Local.model C).map (endAt K m i) := fun i ↦ by
      refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (Pi.lift_π _ i)))).trans ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hι i)).trans
        (Local.precomp_evalModel (C := C) (endAt K m i)))
    exact congrArg₂ lift (hπ 0).symm (hπ 1).symm
  rw [e]
  infer_instance

variable (Y : Local.Index d)

/-- The two ends. -/
def pairEnds : loopPairs M Y ⟶ M.obj ((consIndex d ⦋0⦌).obj ((zeroPart d).obj Y)) ⊗
    M.obj ((consIndex d ⦋0⦌).obj ((zeroPart d).obj Y)) where
  app l := ↾fun q : LoopPair M Y l ↦ (q.1.2 0, q.1.2 1)
  naturality _ _ _ := rfl

/-- The arrow. -/
def pairArrow : loopPairs M Y ⟶ M.obj ((consIndex d ⦋1⦌).obj Y) where
  app l := ↾fun q : LoopPair M Y l ↦ q.1.1
  naturality _ _ _ := rfl

/-- The unit as it appears in the looping with no base point. -/
def unitArrow : (consIndex d ⦋0⦌).obj ((zeroPart d).obj Y) ⟶ (consIndex d ⦋0⦌).obj Y :=
  Prod.mkHom (SegalGamma.unitHom Y.1) (𝟙 _)

/-- The unit is the extension of the base labels. -/
theorem consIndex_map_baseLabel :
    (consIndex d ⦋0⦌).map ((baseLabel d).app Y) = unitArrow Y :=
  Prod.ext rfl (congrArg Quiver.Hom.op ((consFunctor d).map_id (⦋0⦌, Y.2.unop)))

/-- The strict looping is the pullback of the ends along the units. -/
theorem isPullback_loopPairs :
    IsPullback (pairArrow M Y) (pairEnds M Y)
      (lift (M.map ((consIndexMap d (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app Y))
        (M.map ((consIndexMap d (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app Y)))
      (M.map (unitArrow Y) ⊗ₘ M.map (unitArrow Y)) := by
  rw [← consIndex_map_baseLabel]
  refine IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext (q : LoopPair M Y l)
    exact Prod.ext (q.2 0) (q.2 1)
  · rintro (q q' : LoopPair M Y l) ⟨h, h'⟩
    refine Subtype.ext (Prod.ext h (funext fun i ↦ ?_))
    fin_cases i
    · exact congrArg Prod.fst h'
    · exact congrArg Prod.snd h'
  · intro x y e
    refine ⟨(⟨(x, Fin.cases y.1 fun _ ↦ y.2), fun i ↦ ?_⟩ : LoopPair M Y l),
      rfl, rfl⟩
    fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e

/-- The strict looping mapped to the looping with no base point, level by level. -/
def pairsToCells : loopPairs M Y ⟶
    HigherCat.hoPullback
      (lift (M.map ((consIndexMap d (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app Y))
        (M.map ((consIndexMap d (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app Y)))
      (M.map (unitArrow Y) ⊗ₘ M.map (unitArrow Y)) :=
  hoPullback.lift (isPullback_loopPairs M Y).w

/-- The right Kan extension goes to the looping with no base point through the strict looping. -/
theorem loopRanToLoopStrict_comp_pairsToCells :
    (loopRanToLoopStrict M).app Y ≫ pairsToCells M Y =
      ((loopRanToLoopCells M).app Y.1).app Y.2 := by
  refine (hoPullback.comp_lift _ _).trans ?_
  dsimp only [loopRanToLoopCells, loopCellsMap,
    NUpleSimplicialSpace.relHomMap, toLoopCells, toLoopCellsApp, NatTrans.comp_app,
    hoPullbackFunctor.lift, hoPullbackFunctor.map]
  erw [NatTrans.comp_app]
  dsimp only
  refine Eq.trans ?_ (hoPullback.lift_map _ _ _ _ _ _).symm
  refine hoPullback.lift_congr _ ?_ ?_
  · show ranValue M (arrowCellHom Y) = (𝟙 _ ≫ (loopRan M).map (arrowCellHom Y) ≫ 𝟙 _) ≫
      ((deloopingRanCounit M).app Y.1).app _
    rw [deloopingRanCounit_app_app, Category.id_comp, Category.comp_id]
    rfl
  · let c₀ := (loopRan M).map (baseCellHom Y) ≫ 𝟙 _
    let c₁ : (loopRan M).obj ((deloopIndex d).obj ((consIndex d ⦋0⦌).obj ((zeroPart d).obj Y))) ⟶
        M.obj ((consIndex d ⦋0⦌).obj ((zeroPart d).obj Y)) :=
      ((deloopingRanCounit M).app (0 : ℕ)).app (op ((consFunctor d).obj (⦋0⦌, Y.2.unop)))
    have hc : c₀ ≫ c₁ = ranValue M (baseCellHom Y) :=
      congrArg₂ (· ≫ ·) (Category.comp_id _) (deloopingRanCounit_app_app M _ _)
    show _ = lift c₀ c₀ ≫ (c₁ ⊗ₘ c₁)
    rw [lift_map, hc]
    rfl

/-- **The strict looping of the model of a symmetric monoidal complete target** is levelwise the
right Kan extension. -/
theorem isWeakEquivalence_loopRanToLoopStrict_app (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence ((loopRanToLoopStrict (Local.model C)).app Y) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have : Fibration (lift
      ((Local.model C).map ((consIndexMap d (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app Y))
      ((Local.model C).map ((consIndexMap d (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app Y))) :=
    fibration_lift_map_endAt hT Y.1 Y.2.unop
  have hq : Canon.IsWeakEquivalence (pairsToCells (Local.model C) Y) :=
    (Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_hoPullback_lift_of_fibration_fst (isPullback_loopPairs _ Y))
  refine (Canon.IsWeakEquivalence.comp_iff_left hq).1 ?_
  refine Eq.mp (congrArg Canon.IsWeakEquivalence
    (loopRanToLoopStrict_comp_pairsToCells (Local.model C) Y).symm) ?_
  exact (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_loopTargetToLoopCells_app hC.1
    (isWeakEquivalence_loopTargetToLoopCells_one hC) Y.1 Y.2)

/-! ### The transfer -/

/-- **Transfer.**  A symmetric monoidal complete target sees the suspension of a map as an
equivalence exactly when the looped target sees the map as one. -/
theorem isEquivFor_arrowSusp_iff (hC : IsSymmetricMonoidalComplete C) {A B : Local.Diagram d}
    (α : A ⟶ B) :
    IsEquivFor C ((arrowSusp d).map α) ↔ IsEquivFor (loopTarget C) α := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hT' := Local.isTarget_of_isSymmetricMonoidalComplete
    (isSymmetricMonoidalComplete_loopTarget hC)
  let M := Local.model C
  let θ := loopRanToLoopStrict M
  have hθ : Canon.IsLevelwiseWeakEquivalence θ := fun Y ↦
    isWeakEquivalence_loopRanToLoopStrict_app Y hC
  have hp : ∀ W, Canon.IsWeakEquivalence (Canon.mapSpace.postcomp W θ) :=
    Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise hθ
      (isInjectivelyFibrant_loopRan_model hT)
      (isInjectivelyFibrant_loopStrict (Local.isInjectivelyFibrant_model hT))
  have sq : Canon.mapSpace.postcomp B θ ≫ Canon.mapSpace.precomp α ((loopStrict d).obj M) =
      Canon.mapSpace.precomp α (loopRan M) ≫ Canon.mapSpace.postcomp A θ :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      NatTrans.ext (funext fun _ ↦ (Category.assoc _ _ _).symm)
  have hiso : ∀ W, Canon.IsWeakEquivalence
      (Canon.mapSpace.adjointIso (loopRanAdjunction d) W M).hom :=
    fun W ↦ Canon.IsWeakEquivalence.of_isIso _
  calc IsEquivFor C ((arrowSusp d).map α)
      ↔ Canon.IsWeakEquivalence ((suspMapSpaceIso B M).hom ≫
          Canon.mapSpace.precomp ((arrowSusp d).map α) M) :=
        (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _)).symm
    _ ↔ Canon.IsWeakEquivalence (Canon.mapSpace.precomp α ((loopStrict d).obj M) ≫
          (suspMapSpaceIso A M).hom) :=
        iff_of_eq (congrArg _ (precomp_suspMapSpaceIso α M).symm)
    _ ↔ Canon.IsWeakEquivalence (Canon.mapSpace.precomp α ((loopStrict d).obj M)) :=
        Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)
    _ ↔ Canon.IsWeakEquivalence (Canon.mapSpace.postcomp B θ ≫
          Canon.mapSpace.precomp α ((loopStrict d).obj M)) :=
        (Canon.IsWeakEquivalence.comp_iff_right (hp B)).symm
    _ ↔ Canon.IsWeakEquivalence (Canon.mapSpace.precomp α (loopRan M)) := by
        rw [sq]
        exact Canon.IsWeakEquivalence.comp_iff_left (hp A)
    _ ↔ Canon.IsWeakEquivalence (Canon.mapSpace.precomp α (loopRan M) ≫
          (Canon.mapSpace.adjointIso (loopRanAdjunction d) A M).hom) :=
        (Canon.IsWeakEquivalence.comp_iff_left (hiso A)).symm
    _ ↔ Canon.IsWeakEquivalence ((Canon.mapSpace.adjointIso (loopRanAdjunction d) B M).hom ≫
          Canon.mapSpace.precomp (Functor.whiskerLeft (deloopIndex d) α) M) :=
        iff_of_eq (congrArg _ (precomp_loopRanIso α M))
    _ ↔ IsEquivFor C (Functor.whiskerLeft (deloopIndex d) α) :=
        Canon.IsWeakEquivalence.comp_iff_right (hiso B)
    _ ↔ IsEquivFor (loopTarget C) α := isEquivFor_whiskerLeft_iff_loopTarget hT hT' α

end CobordismSingularities.Looping
