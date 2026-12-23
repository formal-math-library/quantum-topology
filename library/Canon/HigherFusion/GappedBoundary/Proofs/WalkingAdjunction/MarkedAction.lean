import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MarkedFamily
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedAction

/-!
# Actions on marked mixed powers

Being marked in a mixed power is tested at the vertices of the second index, where an action is
composition with a map. So an action keeps marked mixed maps marked as soon as the maps at the
vertices keep the marks.

## Main definitions

* `HigherFusion.AdjunctionOver.markedAct`

## Main results

* `HigherFusion.AdjunctionOver.mem_markedPart_of_vertices`
* `HigherFusion.AdjunctionOver.markedAct_snd'`, `HigherFusion.AdjunctionOver.markedAct_comp`,
  `HigherFusion.AdjunctionOver.markedAct_naturality`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift toUnit)

attribute [local instance] Functor.functorCategoryMonoidalClosed

namespace HigherFusion

open Canon Canon.SimplicialSpace Canon.MultiSimplicialSpace HigherFusion.Condensation

/-- Evaluation at a vertex after restriction along a map of exponents. -/
theorem pre_powerPoint {P P' : SSet.{0}} (c : P' ⟶ P) (x : P' _⦋0⦌) (X : SimplicialSpace.{0}) :
    (MonoidalClosed.pre (discreteSpaceMap c)).app X ≫ powerPoint x X =
      powerPoint (c.app _ x) X := by
  rw [comp_powerPoint, uncurry_pre, powerPoint, ← Category.assoc,
    ← Category.assoc (pointSection _ _)]
  refine congrArg (· ≫ _) (NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦
    ConcreteCategory.hom_ext _ _ fun y ↦ ?_))
  refine Prod.ext ?_ rfl
  exact NatTrans.naturality_apply c _ x

theorem innerColumnMap_id (X : MultiSimplicialSpace.{0} 2) (a : SimplexCategory) :
    innerColumnMap X (𝟙 a) = 𝟙 (innerColumn X a) :=
  NatTrans.ext (funext fun b ↦ (congrArg (fun θ ↦ X.map (Quiver.Hom.op θ))
    (show (columnIndexMap (𝟙 a)).app b.unop = 𝟙 _ from funext fun j ↦ by
      cases j using Fin.cases <;> rfl)).trans (X.map_id _))

theorem innerSection_naturality {X Y : MultiSimplicialSpace.{0} 2} {K : SSet.{0}} (f : X ⟶ Y)
    (w : K _⦋0⦌) : innerSection X w ≫ f ▷ innerCylinder K = f ≫ innerSection Y w :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ rfl)

/-- A vertex of an index in the second entry. -/
abbrev indexVertex (k : MultiSimplex 2) (p : (Δ[(k 1).len] : SSet.{0}) _⦋0⦌) :
    (columnIndex (k 0)).obj ⦋0⦌ ⟶ k :=
  cellHom k (SSet.stdSimplex.objEquiv p)

variable {N N' W : SSet.{0}} {X₀ X₁ B : MultiSimplicialSpace.{0} 2} (F : X₀ ⟶ X₁) (p : X₁ ⟶ B)
  {L : N.Subcomplex} {L' : N'.Subcomplex} {c : W ⊗ N' ⟶ N}
  (hc : ∀ d (w : W.obj d) (x : N'.obj d), x ∈ L'.obj d →
    c.app d ((w, x) : W.obj d × N'.obj d) ∈ L.obj d)

/-- The map given by a vertex of the parameter. -/
abbrev actAt (c : W ⊗ N' ⟶ N) (w : W _⦋0⦌) : N' ⟶ N :=
  lift (SSet.const w) (𝟙 N') ≫ c

include hc in
theorem le_preimage_actAt (w : W _⦋0⦌) : L' ≤ L.preimage (actAt c w) :=
  fun d x hx ↦ hc d _ x hx

/-- A map takes all of a simplicial set into all of the other. -/
theorem top_le_preimage (φ : N' ⟶ N) :
    (⊤ : N'.Subcomplex) ≤ (⊤ : N.Subcomplex).preimage φ :=
  fun _ _ _ ↦ Set.mem_univ _

/-- **At a vertex the action is composition with a map**, at each index. -/
theorem innerSection_mixedPowerAct_value (w : W _⦋0⦌) (k : MultiSimplex 2) :
    (innerSection (mixedPower F p L ⊤) w ≫ mixedPowerAct F p hc).app (op k) ≫
        mixedPowerValue F p L' k ⊤ =
      mixedPowerValue F p L k ⊤ ≫
        mixedPullback (actAt c w) (le_preimage_actAt hc w) (top_le_preimage (actAt c w))
          (columnPowerMap F k) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, mixedPowerValue, mixedPowerValue, Category.assoc,
      Category.assoc, mixedExpLevelIso_hom_fst, mixedPullback, pullback.lift_fst,
      mixedExpLevelIso_hom_fst_assoc]
    have key := ((Category.assoc (innerSection (mixedPower F p L ⊤) w) _ _).trans
      ((congrArg (_ ≫ ·) (mixedPowerAct_fst_fst F p hc)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (innerSection_naturality _ w)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (innerSection_expAct w)).trans
            (Category.assoc _ _ _)))))))
    have key' := congrArg (· ≫ (expLevelIso _ _ k).hom) (NatTrans.congr_app key (op k))
    simp only [NatTrans.comp_app, Category.assoc] at key' ⊢
    refine key'.trans (congrArg (fun t ↦ _ ≫ _ ≫ t) (Eq.trans ?_ (expLevelIso_pre _)))
    rfl
  · rw [Category.assoc, Category.assoc, mixedPowerValue, mixedPowerValue, Category.assoc,
      Category.assoc, mixedExpLevelIso_hom_snd, mixedPullback, pullback.lift_snd,
      mixedExpLevelIso_hom_snd_assoc]
    have key := ((Category.assoc (innerSection (mixedPower F p L ⊤) w) _ _).trans
      ((congrArg (_ ≫ ·) (mixedPowerAct_fst_snd F p hc)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (innerSection_naturality _ w)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (innerSection_expAct w)).trans
            (Category.assoc _ _ _)))))))
    have key' := congrArg (· ≫ (expLevelIso _ _ k).hom) (NatTrans.congr_app key (op k))
    simp only [NatTrans.comp_app, Category.assoc] at key' ⊢
    refine key'.trans (congrArg (fun t ↦ _ ≫ _ ≫ t) (Eq.trans ?_ (expLevelIso_pre _)))
    rfl

namespace AdjunctionOver

variable {B : MultiSimplicialSpace.{0} 2} {E₀ E₁ : Over B} (A : AdjunctionOver E₀ E₁)
  (hB : IsInjectivelyFibrant B) (h₀ : FibredColumns E₀) (h₁ : FibredColumns E₁)
  {L₀ : N.Subcomplex} {M U : Set (N _⦋1⦌)}

/-- **Marked at the vertices of the second index.** -/
theorem mem_markedPart_of_vertices {P : N.Subcomplex} (k : MultiSimplex 2)
    {z : SSet.π₀ ((mixedPower A.left.left E₁.hom (L₀.preimage (𝟙 N)) P).obj (op k))}
    (h : ∀ p, SSet.mapπ₀
        ((mixedPower A.left.left E₁.hom (L₀.preimage (𝟙 N)) P).map (indexVertex k p).op) z ∈
      (A.markedPart hB h₀ h₁ L₀ M U P).carrier _) :
    z ∈ (A.markedPart hB h₀ h₁ L₀ M U P).carrier k := by
  refine mem_markedClasses_power (A := A.column (k 0)) _ (h₁.complete _) _
    (h₁.isDiscretelyFibrant hB _) fun p ↦ ?_
  let θ := indexVertex k p
  let g := A.columnAdjMap hB h₀ h₁ θ
  let pt : (Δ[((columnIndex (k 0)).obj ⦋0⦌ 1).len] : SSet.{0}) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  let e := (A.column (k 0)).atVertex (h₀.complete _) (h₁.complete _)
    (h₀.isDiscretelyFibrant hB _) (h₁.isDiscretelyFibrant hB _) 0 pt
  have happ : ∀ X : MultiSimplicialSpace.{0} 2,
      ((ihom (discreteSpace (Δ[(k 1).len] : SSet.{0}))).map (innerColumnMap X (θ 0)) ≫
        (MonoidalClosed.pre (discreteSpaceMap (SSet.stdSimplex.map (θ 1)))).app _) ≫
          powerPoint pt (innerColumn X (k 0)) = powerPoint p (innerColumn X (k 0)) := fun X ↦ by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pre_powerPoint _ _ _)).trans ?_)
    refine (map_powerPoint _ _).trans ((congrArg (_ ≫ ·) (innerColumnMap_id X (k 0))).trans ?_)
    refine (Category.comp_id _).trans (congrArg (powerPoint · _) ?_)
    exact SSet.stdSimplex.objEquiv.injective
      (show SSet.stdSimplex.objEquiv _ = _ from Category.id_comp (SSet.stdSimplex.objEquiv p))
  have key : g.mixedMap (L₀.preimage (𝟙 N)) P ≫ e.mixedMap (L₀.preimage (𝟙 N)) P =
      ((A.column (k 0)).atVertex (h₀.complete _) (h₁.complete _) (h₀.isDiscretelyFibrant hB _)
        (h₁.isDiscretelyFibrant hB _) (k 1).len p).mixedMap (L₀.preimage (𝟙 N)) P := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (e.mixedMap_fst _ _)).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (g.mixedMap_fst _ _))).trans ?_
      refine Eq.trans ?_ (AdjunctionMap.mixedMap_fst _ _ _).symm
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((mapSpace.postcomp_comp _ _ _).symm.trans (congrArg _ (happ E₀.left))))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (e.mixedMap_snd _ _)).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (g.mixedMap_snd _ _))).trans ?_
      refine Eq.trans ?_ (AdjunctionMap.mixedMap_snd _ _ _).symm
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((mapSpace.postcomp_comp _ _ _).symm.trans (congrArg _ (happ E₁.left))))
  have hz := e.mapsTo_markedClasses L₀ M U P (h p)
  have hn := congrArg (fun t ↦ SSet.mapπ₀ t z) (mixedPowerValue_naturality A.left.left E₁.hom
    (L₀.preimage (𝟙 N)) θ (g.mixedMap_fst (L₀.preimage (𝟙 N)) P)
    (g.mixedMap_snd (L₀.preimage (𝟙 N)) P))
  refine Eq.subst (motive := fun y ↦ y ∈ markedClasses (A.column (k 0)) L₀ M U (𝟙 N) P) ?_ hz
  refine Eq.trans (congrArg (SSet.mapπ₀ (e.mixedMap (L₀.preimage (𝟙 N)) P))
    ((SSet.mapπ₀_comp_apply _ _ _).symm.trans (hn.trans (SSet.mapπ₀_comp_apply _ _ _)))) ?_
  exact (SSet.mapπ₀_comp_apply _ _ _).symm.trans (congrArg (fun t ↦ SSet.mapπ₀ t _) key)

variable {L₁ : N'.Subcomplex} {M' U' : Set (N' _⦋1⦌)}
  (hL : ∀ d (w : W.obj d) (x : N'.obj d), x ∈ (L₁.preimage (𝟙 N')).obj d →
    c.app d ((w, x) : W.obj d × N'.obj d) ∈ (L₀.preimage (𝟙 N)).obj d)
  (hM : ∀ w, ∀ x ∈ M', (actAt c w).app _ x ∈ M) (hU : ∀ w, ∀ x ∈ U', (actAt c w).app _ x ∈ U)

include hM hU in
theorem mem_markedPart_act (k : MultiSimplex 2)
    (v : ((A.markedPart hB h₀ h₁ L₀ M U ⊤).space.obj (op k)) _⦋0⦌)
    (w : ((innerCylinder W).obj (op k)) _⦋0⦌) :
    SSet.π₀.mk ((((A.markedPart hB h₀ h₁ L₀ M U ⊤).ι ▷ innerCylinder W ≫
        mixedPowerAct A.left.left E₁.hom hL).app (op k)).app (op ⦋0⦌) (v, w)) ∈
      (A.markedPart hB h₀ h₁ L₁ M' U' ⊤).carrier k := by
  refine A.mem_markedPart_of_vertices hB h₀ h₁ k fun p ↦ ?_
  let Q := A.markedPart hB h₀ h₁ L₀ M U ⊤
  let Φ := Q.ι ▷ innerCylinder W ≫ mixedPowerAct A.left.left E₁.hom hL
  let θ := indexVertex k p
  let v' := (Q.space.map θ.op).app (op ⦋0⦌) v
  let w₀ : W _⦋0⦌ := W.map (SSet.stdSimplex.objEquiv p).op w
  have hnat : ((mixedPower A.left.left E₁.hom (L₁.preimage (𝟙 N')) ⊤).map θ.op).app (op ⦋0⦌)
        ((Φ.app (op k)).app (op ⦋0⦌)
          ((v, w) : (Q.space.obj (op k)) _⦋0⦌ × ((innerCylinder W).obj (op k)) _⦋0⦌)) =
      ((innerSection _ w₀ ≫ mixedPowerAct A.left.left E₁.hom hL).app
        (op ((columnIndex (k 0)).obj ⦋0⦌))).app (op ⦋0⦌)
          ((Q.ι.app (op ((columnIndex (k 0)).obj ⦋0⦌))).app (op ⦋0⦌) v') := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.naturality θ.op) (op ⦋0⦌))
      ((v, w) : (Q.space.obj (op k)) _⦋0⦌ × ((innerCylinder W).obj (op k)) _⦋0⦌)).symm.trans ?_
    refine congrArg (((mixedPowerAct A.left.left E₁.hom hL).app _).app (op ⦋0⦌))
      (Prod.ext rfl ?_)
    exact ((congrArg (fun η ↦ W.map (Quiver.Hom.op η) w₀)
      (Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ (𝟙 _))).trans
        (ConcreteCategory.congr_hom (W.map_id _) w₀)).symm
  have hv' := π₀_mk_mem_of_componentsSubcomplex (Q.carrier ((columnIndex (k 0)).obj ⦋0⦌)) v'
  refine Eq.subst (motive := fun y ↦ y ∈ markedClasses (A.columnAdj hB h₀ h₁ _) L₁ M' U' (𝟙 N') ⊤)
    ?_ (mapsTo_markedClasses_pullback (actAt c w₀) (A.columnAdj hB h₀ h₁ _)
      (le_preimage_actAt hL w₀) (top_le_preimage (actAt c w₀)) (hM w₀) (hU w₀) hv')
  refine Eq.trans ?_ (congrArg (fun y ↦ SSet.mapπ₀ (mixedPowerValue A.left.left E₁.hom
    (L₁.preimage (𝟙 N')) _ ⊤) (SSet.π₀.mk y)) hnat).symm
  refine (SSet.mapπ₀_comp_apply _ _ _).symm.trans ?_
  refine (congrArg (fun t ↦ SSet.mapπ₀ t (SSet.π₀.mk _))
    (innerSection_mixedPowerAct_value A.left.left E₁.hom hL w₀ _)).symm.trans ?_
  exact (SSet.mapπ₀_comp_apply _ _ _).trans (congrArg _ (SSet.mapπ₀_mk _ _))

include hM hU in
theorem forall_mem_markedPart_act (k : (MultiSimplex 2)ᵒᵖ)
    (x : (((A.markedPart hB h₀ h₁ L₀ M U ⊤).space ⊗ innerCylinder W).obj k) _⦋0⦌) :
    SSet.π₀.mk ((((A.markedPart hB h₀ h₁ L₀ M U ⊤).ι ▷ innerCylinder W ≫
        mixedPowerAct A.left.left E₁.hom hL).app k).app (op ⦋0⦌) x) ∈
      (A.markedPart hB h₀ h₁ L₁ M' U' ⊤).carrier k.unop :=
  A.mem_markedPart_act hB h₀ h₁ hL hM hU k.unop x.1 x.2

/-- The action on marked mixed powers. -/
noncomputable def markedAct :
    (A.markedPart hB h₀ h₁ L₀ M U ⊤).space ⊗ innerCylinder W ⟶
      (A.markedPart hB h₀ h₁ L₁ M' U' ⊤).space :=
  ((A.markedPart hB h₀ h₁ L₁ M' U' ⊤).exists_comp_ι _
    (A.forall_mem_markedPart_act hB h₀ h₁ hL hM hU)).choose

@[reassoc]
theorem markedAct_ι :
    A.markedAct hB h₀ h₁ hL hM hU ≫ (A.markedPart hB h₀ h₁ L₁ M' U' ⊤).ι =
      (A.markedPart hB h₀ h₁ L₀ M U ⊤).ι ▷ innerCylinder W ≫
        mixedPowerAct A.left.left E₁.hom hL :=
  ((A.markedPart hB h₀ h₁ L₁ M' U' ⊤).exists_comp_ι _
    (A.forall_mem_markedPart_act hB h₀ h₁ hL hM hU)).choose_spec

theorem markedAct_w :
    A.markedAct hB h₀ h₁ hL hM hU ≫
        (A.markedPart hB h₀ h₁ L₁ M' U' ⊤).ι ≫ pullback.snd _ _ =
      fst _ _ ≫ (A.markedPart hB h₀ h₁ L₀ M U ⊤).ι ≫ pullback.snd _ _ := by
  rw [markedAct_ι_assoc, mixedPowerAct_snd, CartesianMonoidalCategory.whiskerRight_fst_assoc]

theorem markedAct_snd' (hs : ∀ d (w : W.obj d) (x : N.obj d), x ∈ (L₀.preimage (𝟙 N)).obj d →
      (snd W N).app d ((w, x) : W.obj d × N.obj d) ∈ (L₀.preimage (𝟙 N)).obj d)
    (hM : ∀ w, ∀ x ∈ M, (actAt (snd W N) w).app _ x ∈ M)
    (hU : ∀ w, ∀ x ∈ U, (actAt (snd W N) w).app _ x ∈ U) :
    A.markedAct hB h₀ h₁ hs hM hU = fst _ _ := by
  rw [← cancel_mono (A.markedPart hB h₀ h₁ L₀ M U ⊤).ι, markedAct_ι, mixedPowerAct_snd',
    CartesianMonoidalCategory.whiskerRight_fst]

variable {N'' : SSet.{0}} {L₂ : N''.Subcomplex} {M'' U'' : Set (N'' _⦋1⦌)} {c' : W ⊗ N'' ⟶ N'}
  (hL' : ∀ d (w : W.obj d) (x : N''.obj d), x ∈ (L₂.preimage (𝟙 N'')).obj d →
    c'.app d ((w, x) : W.obj d × N''.obj d) ∈ (L₁.preimage (𝟙 N')).obj d)
  (hM' : ∀ w, ∀ x ∈ M'', (actAt c' w).app _ x ∈ M')
  (hU' : ∀ w, ∀ x ∈ U'', (actAt c' w).app _ x ∈ U')

theorem markedAct_comp
    (hLL : ∀ d (w : W.obj d) (x : N''.obj d), x ∈ (L₂.preimage (𝟙 N'')).obj d →
      (lift (fst W N'') c' ≫ c).app d ((w, x) : W.obj d × N''.obj d) ∈
        (L₀.preimage (𝟙 N)).obj d)
    (hMM : ∀ w, ∀ x ∈ M'', (actAt (lift (fst W N'') c' ≫ c) w).app _ x ∈ M)
    (hUU : ∀ w, ∀ x ∈ U'', (actAt (lift (fst W N'') c' ≫ c) w).app _ x ∈ U) :
    lift (A.markedAct hB h₀ h₁ hL hM hU) (snd _ _) ≫ A.markedAct hB h₀ h₁ hL' hM' hU' =
      A.markedAct hB h₀ h₁ hLL hMM hUU := by
  rw [← cancel_mono (A.markedPart hB h₀ h₁ L₂ M'' U'' ⊤).ι, Category.assoc, markedAct_ι,
    markedAct_ι, ← mixedPowerAct_comp A.left.left E₁.hom hL hL' hLL,
    CartesianMonoidalCategory.lift_whiskerRight_assoc, markedAct_ι, ← Category.assoc]
  exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _
    (by simp only [Category.assoc, CartesianMonoidalCategory.lift_fst])
    (by simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerRight_snd]))

theorem markedAct_naturality {W' : SSet.{0}} (d : W' ⟶ W)
    (hLd : ∀ n (w : W'.obj n) (x : N'.obj n), x ∈ (L₁.preimage (𝟙 N')).obj n →
      (d ▷ N' ≫ c).app n ((w, x) : W'.obj n × N'.obj n) ∈ (L₀.preimage (𝟙 N)).obj n)
    (hMd : ∀ w, ∀ x ∈ M', (actAt (d ▷ N' ≫ c) w).app _ x ∈ M)
    (hUd : ∀ w, ∀ x ∈ U', (actAt (d ▷ N' ≫ c) w).app _ x ∈ U) :
    (A.markedPart hB h₀ h₁ L₀ M U ⊤).space ◁ innerCylinderMap d ≫
        A.markedAct hB h₀ h₁ hL hM hU =
      A.markedAct hB h₀ h₁ hLd hMd hUd := by
  rw [← cancel_mono (A.markedPart hB h₀ h₁ L₁ M' U' ⊤).ι, Category.assoc, markedAct_ι,
    markedAct_ι, ← mixedPowerAct_naturality A.left.left E₁.hom hL d hLd, whisker_exchange_assoc]

end AdjunctionOver

end HigherFusion
