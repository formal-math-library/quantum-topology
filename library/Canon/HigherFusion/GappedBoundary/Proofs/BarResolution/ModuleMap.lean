import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceExtension
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.GlueModules

/-!
# Modules moved by a map of slices

Let a strict map out of a shape of modules over a monad send `2` to `p` and let a map over the base
carry the slice over `p` to the slice over `r`. A cell ending at `2` is extended to the slice over
`p` and moved to the slice over `r`: this is its bridge, whose front is the cell and whose edge
from the last vertex to the new one is the value of the map at the point. Pushing the vertices at
`2` to the new vertex gives the moved modules.

## Main definitions

* `HigherFusion.BarResolution.bridge`
* `HigherFusion.BarResolution.moduleMap`

## Main results

* `HigherFusion.BarResolution.bridge_front`, `HigherFusion.BarResolution.bridge_map`,
  `HigherFusion.BarResolution.bridge_last`
* `HigherFusion.BarResolution.moduleSubShapeIncl_moduleMap`,
  `HigherFusion.BarResolution.monad_moduleMap`
* `HigherFusion.BarResolution.targetObject_moduleMap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open HigherFusion.Condensation HigherCat

noncomputable section

namespace HigherFusion

namespace MonadModulesCell

/-- The object `2` of the walking monad with modules. -/
def rightTarget : MonadModulesCell 0 0 where
  obj _ := 2
  obj_monotone _ _ _ := le_rfl
  len _ _ _ _ := 0
  map _ _ _ _ _ _ := OrderHom.id
  len_add _ _ _ _ _ _ := rfl
  map_refl _ _ _ _ _ := rfl
  map_trans _ _ _ _ _ _ _ _ _ := rfl
  map_fst _ _ _ _ _ _ _ _ x := x.elim0
  map_snd _ _ _ _ _ _ _ _ x := x.elim0
  first_pos _ _ _ _ h _ := absurd h (by decide)
  map_first _ _ _ _ _ _ x := x.elim0
  last_pos _ _ _ _ h _ := absurd rfl h
  map_last _ _ _ _ _ _ x := x.elim0
  two_le _ _ _ _ h _ := absurd h (by decide)
  len_idle _ _ _ _ _ _ := rfl

/-- A cell with all objects `2` is degenerate. -/
theorem eq_restrict_rightTarget {a b : ℕ} (w : MonadModulesCell a b) (ho : ∀ i, w.obj i = 2) :
    w = MonadModulesCell.restrict (a := ⦋0⦌) (b := ⦋0⦌) (a' := ⦋a⦌) (b' := ⦋b⦌)
      (SimplexCategory.const _ _ 0) (SimplexCategory.const _ _ 0) rightTarget := by
  have hl : ∀ r i j h, w.len r i j h = 0 := fun r i j h =>
    w.len_idle r i j h (by rw [ho i]; decide) ((ho i).trans (ho j).symm)
  exact ext_of_val (funext fun i => (ho i).trans rfl)
    (funext fun r => funext fun i => funext fun j => funext fun h => (hl r i j h).trans rfl)
    fun r s h i j h' x _ _ => absurd x.isLt (by simp [hl])

/-- Moving vertices forward within the object `2` does not change a restriction. -/
theorem restrict_eq_of_idle_le {a b a' b' : SimplexCategory} (w : MonadModulesCell a.len b.len)
    (θ θ' : a' ⟶ a) (φ : b' ⟶ b) (h : ∀ i, θ.toOrderHom i ≤ θ'.toOrderHom i)
    (h2 : ∀ i, θ.toOrderHom i = θ'.toOrderHom i ∨
      (w.obj (θ.toOrderHom i) = 2 ∧ w.obj (θ'.toOrderHom i) = 2)) :
    w.restrict θ φ = w.restrict θ' φ := by
  have ho : ∀ i, w.obj (θ.toOrderHom i) = w.obj (θ'.toOrderHom i) := fun i =>
    (h2 i).elim (congrArg _) fun e => e.1.trans e.2.symm
  have top : ∀ {i j}, i ≤ j → w.obj i = 2 → w.obj j = 2 := fun hij hi =>
    le_antisymm (Fin.le_last _) (hi.symm.le.trans (w.obj_monotone hij))
  have idle : ∀ r {i j} (hij : i ≤ j), w.obj i = 2 → w.len r i j hij = 0 := fun r i j hij hi =>
    w.len_idle r i j hij (by rw [hi]; decide) (hi.trans (top hij hi).symm)
  have step : ∀ r i, w.len r (θ.toOrderHom i) (θ'.toOrderHom i) (h i) = 0 := fun r i => by
    rcases h2 i with e | e
    · exact (congrArg (fun j : {j // θ.toOrderHom i ≤ j} => w.len r _ j.1 j.2)
        (Subtype.ext e.symm : (⟨_, h i⟩ : {j // θ.toOrderHom i ≤ j}) = ⟨_, le_rfl⟩)).trans
          (w.len_self r _)
    · exact idle r _ e.1
  have hlen : ∀ r i j (hij : i ≤ j), w.len r _ _ (θ.toOrderHom.monotone hij) =
      w.len r _ _ (θ'.toOrderHom.monotone hij) := fun r i j hij => by
    rcases h2 i with e | e
    · have := w.len_add r _ _ _ (θ.toOrderHom.monotone hij) (h j)
      simp only [step, add_zero] at this
      refine this.trans ?_
      exact congrArg (fun k : {k // k ≤ θ'.toOrderHom j} => w.len r k.1 _ k.2)
        (Subtype.ext e :
          (⟨θ.toOrderHom i, (θ.toOrderHom.monotone hij).trans (h j)⟩ :
            {k // k ≤ θ'.toOrderHom j}) =
          ⟨_, θ'.toOrderHom.monotone hij⟩)
    · rw [idle r _ e.1, idle r _ e.2]
  refine ext_of_val (funext ho) (funext fun r => funext fun i => funext fun j =>
    funext fun hij => hlen _ i j hij) fun r s hrs i j hij x y exy => ?_
  rcases h2 i with e | e
  · have key : ∀ (k : Fin (a.len + 1)) (hk : k ≤ θ'.toOrderHom j) (_ : θ.toOrderHom i = k)
        (y' : Fin (w.len (φ.toOrderHom r) k (θ'.toOrderHom j) hk)), (x : ℕ) = y' →
        ((w.restrict θ φ).map r s hrs i j hij x : ℕ) =
          w.map _ _ (φ.toOrderHom.monotone hrs) k _ hk y' := by
      rintro k hk rfl y' hy
      exact w.map_fst _ _ (φ.toOrderHom.monotone hrs) _ _ _ (θ.toOrderHom.monotone hij) (h j)
        x y' hy
    exact key _ (θ'.toOrderHom.monotone hij) e y exy
  · exact absurd (x.isLt.trans_eq (idle _ _ e.1)) (Nat.not_lt_zero _)

end MonadModulesCell

namespace BarResolution

variable {B : Canon.MultiSimplicialSpace.{0} 3} {S : Set (Fin 3)} (h₂ : (2 : Fin 3) ∈ S)
  (ρ : moduleSubShape S ⟶ B)

/-- The value of the modules at the object `2`. -/
def targetObject : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌ :=
  (ρ.app (op (zeroIndex 3))).app (op ⦋0⦌) ⟨MonadModulesCell.rightTarget, fun _ => h₂⟩

variable {K K' : Fin 3 → SimplexCategory} {m m' : SimplexCategoryᵒᵖ}

/-- The value of the modules at a cell. -/
def baseValue (w : (moduleCells S).obj (op K)) (m : SimplexCategoryᵒᵖ) :
    (B.obj (op K)).obj m :=
  (ρ.app (op K)).app m w

theorem baseValue_map (w : (moduleCells S).obj (op K)) (g : K' ⟶ K) :
    act B g (baseValue ρ w m) = baseValue ρ ((moduleCells S).map g.op w) m :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (ρ.naturality g.op) m) w).symm

theorem baseValue_simplexMap (w : (moduleCells S).obj (op K)) (ψ : m ⟶ m') :
    (B.obj (op K)).map ψ (baseValue ρ w m) = baseValue ρ w m' :=
  (NatTrans.naturality_apply (ρ.app (op K)) ψ w).symm

/-- A cell that ends at `2` has its last vertex at the target. -/
theorem topAt_baseValue (w : (moduleCells S).obj (op K))
    (hw : w.1.obj (Fin.last _) = 2) : TopAt B (targetObject h₂ ρ) (baseValue ρ w m) :=
  fun c g hg => by
  rw [baseValue_map]
  have hg' := MonadModulesCell.eq_restrict_rightTarget ((moduleCells S).map g.op w).1 fun i =>
    (congrArg w.1.obj (hg i)).trans hw
  have hp : (ρ.app (op c)).app (op ⦋0⦌) ((moduleCells S).map g.op w) =
      (B.map (show c ⟶ (fun _ => ⦋0⦌) from fun _ => SimplexCategory.const _ _ 0).op).app (op ⦋0⦌)
        (targetObject h₂ ρ) := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ρ.naturality (show c ⟶ (fun _ => ⦋0⦌) from fun _ => SimplexCategory.const _ _ 0).op)
        (op ⦋0⦌)) _)
    exact congrArg _ (Subtype.ext hg')
  refine Eq.trans ?_ (congrArg ((B.obj (op c)).map (SimplexCategory.const m.unop ⦋0⦌ 0).op) hp)
  exact NatTrans.naturality_apply (ρ.app (op c)) (SimplexCategory.const m.unop ⦋0⦌ 0).op _

/-- The value at a cell with all objects `2` is degenerate. -/
theorem baseValue_eq_degenerateAt (w : (moduleCells S).obj (op K))
    (hw : ∀ i, w.1.obj i = 2) :
    baseValue ρ w m = degenerateAt B (targetObject h₂ ρ) (op K) m := by
  let g : K ⟶ K := indexHom (SimplexCategory.const _ _ (Fin.last _)) fun _ => 𝟙 _
  refine Eq.trans ?_ (topAt_baseValue h₂ ρ w (hw _) K g fun _ => rfl)
  rw [baseValue_map]
  refine congrArg (fun v => baseValue ρ v m) (Subtype.ext ?_)
  exact (MonadModulesCell.eq_restrict_rightTarget w.1 hw).trans
    (MonadModulesCell.eq_restrict_rightTarget ((moduleCells S).map g.op w).1 fun i => hw _).symm

/-- The cut of a cell: the vertices at `2` go to the new last vertex. -/
def moduleCut (w : (moduleCells S).obj (op K)) : K 0 ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if w.1.obj i = 2 then 1 else 0, fun i j h => by
    have := w.1.obj_monotone h
    dsimp only
    split_ifs with hi hj
    · exact le_rfl
    · exact absurd (le_antisymm (Fin.le_last _) (hi.symm.le.trans this)) hj
    · exact Fin.zero_le _
    · exact le_rfl⟩

theorem moduleCut_map (w : (moduleCells S).obj (op K)) (g : K' ⟶ K) :
    moduleCut ((moduleCells S).map g.op w) = g 0 ≫ moduleCut w :=
  rfl

variable {h₂ ρ} {r : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌}
  (Q : slice B (targetObject h₂ ρ) ⟶ slice B r)

/-- The bridge of a cell ending at `2`: its extension to the slice, moved. -/
def bridge (w : (moduleCells S).obj (op K)) (hw : w.1.obj (Fin.last _) = 2)
    (m : SimplexCategoryᵒᵖ) : (B.obj (op (shiftFirst.obj K))).obj m :=
  ((Q.app (op K)).app m (extend (baseValue ρ w m) (topAt_baseValue h₂ ρ w hw))).1

/-- Bridges commute with the maps of indices that keep the last vertex at `2`. -/
theorem bridge_map (w : (moduleCells S).obj (op K)) (hw : w.1.obj (Fin.last _) = 2)
    (g : K' ⟶ K) (hw' : ((moduleCells S).map g.op w).1.obj (Fin.last _) = 2) :
    act B (shiftFirst.map g) (bridge Q w hw m) =
      bridge Q ((moduleCells S).map g.op w) hw' m := by
  refine Eq.trans (congrArg Subtype.val (ConcreteCategory.congr_hom
    (NatTrans.congr_app (Q.naturality g.op) m) _)).symm ?_
  refine congrArg Subtype.val (congrArg ((Q.app (op K')).app m) (Subtype.ext ?_))
  change act B (shiftFirst.map g) (act B (collapseTop K) (baseValue ρ w m)) =
    act B (collapseTop K') (baseValue ρ ((moduleCells S).map g.op w) m)
  rw [← baseValue_map, act_comp, act_comp, baseValue_map, baseValue_map]
  refine congrArg (fun v => baseValue ρ v m) (Subtype.ext ?_)
  change w.1.restrict ((shiftFirst.map g ≫ collapseTop K) 0)
      ((shiftFirst.map g ≫ collapseTop K) 1) =
    w.1.restrict ((collapseTop K' ≫ g) 0) ((collapseTop K' ≫ g) 1)
  rw [show (shiftFirst.map g ≫ collapseTop K) 1 = (collapseTop K' ≫ g) 1 from
    (Category.comp_id (g 1)).trans (Category.id_comp (g 1)).symm]
  have hle : ∀ i, ((collapseTop K' ≫ g) 0).toOrderHom i ≤
      ((shiftFirst.map g ≫ collapseTop K) 0).toOrderHom i ∧
      (((collapseTop K' ≫ g) 0).toOrderHom i =
        ((shiftFirst.map g ≫ collapseTop K) 0).toOrderHom i ∨
      (w.1.obj (((collapseTop K' ≫ g) 0).toOrderHom i) = 2 ∧
        w.1.obj (((shiftFirst.map g ≫ collapseTop K) 0).toOrderHom i) = 2)) := fun i => by
    change (g 0).toOrderHom ((extendTop OrderHom.id).toOrderHom i) ≤
        (extendTop OrderHom.id).toOrderHom ((shiftTop.map (g 0)).toOrderHom i) ∧
      ((g 0).toOrderHom ((extendTop OrderHom.id).toOrderHom i) =
        (extendTop OrderHom.id).toOrderHom ((shiftTop.map (g 0)).toOrderHom i) ∨
      (w.1.obj ((g 0).toOrderHom ((extendTop OrderHom.id).toOrderHom i)) = 2 ∧
        w.1.obj ((extendTop OrderHom.id).toOrderHom ((shiftTop.map (g 0)).toOrderHom i)) = 2))
    induction i using Fin.lastCases with
    | last =>
      erw [shiftTop_map_last, extendTop_last, extendTop_last]
      exact ⟨Fin.le_last _, Or.inr ⟨hw', hw⟩⟩
    | cast i =>
      erw [shiftTop_map_castSucc, extendTop_castSucc, extendTop_castSucc]
      exact ⟨le_rfl, Or.inl rfl⟩
  exact (MonadModulesCell.restrict_eq_of_idle_le w.1 _ _ _ (fun i => (hle i).1)
    fun i => (hle i).2).symm

/-- Bridges commute with the simplicial operators. -/
theorem bridge_simplexMap (w : (moduleCells S).obj (op K)) (hw : w.1.obj (Fin.last _) = 2)
    (ψ : m ⟶ m') :
    (B.obj (op (shiftFirst.obj K))).map ψ (bridge Q w hw m) = bridge Q w hw m' := by
  refine Eq.trans (congrArg Subtype.val (NatTrans.naturality_apply (Q.app (op K)) ψ _)).symm ?_
  refine congrArg Subtype.val (congrArg ((Q.app (op K)).app m') (Subtype.ext ?_))
  change (B.obj _).map ψ (act B (collapseTop K) (baseValue ρ w m)) = _
  rw [← act_simplexMap, baseValue_simplexMap]
  rfl

/-- Over a cell with all objects `2` the bridge is the value of the map of slices at the point. -/
theorem bridge_last (w : (moduleCells S).obj (op K)) (hw : ∀ i, w.1.obj i = 2)
    (x : ((basePoint.{0} : Canon.MultiSimplicialSpace.{0} 3).obj (op K)).obj m) :
    bridge Q w (hw _) m = (((slicePoint B (targetObject h₂ ρ) ≫ Q).app (op K)).app m x).1 := by
  refine congrArg Subtype.val (congrArg ((Q.app (op K)).app m) (Subtype.ext ?_))
  exact (congrArg (act B (collapseTop K)) (baseValue_eq_degenerateAt h₂ ρ w hw)).trans
    (degenerateAt_map B _ (collapseTop K).op m)

/-- The value of the modules at a cell. -/
def moduleValue (w : (moduleCells S).obj (op K)) (m : SimplexCategoryᵒᵖ) :
    (B.obj (op K)).obj m :=
  if hw : w.1.obj (Fin.last _) = 2 then
    act B (frontFirst K ≫ pushFirst (moduleCut w)) (bridge Q w hw m)
  else baseValue ρ w m

theorem moduleValue_of_last_ne {w : (moduleCells S).obj (op K)}
    (hw : w.1.obj (Fin.last _) ≠ 2) : moduleValue Q w m = baseValue ρ w m :=
  dif_neg hw

variable (hQ : Q ≫ sliceProj B r = sliceProj B (targetObject h₂ ρ))

include hQ

/-- The front of a bridge is the cell. -/
theorem bridge_front (w : (moduleCells S).obj (op K)) (hw : w.1.obj (Fin.last _) = 2) :
    act B (frontFirst K) (bridge Q w hw m) = baseValue ρ w m :=
  Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hQ (op K)) m) _)
    (sliceProj_extend (baseValue ρ w m) (topAt_baseValue h₂ ρ w hw))

theorem moduleValue_map (w : (moduleCells S).obj (op K)) (g : K' ⟶ K) :
    act B g (moduleValue Q w m) = moduleValue Q ((moduleCells S).map g.op w) m := by
  have hlast : ((moduleCells S).map g.op w).1.obj (Fin.last _) =
      w.1.obj ((g 0).toOrderHom (Fin.last _)) := rfl
  by_cases hw : w.1.obj (Fin.last _) = 2
  · rw [moduleValue, dif_pos hw, act_comp]
    rw [← Category.assoc, frontFirst_naturality, Category.assoc, shiftFirst_map_comp_push]
    by_cases hw' : ((moduleCells S).map g.op w).1.obj (Fin.last _) = 2
    · rw [moduleValue, dif_pos hw', ← Category.assoc, ← act_comp, bridge_map Q w hw g hw',
        moduleCut_map]
    · rw [moduleValue_of_last_ne Q hw']
      have hc : pushFirst (g 0 ≫ moduleCut w) = 𝟙 _ := by
        funext j
        induction j using Fin.cases with
        | zero =>
          refine shiftTopPush_eq_id fun i => if_neg fun h => hw' ?_
          exact le_antisymm (Fin.le_last _) (h.symm.le.trans
            (((moduleCells S).map g.op w).1.obj_monotone (Fin.le_last i)))
        | succ j => rfl
      rw [hc, Category.id_comp, ← frontFirst_naturality, ← act_comp, ← baseValue_map,
        bridge_front Q hQ w hw]
  · have hw' : ((moduleCells S).map g.op w).1.obj (Fin.last _) ≠ 2 := fun h =>
      hw (le_antisymm (Fin.le_last _) ((hlast.symm.trans h).symm.le.trans
        (w.1.obj_monotone (Fin.le_last _))))
    rw [moduleValue_of_last_ne Q hw, moduleValue_of_last_ne Q hw', baseValue_map]

omit hQ in
theorem moduleValue_simplexMap (w : (moduleCells S).obj (op K)) (ψ : m ⟶ m') :
    (B.obj (op K)).map ψ (moduleValue Q w m) = moduleValue Q w m' := by
  by_cases hw : w.1.obj (Fin.last _) = 2
  · rw [moduleValue, moduleValue, dif_pos hw, dif_pos hw, ← act_simplexMap, bridge_simplexMap]
  · rw [moduleValue_of_last_ne Q hw, moduleValue_of_last_ne Q hw, baseValue_simplexMap]

/-- **The modules moved by a map of slices.** -/
def moduleMap : moduleSubShape S ⟶ B where
  app K :=
    { app := fun m => ↾fun (w : (moduleCells S).obj K) => moduleValue Q (K := K.unop) w m
      naturality := fun _ _ ψ => ConcreteCategory.hom_ext _ _
        fun (w : (moduleCells S).obj K) =>
          (moduleValue_simplexMap Q (K := K.unop) w ψ).symm }
  naturality K _ g := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _
    fun (w : (moduleCells S).obj K) =>
      (moduleValue_map Q hQ (K := K.unop) w g.unop).symm

/-- At a cell ending at `2` the moved modules are the bridge cut at `2`. -/
theorem moduleMap_app_of_last_eq {w : (moduleCells S).obj (op K)}
    (hw : w.1.obj (Fin.last _) = 2) :
    ((moduleMap Q hQ).app (op K)).app m w =
      act B (frontFirst K ≫ pushFirst (moduleCut w)) (bridge Q w hw m) :=
  dif_pos hw

/-- Away from `2` nothing moves. -/
theorem moduleMap_app_of_last_ne {w : (moduleCells S).obj (op K)}
    (hw : w.1.obj (Fin.last _) ≠ 2) :
    ((moduleMap Q hQ).app (op K)).app m w = (ρ.app (op K)).app m w :=
  moduleValue_of_last_ne Q hw

/-- On objects other than `2` the moved modules are the given ones. -/
theorem moduleSubShapeIncl_moduleMap {T : Set (Fin 3)} (h : T ⊆ S) (hT : (2 : Fin 3) ∉ T) :
    moduleSubShapeIncl h ≫ moduleMap Q hQ = moduleSubShapeIncl h ≫ ρ :=
  NatTrans.ext (funext fun K => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun (w : (moduleCells T).obj K) => moduleMap_app_of_last_ne Q hQ (K := K.unop) (m := m)
      (w := ⟨w.1, fun i => h (w.2 i)⟩) fun e => hT (e ▸ w.2 (Fin.last _)))

/-- The moved modules send `2` to the target of the map of slices. -/
theorem targetObject_moduleMap : targetObject h₂ (moduleMap Q hQ) = r := by
  refine (moduleMap_app_of_last_eq Q hQ (K := zeroIndex 3)
    (w := ⟨MonadModulesCell.rightTarget, fun _ => h₂⟩) rfl).trans ?_
  refine (Subtype.property ((Q.app (op (zeroIndex 3))).app (op ⦋0⦌) _) (zeroIndex 3) _
    fun i => shiftTopPush_eq_last (fun _ => rfl) _).trans ?_
  rw [degenerateAt]
  refine (congrArg (fun a => (B.obj _).map a _) (congrArg Quiver.Hom.op
    (Subsingleton.elim _ (𝟙 (⦋0⦌ : SimplexCategory))))).trans ?_
  refine (congrArg (fun g => (B.obj _).map _ ((B.map g).app (op ⦋0⦌) r))
    (congrArg Quiver.Hom.op
      (funext fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _ :
        _ = 𝟙 (zeroIndex 3)))).trans ?_
  simp

omit hQ in
/-- On the monad the modules moved from an adjunction are the monad of the adjunction. -/
theorem monad_moduleMap (a : adjunctionShape ⟶ B)
    (Q : slice B (targetObject (Set.mem_univ 2) (moduleToAdjunction ≫ a)) ⟶ slice B r)
    (hQ : Q ≫ sliceProj B r = sliceProj B _) :
    monadToRightModule ≫ rightModuleIncl ≫ moduleMap Q hQ = monadToAdjunction ≫ a := by
  rw [← monadToRightModule_moduleToAdjunction, Category.assoc, Category.assoc]
  exact moduleSubShapeIncl_moduleMap Q hQ (Set.subset_univ _) (by decide)

end BarResolution

end HigherFusion
