import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.InertBoundary
import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.TimedStage
import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.PartCell

/-!
# Cells over the collage and the interval

Over a simplex all of whose discs sit at one time the cell takes the values of the map at that
time. Over any other one the discs start at time `0`, so its slice is the slice in the collage,
where the inert arrows give a part, and the values there extend from the boundary.

## Main results

* `Canon.PartialGrid.exists_timedCell`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open scoped CategoryTheory.Join

universe u

namespace Canon.PartialGrid

open RelativeExtension RelativeJoin

variable {n k : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

instance quasicategory_timedValues (c : Discrete PUnit.{1}) :
    SSet.Quasicategory ((valueDiagram S).obj c) :=
  quasicategory_valueSpace S

instance quasicategory_timedCollage : SSet.Quasicategory (timedCollage.{u} n) :=
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 1
  inferInstance

/-- All of a join onto its right part, the left part to its first vertex. -/
def collapseLeft (k : ℕ) (a : SimplexCategory) : joinObj k a ⟶ ⦋k⦌ :=
  SimplexCategory.Hom.mk ⟨fun l : Fin (a.len + k + 1 + 1) ↦
    (⟨(l : ℕ) - (a.len + 1), by have := l.isLt; omega⟩ : Fin (k + 1)),
    fun _ _ h ↦ Fin.le_def.2 (Nat.sub_le_sub_right (Fin.le_def.1 h) _)⟩

theorem collapseLeft_left {a : SimplexCategory} (i : Fin (a.len + 1)) :
    (collapseLeft k a).toOrderHom (left i) = 0 :=
  Fin.ext (Nat.sub_eq_zero_of_le i.isLt.le)

theorem collapseLeft_right {a : SimplexCategory} (j : Fin (k + 1)) :
    (collapseLeft k a).toOrderHom (right j) = j :=
  Fin.ext (by
    show a.len + 1 + (j : ℕ) - (a.len + 1) = j
    omega)

theorem rightIncl_collapseLeft (a : SimplexCategory) :
    rightIncl k a ≫ collapseLeft k a = 𝟙 _ :=
  hom_ext fun j ↦ collapseLeft_right j

theorem joinMap_collapseLeft {a b : SimplexCategory} (f : b ⟶ a) :
    joinMap k f ≫ collapseLeft k a = collapseLeft k b :=
  hom_ext fun l ↦ by
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := exists_left_or_right (m := b.len) (n := k) l
    · show (collapseLeft k a).toOrderHom ((joinMap k f).toOrderHom (left i)) = _
      rw [show (joinMap k f).toOrderHom (left i) = left (f.toOrderHom i) from joinFun_left f i,
        collapseLeft_left, collapseLeft_left]
    · show (collapseLeft k a).toOrderHom ((joinMap k f).toOrderHom (right j)) = _
      rw [show (joinMap k f).toOrderHom (right j) = right j from joinFun_right f j,
        collapseLeft_right, collapseLeft_right]

variable (ρ : (timedCollage.{u} n) _⦋k⦌)

/-- The slice in the collage as a slice over the interval, the new vertices at the first time. -/
noncomputable def liftTime :
    (overSimplex (IsUpGrid.{u} n) ρ.1 : SSet.{u}) ⟶ overSimplex (IsTimedGrid.{u} n) ρ where
  app a := ↾fun κ ↦ ⟨(κ.1, (Δ[1] : SSet.{u}).map (collapseLeft k a.unop).op ρ.2),
    Prod.ext κ.2.1 ((map_op_map_op (X := (Δ[1] : SSet.{u})) (rightIncl k a.unop)
      (collapseLeft k a.unop) ρ.2).trans (by
        rw [rightIncl_collapseLeft]
        exact (Δ[1] : SSet.{u}).map_id_apply _ ρ.2)), κ.2.2⟩
  naturality a b g := ConcreteCategory.hom_ext _ _ fun κ ↦ by
    refine Subtype.ext (Prod.ext rfl ?_)
    show (Δ[1] : SSet.{u}).map (collapseLeft k b.unop).op ρ.2 =
      (Δ[1] : SSet.{u}).map (joinMap k g.unop).op ((Δ[1] : SSet.{u}).map (collapseLeft k _).op ρ.2)
    rw [map_op_map_op, joinMap_collapseLeft]

theorem isIso_liftTime (h₀ : timeAt ρ (0 : Fin (k + 1)) = 0) : IsIso (liftTime ρ) := by
  have : ∀ a, IsIso ((liftTime ρ).app a) := fun a ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun κ κ' h ↦ Subtype.ext (congrArg (fun w ↦ w.1.1) h), ?_⟩
    intro κ
    refine ⟨⟨κ.1.1, congrArg Prod.fst κ.2.1, κ.2.2⟩, Subtype.ext (Prod.ext rfl ?_)⟩
    refine SSet.stdSimplex.objEquiv.injective (hom_ext fun l ↦ ?_)
    have hr : ∀ j, timeAt κ.1 (right j) = timeAt ρ j := fun j ↦
      congrArg (fun w ↦ timeAt (m := op ⦋k⦌) w j) κ.2.1
    show timeAt ρ ((collapseLeft k a.unop).toOrderHom l) = timeAt κ.1 l
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := exists_left_or_right (m := a.unop.len) (n := k) l
    · rw [collapseLeft_left, h₀]
      refine (le_antisymm ?_ (Fin.zero_le _)).symm
      exact (timeAt_mono κ.1 (left_le_right i 0)).trans_eq ((hr 0).trans h₀)
    · rw [collapseLeft_right, hr j]
  exact NatIso.isIso_of_isIso_app _

variable {Φs : Fin 2 → (upCollage.{u} n ⟶ valueSpace S)} {Φ : TimedStage n S k}

/-- A join with a simplex whose discs sit at one time has its discs at that time. -/
theorem atTime_join {t : Fin 2} (ht : AtTime t ρ) {a : SimplexCategory}
    (κ : (overSimplex (IsTimedGrid.{u} n) ρ : SSet.{u}).obj (op a)) :
    AtTime (m := op (joinObj k a)) t κ.1 := fun l hl ↦ by
  obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := exists_left_or_right (m := a.len) (n := k) l
  · exact absurd (κ.2.2 i) hl
  · refine (congrArg (fun w ↦ timeAt (m := op ⦋k⦌) w j) κ.2.1).trans (ht j fun hg ↦ hl ?_)
    exact (isTimedGrid_map_iff (rightIncl k a) κ.1 j).1 (κ.2.1.symm ▸ hg)

/-- The values at one time on the joins with a simplex. -/
noncomputable def constFill (t : Fin 2) :
    (overSimplex (IsTimedGrid.{u} n) ρ : SSet.{u}) ⟶ joinShift k (valueSpace S) where
  app a := ↾fun κ ↦ (Φs t).app (op (joinObj k a.unop)) κ.1.1
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun κ ↦
    NatTrans.naturality_apply (Φs t) (joinMap k g.unop).op κ.1.1

/-- The values at faces of joins with a simplex whose discs sit at one time. -/
theorem IsTimedStage.cellBoundary_eq (hΦ : IsTimedStage Φs Φ) {t : Fin 2} (ht : AtTime t ρ)
    {a b : SimplexCategory} (κ : (overSimplex (IsTimedGrid.{u} n) ρ : SSet.{u}).obj (op a))
    (y : b ⟶ joinObj k a) (h : MissesRight y) :
    (cellBoundary Φ ρ).val κ y h =
      (Φs t).app (op b) ((upCollage.{u} n).map y.op κ.1.1) :=
  hΦ.missValue_eq (joinEl (timedPoint n) (IsTimedGrid n) ρ κ) (short_join κ) y
    (missed_of_missesRight h) ((atTime_join ρ ht κ).map y)

/-- The values at faces of a simplex whose discs sit at one time. -/
theorem IsTimedStage.topValue_eq (hΦ : IsTimedStage Φs Φ) {t : Fin 2} (ht : AtTime t ρ)
    {b : SimplexCategory} (s : b ⟶ ⦋k⦌) (h : ∃ i, ∀ l, s.toOrderHom l ≠ i) :
    topValue Φ ρ s h = (Φs t).app (op b) ((upCollage.{u} n).map s.op ρ.1) :=
  hΦ.missValue_eq (topEl (timedPoint n) ρ) (short_top ρ) s (missed_of_notSurjective h) (ht.map s)

/-- Over a simplex whose discs sit at one time, the values of the map at that time form a cell. -/
theorem exists_constCell (hΦ : IsTimedStage Φs Φ) {t : Fin 2} (ht : AtTime t ρ) :
    ∃ C : Cell Φ ρ, C.apex = (Φs t).app (op ⦋k⦌) ρ.1 ∧
      ∀ {a : SimplexCategory} (κ : (overSimplex (IsTimedGrid.{u} n) ρ : SSet.{u}).obj (op a)),
        C.fill.app (op a) κ = (Φs t).app (op (joinObj k a)) κ.1.1 := by
  refine ⟨⟨constFill (Φs := Φs) ρ t, (Φs t).app (op ⦋k⦌) ρ.1, fun {a} κ ↦ ?_,
    fun {a b} κ y h ↦ ?_, fun {a} κ {j} hj ↦ ?_, fun {b} s h ↦ ?_, fun {j} hj ↦ ?_⟩, rfl,
    fun _ ↦ rfl⟩
  · have e : (upCollage.{u} n).map (rightIncl k a).op κ.1.1 = ρ.1 := congrArg Prod.fst κ.2.1
    refine Eq.trans ?_ (congrArg ((Φs t).app (op ⦋k⦌)) e)
    exact (NatTrans.naturality_apply (Φs t) (rightIncl k a).op κ.1.1).symm
  · exact (NatTrans.naturality_apply (Φs t) y.op κ.1.1).symm.trans
      (hΦ.cellBoundary_eq ρ ht κ y h).symm
  · refine Eq.trans ?_ (hΦ.cellBoundary_eq ρ ht κ _ (missesRight_rightMap j)).symm
    exact congrArg ((Φs t).app (op (joinObj k a))) (congrArg Prod.fst hj).symm
  · exact (NatTrans.naturality_apply (Φs t) s.op ρ.1).symm.trans
      (hΦ.topValue_eq ρ ht s h).symm
  · refine Eq.trans ?_ (hΦ.topValue_eq ρ ht _ (collapseAt_ne_succ j)).symm
    exact congrArg ((Φs t).app (op ⦋k⦌)) (congrArg Prod.fst hj).symm

/-- A simplex which does not start at a grid and whose discs do not all sit at time `1` starts at
time `0`. -/
theorem timeAt_zero_of_not_atTime (h : ¬ AtTime 1 ρ) : timeAt ρ (0 : Fin (k + 1)) = 0 := by
  by_contra hne
  refine h fun l _ ↦ ?_
  have := timeAt_mono ρ (Fin.zero_le (l : Fin (k + 1)))
  revert this hne
  generalize timeAt ρ (0 : Fin (k + 1)) = x
  generalize timeAt ρ l = y
  revert x y
  decide

/-- The values at faces of joins with lifted simplices lie over the pointed sets. -/
theorem IsTimedStage.base_cellBoundary (hΦ : IsTimedStage Φs Φ) {a b : SimplexCategory}
    (κ : (overSimplex (IsUpGrid.{u} n) ρ.1 : SSet.{u}).obj (op a))
    {c : ComposableArrows SegalGammaᵒᵖ (joinObj k a).len}
    (hc : (collageBase n).app (op (joinObj k a)) κ.1.down = c)
    (y : b ⟶ joinObj k a) (hy : MissesRight y) :
    (RelativeNerve.reversedBase S.diagram).app (op b)
        ((cellBoundary Φ ρ).val ((liftTime ρ).app (op a) κ) y hy) =
      ⟨y.toOrderHom.monotone.functor ⋙ c⟩ := by
  refine (hΦ.base_missValue (joinEl (timedPoint n) (IsTimedGrid n) ρ ((liftTime ρ).app (op a) κ))
    (short_join _) y (missed_of_missesRight hy)).trans ?_
  subst hc
  exact congrArg ULift.up (NatTrans.naturality_apply (collageBase n) y.op κ.1.down)

/-- The values at faces of a simplex lie over the pointed sets. -/
theorem IsTimedStage.base_topValue (hΦ : IsTimedStage Φs Φ) {b : SimplexCategory}
    (s : b ⟶ ⦋k⦌) (hs : ∃ i, ∀ l, s.toOrderHom l ≠ i) :
    (RelativeNerve.reversedBase S.diagram).app (op b) (topValue Φ ρ s hs) =
      ⟨s.toOrderHom.monotone.functor ⋙
        ((collageBase n).app (op ⦋k⦌) ρ.1.down : ComposableArrows SegalGammaᵒᵖ k)⟩ := by
  refine (hΦ.base_missValue (topEl (timedPoint n) ρ) (short_top ρ) s
    (missed_of_notSurjective hs)).trans ?_
  exact congrArg ULift.up (NatTrans.naturality_apply (collageBase n) s.op ρ.1.down)

/-- The values at legs of lifted joins are those of the map at time `0`. -/
theorem IsTimedStage.cellBoundary_leg (hΦ : IsTimedStage Φs Φ)
    (h₀ : timeAt ρ (0 : Fin (k + 1)) = 0) {a : SimplexCategory}
    (κ : (overSimplex (IsUpGrid.{u} n) ρ.1 : SSet.{u}).obj (op a))
    (y : ⦋1⦌ ⟶ joinObj k a) (hy : MissesRight y) {i : Fin (a.len + 1)}
    (hi : y.toOrderHom 0 = left i)
    (hy₁ : y.toOrderHom 1 = right 0 ∨ ∃ j, y.toOrderHom 1 = left j) :
    (cellBoundary Φ ρ).val ((liftTime ρ).app (op a) κ) y hy =
      (Φs 0).app (op ⦋1⦌) ((upCollage.{u} n).map y.op κ.1) := by
  refine hΦ.missValue_eq (joinEl (timedPoint n) (IsTimedGrid n) ρ ((liftTime ρ).app (op a) κ))
    (short_join _) y (missed_of_missesRight hy) fun l _ ↦ ?_
  show timeAt ρ ((collapseLeft k a).toOrderHom (y.toOrderHom l)) = 0
  obtain rfl | rfl : l = 0 ∨ l = 1 := Fin.exists_fin_two.1 ⟨l, rfl⟩
  · rw [hi, collapseLeft_left, h₀]
  · obtain hr | ⟨j, hj⟩ := hy₁
    · rw [hr, collapseLeft_right, h₀]
    · rw [hj, collapseLeft_left, h₀]

omit Φ in
/-- A right anodyne part of the slice over the first vertex lifts to one of the slice. -/
theorem rightAnodyne_of_comp_toFirst {A : SSet.{u}} (σ : (upCollage.{u} n) _⦋k⦌)
    (i : A ⟶ overSimplex (IsUpGrid.{u} n) σ) [Mono (i ≫ toFirst (IsUpGrid.{u} n) σ)]
    (hi : SSet.rightAnodyne (i ≫ toFirst (IsUpGrid.{u} n) σ)) : SSet.rightAnodyne i := by
  have := rlp_toFirst (IsUpGrid.{u} n) σ _
    (MorphismProperty.monomorphisms.infer_property (i ≫ toFirst (IsUpGrid.{u} n) σ))
  have sq : CommSq i (i ≫ toFirst (IsUpGrid.{u} n) σ) (toFirst (IsUpGrid.{u} n) σ) (𝟙 _) :=
    ⟨(Category.comp_id _).symm⟩
  rw [← sq.fac_left]
  exact MorphismProperty.comp_mem _ _ _ hi
    (SSet.rightAnodyne_of_section (rlp_toFirst (IsUpGrid.{u} n) σ) sq.fac_right)

/-- Over a simplex whose discs sit at both times, the values extend to a cell over the pointed
sets. -/
theorem exists_mixedCell (hn : 1 ≤ n) (hΦ : IsTimedStage Φs Φ)
    (hlegs : ∀ e : (upCollage.{u} n) _⦋1⦌,
      IsUpGrid.{u} n ((upCollage.{u} n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) →
      SegalGamma.IsInert
        ((collageBase n).app _ e.down : ComposableArrows SegalGammaᵒᵖ 1).hom.unop →
      RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv ((Φs 0).app (op ⦋1⦌) e)))
    (hρ : ¬ IsTimedGrid.{u} n (RelativeExtension.firstVertex ρ))
    (h₀ : timeAt ρ (0 : Fin (k + 1)) = 0)
    (hD : ∀ j, (timedCollage.{u} n).map (collapseAt j).op ρ ≠ ρ) :
    ∃ C : Cell Φ ρ, (RelativeNerve.reversedBase S.diagram).app _ C.apex =
      ⟨(collageBase n).app (op ⦋k⦌) ρ.1.down⟩ := by
  obtain ⟨s, hs, hs'⟩ :=
    exists_inertSection (n := n) (chainBelow ρ.1).right (Nat.one_le_iff_ne_zero.1 hn)
  obtain ⟨i₀, hi₀, hi₁, hia, hbase⟩ := exists_part ρ.1 hρ s hs hs'
  have := isIso_liftTime ρ h₀
  have hanod := rightAnodyne_of_comp_toFirst ρ.1 i₀ hia
  have : Mono (i₀ ≫ liftTime ρ) := mono_comp _ _
  obtain ⟨h, z, hbd, hright, hz, hzb⟩ := exists_values_of_inertBoundary (chainBelow ρ.1)
    (c := ((collageBase n).app (op ⦋k⦌) ρ.1.down : ComposableArrows SegalGammaᵒᵖ k)) rfl
    ((cellBoundary Φ ρ).comap (i₀ ≫ liftTime ρ)) (fun {b} s hs ↦ topValue Φ ρ s hs)
    (fun g s h h' ↦ topValue_comp Φ ρ g s h)
    (fun κ s hs hm ↦ cellBoundary_rightIncl Φ ρ ((i₀ ≫ liftTime ρ).app _ κ) s hs hm)
    (fun {a b} κ y hy ↦ hΦ.base_cellBoundary ρ (i₀.app (op a) κ) (hbase (a := op a) κ) y hy)
    (fun {b} s hs ↦ hΦ.base_topValue ρ s hs)
    (fun {a} κ y hy l hl hy₁ hinert ↦ by
      have hb : (collageBase n).app _ ((upCollage.{u} n).map y.op (i₀.app (op a) κ).1).down =
          joinFace κ y ⋙ cellBase (chainBelow ρ.1) :=
        (NatTrans.naturality_apply (collageBase n) y.op (i₀.app (op a) κ).1.down).trans
          (congrArg (fun w ↦ (nerve SegalGammaᵒᵖ).map y.op w) (hbase (a := op a) κ))
      have hval := hΦ.cellBoundary_leg ρ h₀ (i₀.app (op a) κ) y hy hl hy₁
      refine (congrArg (fun v ↦ RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv v)) hval).mpr
        (hlegs _ (isUpGrid_of_left (i₀.app (op a) κ) y hl) ?_)
      rw [hb]
      exact hinert)
  obtain ⟨C, hC, -⟩ := nonempty_cell_of_part Φ hD (i₀ ≫ liftTime ρ)
    (fun D ↦ SSet.coconeSpace_o.rlp_reindex _
      ((SSet.rightAnodyne.cancel_right_of_respectsIso i₀ (liftTime ρ)).2 hanod) D)
    h z hbd hright hz
  exact ⟨C, hC ▸ hzb⟩

/-- **Cells over the collage and the interval.** Over a simplex starting at discs a stage has a
cell whose apex lies over the pointed sets and which takes the values of the maps when the discs
sit at one time. -/
theorem exists_timedCell (hn : 1 ≤ n) (hΦ : IsTimedStage Φs Φ)
    (hlegs : ∀ e : (upCollage.{u} n) _⦋1⦌,
      IsUpGrid.{u} n ((upCollage.{u} n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) →
      SegalGamma.IsInert
        ((collageBase n).app _ e.down : ComposableArrows SegalGammaᵒᵖ 1).hom.unop →
      RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv ((Φs 0).app (op ⦋1⦌) e)))
    (hends : ∀ t, Φs t ≫ RelativeNerve.reversedBase S.diagram =
      SSet.uliftFunctor.{u, 0}.map (collageBase n))
    (hρ : ¬ IsTimedGrid.{u} n (RelativeExtension.firstVertex ρ)) :
    ∃ C : Cell Φ ρ,
      (RelativeNerve.reversedBase S.diagram).app _ C.apex =
          ⟨(collageBase n).app (op ⦋k⦌) ρ.1.down⟩ ∧
        ∀ {t : Fin 2}, AtTime t ρ → C.apex = (Φs t).app (op ⦋k⦌) ρ.1 ∧
          ∀ {a : SimplexCategory} (κ : (overSimplex (IsTimedGrid.{u} n) ρ : SSet.{u}).obj (op a)),
            C.fill.app (op a) κ = (Φs t).app (op (joinObj k a)) κ.1.1 := by
  have hzero : ¬ IsTimedGrid.{u} n
      ((timedCollage.{u} n).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (0 : Fin (k + 1))).op ρ) := hρ
  by_cases ht : ∃ t, AtTime t ρ
  · obtain ⟨t, ht⟩ := ht
    obtain ⟨C, hC, hC'⟩ := exists_constCell ρ hΦ ht
    refine ⟨C, ?_, fun {t'} ht' ↦ ?_⟩
    · rw [hC]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hends t) (op ⦋k⦌)) ρ.1
    · obtain rfl : t = t' := (ht 0 hzero).symm.trans (ht' 0 hzero)
      exact ⟨hC, hC'⟩
  · push Not at ht
    suffices h : ∃ C : Cell Φ ρ, (RelativeNerve.reversedBase S.diagram).app _ C.apex =
        ⟨(collageBase n).app (op ⦋k⦌) ρ.1.down⟩ from
      h.elim fun C hC ↦ ⟨C, hC, fun {t} h' ↦ absurd h' (ht t)⟩
    by_cases hD : ∀ j, (timedCollage.{u} n).map (collapseAt j).op ρ ≠ ρ
    · exact exists_mixedCell ρ hn hΦ hlegs hρ (timeAt_zero_of_not_atTime ρ (ht 1)) hD
    · push Not at hD
      obtain ⟨j, hj⟩ := hD
      obtain ⟨C⟩ := nonempty_cell_of_degenerate Φ hj
      refine ⟨C, ?_⟩
      rw [C.apex_fixed hj]
      refine (hΦ.base_missValue _ (short_top ρ) _
        (missed_of_notSurjective (collapseAt_ne_succ j))).trans ?_
      exact congrArg (fun v : (timedCollage.{u} n) _⦋k⦌ ↦
        (⟨(collageBase n).app (op ⦋k⦌) v.1.down⟩ :
          (SSet.uliftFunctor.{u, 0}.obj (nerve SegalGammaᵒᵖ)) _⦋k⦌)) hj

end Canon.PartialGrid
