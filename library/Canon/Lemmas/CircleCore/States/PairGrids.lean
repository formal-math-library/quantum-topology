/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.PairParts
import Canon.Lemmas.CircleCore.States.PairUnits
import Canon.Lemmas.CircleCore.States.RowParts
import Canon.Lemmas.CircleCore.States.TripleLines

/-!
# The columns of a sheet with lines and a middle level

A sheet over a surface in two colours may have lines and a middle level between the colours. A
column of it may contain the surface of one colour alone. The product of the state in this column
with the unit is then the change from one sheet to another.

## Main results

* `AdditionalLemmas.CircleCore.RowStates.isRightUnitAt_column`: a column with the surface on the left.
* `AdditionalLemmas.CircleCore.RowStates.isLeftUnitAt_column`: a column with the surface on the right.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion Set
open SegalGamma (ofFun)
open SimplexCategory (δ σ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} (h : IsAdapted f x) {a b l : ℕ} {D : NUpleSimplicialSpace.{0} 1}

section Single

variable {Z : Stack b} {Y : Colouring Z 1} {s : ⦋a⦌ ⟶ ⦋1⦌}
  (hs : s.toOrderHom 0 = 0 ∧ s.toOrderHom (Fin.last _) = 1) {P : Y.Ground}
  {N : (Discs.Bord 1 b).Obj} (hN : Y.bordism 0 = N)

/-- The label of a state on a single surface, as one of the family. -/
theorem RowStates.label_single (u : Fin (l + 1) → (Z.over (Y.site (fun _ => s) P)).space.carrier)
    (p : D ⟶ (Functor.const _).obj Δ[l]) (q : D ⟶ Fill f N) :
    (single h hs hN u p q).label h.target.point h.sheets =
      cylinderLift p q ≫ (Y.lineLabels h hs hN P).map u := by
  have h' {j} (T : (Functor.const _).obj Δ[l] ⟶ (grids R).obj j) :=
    (cylinderLift_parameter_assoc p q T).symm
  refine labelledWells.hom_ext ?_ (h' (cellMap f (Stack.cell Y.isInside_iUnion u).floor))
    (h' (cellMap f (Stack.cell Y.isInside_iUnion u).sheet))
  exact congrArg (· ≫ (grids R).map (mergeHom 1 ×ₘ 𝟙 (op ⦋a⦌) ×ₘ 𝟙 (op ⦋b + 1⦌)))
    (comp_single h hs hN u (cylinderParameter _ l) _ u p _ (cylinderLift_point p q)).symm

end Single

/-- Two changes of the colours of a state. -/
theorem objMap_fold_of_comp {m m' m'' : ℕ} {z : (Discs.Bord m b).Obj} {z' : (Discs.Bord m' b).Obj}
    {z'' : (Discs.Bord m'' b).Obj} {γ : @Quiver.Hom SegalGamma _ m m'}
    {γ' : @Quiver.Hom SegalGamma _ m' m''} {γ'' : @Quiver.Hom SegalGamma _ m m''}
    (hγ : γ ≫ γ' = γ'') (hz : objMap (gridsMap γ (𝟙 _) (𝟙 _)) z = z')
    (hz' : objMap (gridsMap γ' (𝟙 _) (𝟙 _)) z' = z'')
    (hz'' : objMap (gridsMap γ'' (𝟙 _) (𝟙 _)) z = z'') {T : (Fill f z).Obj} {T'' : (Fill f z'').Obj}
    (hT : objMap (Fill.fold f γ'' hz'') T = T'') :
    objMap (Fill.fold f γ' hz') (objMap (Fill.fold f γ hz) T) = T'' := by
  subst hγ
  have e : Fill.fold f γ hz ≫ Fill.fold f γ' hz' = Fill.fold f (γ ≫ γ') hz'' := by
    refine (cancel_mono (fillingsι _)).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fillingsMap_ι _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (fillingsMap_ι _ _ _ _)).trans
        ((comp_map_comp_map _ _ _ ?_).trans (fillingsMap_ι _ _ _ _).symm))))
    exact Prod.ext rfl (Prod.ext (Category.comp_id _) (Category.comp_id _))
  exact (congrArg (fun t => objMap t T) e).trans hT

/-- Colours that are left out have no points. -/
theorem Colouring.IsFold.part_eq_empty {m m' : ℕ} {Z Z' : Stack b} {Y : Colouring Z m}
    {Y' : Colouring Z' m'} {γ : Fin m → Fin (m' + 1)} (hY : Y.IsFold Y' γ) {j : Fin m'}
    (hj : ∀ β, γ β ≠ j.succ) : Y'.part j = ∅ :=
  (hY.part j).trans (iUnion_eq_empty.2 fun β => iUnion_eq_empty.2 fun hβ => absurd hβ (hj β))

/-- The colours of a part of the colours. -/
theorem Colouring.IsFold.fold_bordism {m m' m'' : ℕ} {Z Z' : Stack b} {Y : Colouring Z m}
    {Y' : Colouring Z' m'} {N : (Discs.Bord m b).Obj} {N' : (Discs.Bord m'' b).Obj}
    {γ : Fin m → Fin (m' + 1)} {γ' : Fin m' → Fin (m'' + 1)} {γ'' : Fin m → Fin (m'' + 1)}
    (hY : Y.IsFold Y' γ) (hN : Y.bordism 0 = N)
    (hγ : ∀ β, (Fin.cases 0 γ' (γ β) : Fin (m'' + 1)) = γ'' β)
    (h : objMap (gridsMap (ofFun γ'') (𝟙 _) (𝟙 _)) N = N') :
    objMap (gridsMap (ofFun γ') (𝟙 _) (𝟙 _)) (Y'.bordism 0) = N' :=
  (congrArg (objMap (gridsMap (ofFun γ') (𝟙 _) (𝟙 _))) (hY.bordism_eq hN)).symm.trans
    ((objMap_fold_fold hγ N).trans h)

/-- Colours that keep their names. -/
theorem Colouring.isFold_succ {m : ℕ} {Z : Stack b} (Y : Colouring Z m) : Y.IsFold Y Fin.succ where
  c_eq := rfl
  part j := by simp
  graph j q t _ := by simp

/-- Some of the colours, with their ground. -/
theorem Chart.exists_isFold {m m' : ℕ} {N : (Discs.Bord m b).Obj} (c : Chart N)
    (γ : Fin m → Fin (m' + 1)) {s : Set (ℝ × ℝ)} (hs : ∀ β, γ β ≠ 0 → c.colouring.part β ⊆ s) :
    ∃ (Z : Stack b) (Y : Colouring Z m') (P : Y.Ground), c.colouring.IsFold Y γ ∧
      P.1 ⊆ c.ground.1 ∧ P.1 ⊆ s := by
  obtain ⟨Z, Y, hY⟩ := c.colouring.exists_colouring_isFold γ
  refine ⟨Z, Y, ⟨c.ground.1 ∩ s, subset_inter (hY.iUnion_subset.trans c.ground.2.1)
    (iUnion_subset fun j => ?_), inter_subset_left.trans c.ground.2.2⟩, hY, inter_subset_left,
    inter_subset_right⟩
  rw [hY.part]
  exact iUnion₂_subset fun β hβ => hs β (hβ ▸ Fin.succ_ne_zero j)

/-- The bordism of a single colour. -/
theorem Chart.bordism_single {m : ℕ} {N : (Discs.Bord m b).Obj} {N₁ : (Discs.Bord 1 b).Obj}
    (c : Chart N) {β : Fin m} {γ : Fin m → Fin 2} (hγ : ∀ β', γ β' = 1 ↔ β' = β)
    (hN : objMap (gridsMap (ofFun γ) (𝟙 _) (𝟙 _)) N = N₁) :
    (c.colouring.single β).bordism 0 = N₁ :=
  ((c.colouring.isFold_single hγ).bordism_eq c.bordism_eq).symm.trans hN

section Grounds

variable {Z : Stack b} (Y : Colouring Z 2) {s : Fin 2 → (⦋a⦌ ⟶ ⦋1⦌)} {G : Y.Ground}
  {S : Middle (Y.site s G)} (hS : Y.IsSplit S)

/-- The ground below the surface on the left. -/
def Colouring.leftGround (G : Y.Ground) : (Y.single 0).Ground :=
  ⟨G.1, (iUnion_const (ι := Fin 1) (Y.part 0)).subset.trans
    ((subset_iUnion Y.part 0).trans G.2.1), G.2.2⟩

variable {Y} in
/-- The ground below the surface on the right. -/
def Colouring.IsSplit.rightGround : (Y.single 1).Ground :=
  ⟨G.1 ∩ {q | S.hi ≤ q.1}, (iUnion_const (ι := Fin 1) (Y.part 1)).subset.trans fun q hq =>
    ⟨G.2.1 (mem_iUnion.2 ⟨1, hq⟩), hS.right q hq⟩, inter_subset_left.trans G.2.2⟩

end Grounds

section Both

variable {Z Z' Z₁ : Stack b} {Y : Colouring Z 2} {Y' : Colouring Z' 2} {s : Fin 2 → (⦋a⦌ ⟶ ⦋1⦌)}
  {G : Y.Ground} {S : Middle (Y.site s G)} {γ : Fin 2 → Fin 3} {φ : ⦋1⦌ ⟶ ⦋a⦌}
  (hS : Y.IsSplit S) (hY : Y.IsFold Y' γ)
  (hφ : ∀ β, γ β = if φ ≫ s β = 𝟙 _ then β.succ else 0) {P : Y'.Ground} (hP : P.1 ⊆ G.1)
  {N : (Discs.Bord 2 b).Obj} (hN : Y'.bordism 0 = N) {N₁ : (Discs.Bord 1 b).Obj}
  (v : (Z.pair S).space.carrier)

/-- **The column of the sheet over both colours** is the sheet over both colours of the column. -/
theorem bothSheet_column {Y₁ : Colouring Z₁ 1} {γ₁ : Fin 2 → Fin 2} (hY₁ : Y.IsFold Y₁ γ₁)
    (hφ₁ : ∀ β, γ₁ β = if φ ≫ s β = 𝟙 _ then 1 else 0) {P₁ : Y₁.Ground} (hP₁ : P₁.1 ⊆ G.1)
    (hN₁ : objMap (gridsMap (ofFun ![1, 1]) (𝟙 _) (𝟙 _)) N = N₁) :
    ((hS.column hY hφ P hN).bothSheet ((hS.isPart_column hY hφ P hP).isPart_pair.map v) hN₁).1 =
      (hY₁.column hP₁ hφ₁ ((S.isPart_over Y.isInside_iUnion).map v)).1 := by
  refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
  · fin_cases i <;> rfl
  have hi := (hS.column hY hφ P hN).isSplit
  have A := (hS.isPart_column hY hφ P hP).isPart_pair
  have A' := (hS.column hY hφ P hN).middle.isPart_over Y'.isInside_iUnion
  have B := S.isPart_over Y.isInside_iUnion
  have B' := (hY₁.isPart φ (eq_comp_of_eq_succ hφ₁) (eq_one_or_eq_zero_of_eq_zero hφ₁) G P₁
    hP₁).isPart_over
  have hp : (⋃ j, Y'.part j) = ⋃ j, Y₁.part j := by
    have h {n : ℕ} {i : Fin (n + 1)} {β : Fin 2} (j : Fin n)
        (h : (if φ ≫ s β = 𝟙 _ then i else 0) = j.succ) : φ ≫ s β = 𝟙 _ :=
      by_contra fun e => Fin.succ_ne_zero j ((if_neg e).symm.trans h).symm
    ext q
    simp only [mem_iUnion, hY.part, hY₁.part, hφ, hφ₁, exists_prop]
    constructor
    · rintro ⟨j, β, hβ, hq⟩
      exact ⟨0, β, if_pos (h j hβ), hq⟩
    · rintro ⟨j, β, hβ, hq⟩
      exact ⟨β, β, if_pos (h j hβ), hq⟩
  by_cases hq : q ∈ ⋃ j, Y'.part j
  · have h₁ : q ∈ (Y.site s G).pit := hY.iUnion_subset hq
    exact ((A'.map_of_mem _ hq).trans (A.map_of_mem v hq)).trans
      ((B'.map_of_mem _ (hp.subset hq)).trans (B.map_of_mem v h₁)).symm
  · exact ((A'.map_of_notMem _ hq).trans (A.plain_map v q)).trans ((B'.map_of_notMem (B.map v)
      fun h => hq (hp.superset h)).trans (B.plain_map v q)).symm

end Both

namespace RowStates

variable {N : (Discs.Bord 2 b).Obj} {c : Chart N} {s : Fin 2 → (⦋a⦌ ⟶ ⦋1⦌)}
  {S : Middle (c.colouring.site s c.ground)} (hS : c.colouring.IsSplit S)
  {v : (c.stack.pair S).space.carrier} {q : D ⟶ Fill f N}
  (X : RowStates f (fun _ : Fin 1 => (S.isPart_over c.colouring.isInside_iUnion).map v)
    (toPoint D) q) {N₁ N₂ : (Discs.Bord 1 b).Obj} {T : (Fill f N).Obj} {T₁ : (Fill f N₁).Obj}
  {T₂ : (Fill f N₂).Obj} {w : D.Obj} (hw : objMap q w = T) {t : ((labelledPairs b).space x ⦋a⦌).Obj}
  (ht : objMap (X.pairLabel hS h.target.point h.sheets) w = t)

include hw ht

section Sides

variable (hN₁ : objMap (gridsMap (ofFun ![1, 0]) (𝟙 _) (𝟙 _)) N = N₁)
  (hN₂ : objMap (gridsMap (ofFun ![0, 1]) (𝟙 _) (𝟙 _)) N = N₂)

/-- The family on the left at a state. -/
theorem objMap_left (hT₁ : objMap (Fill.fold f _ hN₁) T = T₁)
    (hs : (s 0).toOrderHom 0 = 0 ∧ (s 0).toOrderHom (Fin.last _) = 1)
    (hY : (c.colouring.single 0).bordism 0 = N₁) :
    objMap (((c.colouring.single 0).lineLabels h hs hY _).obj
      (leftSheet hS v (c.colouring.leftGround c.ground) subset_rfl)) T₁ =
        objMap labelledPairs.left t := by
  subst hw hT₁ ht
  exact (congrArg (fun t => objMap t w) ((X.pairLabel_left hS h hs subset_rfl hY hN₁).trans
    ((label_single h hs hY _ _ _).trans (SimplexFamily.cylinderLift_comp_map _ _ _)))).symm

/-- The family on the right at a state. -/
theorem objMap_right (hT₂ : objMap (Fill.fold f _ hN₂) T = T₂)
    (hs : (s 1).toOrderHom 0 = 0 ∧ (s 1).toOrderHom (Fin.last _) = 1)
    (hY : (c.colouring.single 1).bordism 0 = N₂) :
    objMap (((c.colouring.single 1).lineLabels h hs hY _).obj
      (rightSheet hS v hS.rightGround subset_rfl)) T₂ = objMap labelledPairs.right t := by
  subst hw hT₂ ht
  exact (congrArg (fun t => objMap t w) ((X.pairLabel_right hS h hs subset_rfl hY hN₂).trans
    ((label_single h hs hY _ _ _).trans (SimplexFamily.cylinderLift_comp_map _ _ _)))).symm

end Sides

/-- The columns at a state. -/
theorem objMap_restrict {Z' : Stack b} {Y' : Colouring Z' 2} {N' : (Discs.Bord 2 b).Obj}
    {γ : Fin 2 → Fin 3} {φ : ⦋1⦌ ⟶ ⦋a⦌} (hY : c.colouring.IsFold Y' γ)
    (hφ : ∀ β, γ β = if φ ≫ s β = 𝟙 _ then β.succ else 0) {P : Y'.Ground} (hP : P.1 ⊆ c.ground.1)
    (hN' : Y'.bordism 0 = N') (hN : objMap (gridsMap (ofFun γ) (𝟙 _) (𝟙 _)) N = N')
    {T' : (Fill f N').Obj} (hT : objMap (Fill.fold f (ofFun γ) hN) T = T') :
    objMap ((hS.column hY hφ P hN').label h ((hS.isPart_column hY hφ P hP).isPart_pair.map v)) T' =
      objMap (ColumnSystem.restrict φ) t := by
  subst hw hT ht
  exact (congrArg (fun t => objMap t w) ((X.pairLabel_restrict hS h.target.point h.sheets hY hφ hP
    hN' hN h.clusters (by norm_num)).trans (SimplexFamily.cylinderLift_comp_map _ _ _))).symm

/-- The part between two lines with all surfaces between them. -/
theorem objMap_column {φ : ⦋1⦌ ⟶ ⦋a⦌} (hφ : ∀ β, β.succ = if φ ≫ s β = 𝟙 _ then β.succ else 0) :
    objMap ((hS.column c.colouring.isFold_succ hφ c.ground c.bordism_eq).label h
      ((hS.isPart_column c.colouring.isFold_succ hφ c.ground subset_rfl).isPart_pair.map v)) T =
        objMap (ColumnSystem.restrict φ) t := by
  have n := (c.colouring.isFold_succ.bordism_eq c.bordism_eq).trans c.bordism_eq
  refine X.objMap_restrict h hS hw ht c.colouring.isFold_succ hφ subset_rfl c.bordism_eq n ?_
  rw [fold_eq_id (SegalGamma.hom_ext (by decide))]
  rfl

omit hw in
/-- Both families together at a state. -/
theorem objMap_both {L : ((labelledWells b).space x ⦋a⦌).Obj}
    (hL : objMap (X.label h.target.point h.sheets) w = L) : objMap labelledPairs.both t = L := by
  subst ht hL
  exact congrArg (fun t => objMap t w) (X.pairLabel_both hS h.target.point h.sheets)

variable {B : Type*} [Category* B] [MonoidalCategory B] {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  {e : 𝟙_ B ≅ F.obj (hoCat.mk (strictGrids.unit x ⦋1⦌ ⦋1⦌))}
  {τ : (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (0 : Fin 3))) ⋙ F).prod'
    (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (2 : Fin 3))) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (1 : Fin 3))) ⋙ F}
  {φ : ⦋1⦌ ⟶ ⦋a⦌} {t' : ((labelledPairs b).space x ⦋1⦌).Obj}
  (ht' : objMap (ColumnSystem.restrict φ) t = t')

include ht'

/-- **A column with the surface on the left alone.** -/
theorem isRightUnitAt_column (hτ : IsRightUnit τ (strictGrids.map (𝟙 _) (σ 0)) e.hom)
    {hN₁ : objMap (gridsMap (ofFun ![1, 0]) (𝟙 _) (𝟙 _)) N = N₁}
    (hT₁ : objMap (Fill.fold f _ hN₁) T = T₁)
    (hs : (s 1).toOrderHom 0 = 0 ∧ (s 1).toOrderHom (Fin.last _) = 1)
    (hφ₀ : φ ≫ s 0 = 𝟙 _) (hφ₁ : φ ≫ s 1 ≠ 𝟙 _) {γ : Fin 2 → Fin 2}
    {hγ : objMap (gridsMap (ofFun γ) (𝟙 _) (𝟙 _)) N = N₁}
    (hφ : ∀ β, γ β = if φ ≫ s β = 𝟙 _ then 1 else 0) {c₁ : SheetOver N₁}
    (hc₁ : c₁.2.1 = (Colouring.lineColumn hφ₀
      (leftSheet hS v (c.colouring.leftGround c.ground) subset_rfl)).1) :
    SheetOver.IsRightUnitAt h (columnProduct h.target τ b) (sheetUnit h.target e b).hom t' c₁
      (Chart.over hγ hφ ((S.isPart_over c.colouring.isInside_iUnion).map v)) T₁ := by
  obtain ⟨Z', Y', P, hY, hP, -⟩ := c.exists_isFold (m' := 2) ![1, 0] (s := univ)
    fun _ _ => subset_univ _
  have hφ' : ∀ β, (![1, 0] : Fin 2 → Fin 3) β = if φ ≫ s β = 𝟙 _ then β.succ else 0 :=
    Fin.forall_fin_two.2 ⟨(if_pos hφ₀).symm, (if_neg hφ₁).symm⟩
  have n := hY.bordism_eq c.bordism_eq
  have g := hY.fold_bordism c.bordism_eq (γ' := ![1, 0]) (γ'' := ![1, 0]) (by decide) hN₁
  have g' := hY.fold_bordism c.bordism_eq (γ' := ![1, 1]) (γ'' := ![1, 0]) (by decide) hN₁
  have r := (c.colouring.isFold_single (β := 1) (γ := ![0, 1]) (by decide)).bordism_eq c.bordism_eq
  have k : objMap labelledPairs.right t' = labelledWells.plainObj x ⦋1⦌ b := by
    rw [← ht', objMap_objMap_eq (labelledPairs.restrict_comp_right φ) t]
    exact (congrArg (objMap (ColumnSystem.restrict φ)) (X.objMap_right h hS hw ht r rfl hs
      rfl)).symm.trans (objMap_lineLabels_eq_plain h hφ₁ _ _)
  exact ((hS.column hY hφ' P rfl).isRightUnitAt h _ _ g' (hY.part_eq_empty (by decide))
    (objMap_fillingsι_fold (SegalGamma.hom_ext (by decide)) n T) g hτ
    (objMap_fold_of_comp (SegalGamma.hom_ext (by decide)) n g hN₁ hT₁)
    ((X.objMap_restrict h hS hw ht hY hφ' hP rfl n rfl).trans ht') k).congr
      (hc₁.trans (leftSheet_column hS hY hφ' hP rfl v g hφ₀ subset_rfl).symm)
      (bothSheet_column hS hY hφ' hP rfl v (c.isFold_fold hγ) hφ (P₁ := (c.fold hγ).ground)
        subset_rfl g').symm

/-- **A column with the surface on the right alone.** -/
theorem isLeftUnitAt_column (hτ : IsLeftUnit τ (strictGrids.map (𝟙 _) (σ 1)) e.hom)
    {hN₂ : objMap (gridsMap (ofFun ![0, 1]) (𝟙 _) (𝟙 _)) N = N₂}
    (hT₂ : objMap (Fill.fold f _ hN₂) T = T₂)
    (hs : (s 0).toOrderHom 0 = 0 ∧ (s 0).toOrderHom (Fin.last _) = 1)
    (hφ₀ : φ ≫ s 0 ≠ 𝟙 _) (hφ₁ : φ ≫ s 1 = 𝟙 _) {γ : Fin 2 → Fin 2}
    {hγ : objMap (gridsMap (ofFun γ) (𝟙 _) (𝟙 _)) N = N₂}
    (hφ : ∀ β, γ β = if φ ≫ s β = 𝟙 _ then 1 else 0) {c₂ : SheetOver N₂}
    (hc₂ : c₂.2.1 = (Colouring.lineColumn hφ₁
      (rightSheet hS v hS.rightGround subset_rfl)).1) :
    SheetOver.IsLeftUnitAt h (columnProduct h.target τ b) (sheetUnit h.target e b).hom t' c₂
      (Chart.over hγ hφ ((S.isPart_over c.colouring.isInside_iUnion).map v)) T₂ := by
  obtain ⟨Z', Y', P, hY, hP, hP'⟩ := c.exists_isFold (m' := 2) ![0, 2] (s := {q | S.hi ≤ q.1})
    fun β hβ => by
      fin_cases β
      exacts [absurd rfl hβ, hS.right]
  have hφ' : ∀ β, (![0, 2] : Fin 2 → Fin 3) β = if φ ≫ s β = 𝟙 _ then β.succ else 0 :=
    Fin.forall_fin_two.2 ⟨(if_neg hφ₀).symm, (if_pos hφ₁).symm⟩
  have n := hY.bordism_eq c.bordism_eq
  have g := hY.fold_bordism c.bordism_eq (γ' := ![0, 1]) (γ'' := ![0, 1]) (by decide) hN₂
  have g' := hY.fold_bordism c.bordism_eq (γ' := ![1, 1]) (γ'' := ![0, 1]) (by decide) hN₂
  have l := (c.colouring.isFold_single (β := 0) (γ := ![1, 0]) (by decide)).bordism_eq c.bordism_eq
  have k : objMap labelledPairs.left t' = labelledWells.plainObj x ⦋1⦌ b := by
    rw [← ht', objMap_objMap_eq (labelledPairs.restrict_comp_left φ) t]
    exact (congrArg (objMap (ColumnSystem.restrict φ)) (X.objMap_left h hS hw ht l rfl hs
      rfl)).symm.trans (objMap_lineLabels_eq_plain h hφ₀ _ _)
  exact ((hS.column hY hφ' P rfl).isLeftUnitAt h _ _ g' (hY.part_eq_empty (by decide)) hP'
    (objMap_fillingsι_fold (SegalGamma.hom_ext (by decide)) n T) g hτ
    (objMap_fold_of_comp (SegalGamma.hom_ext (by decide)) n g hN₂ hT₂)
    ((X.objMap_restrict h hS hw ht hY hφ' hP rfl n rfl).trans ht') k).congr
      (hc₂.trans (rightSheet_column hS hY hφ' hP rfl v g hφ₁ subset_rfl).symm)
      (bothSheet_column hS hY hφ' hP rfl v (c.isFold_fold hγ) hφ (P₁ := (c.fold hγ).ground)
        subset_rfl g').symm

end RowStates

end AdditionalLemmas.CircleCore

end
