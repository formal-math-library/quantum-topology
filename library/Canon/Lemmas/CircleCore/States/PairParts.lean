/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.ColumnProducts
import Canon.Lemmas.CircleCore.States.PairRows

/-!
# Columns of sheets with a middle level

Between two of its lines a sheet with a middle level is a sheet over those colours that lie there.
So the columns of its label are labels of states in these colours.

## Main definitions and results

* `AdditionalLemmas.CircleCore.Colouring.IsSplit.column`: the sheets over the colours between two lines.
* `AdditionalLemmas.CircleCore.RowStates.pairLabel_restrict`: the columns of a label.
* `AdditionalLemmas.CircleCore.leftSheet_column`, `AdditionalLemmas.CircleCore.rightSheet_column`: the sheets
  over the single colours.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion Set
open SegalGamma (ofFun)
open SimplexCategory (δ σ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {D : NUpleSimplicialSpace.{0} 1} {a b l : ℕ}

namespace Pits

variable {k k' : Fin 3 → ℕ} {G : Pits k} {G' : Pits k'} {g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)}
  (hG : G.IsPart g G') (c : G.space.carrier) {q : ℝ × ℝ}

/-- Over its pits a part of a sheet has the same height. -/
theorem IsPart.map_of_mem (hq : q ∈ G'.pit) : (hG.map c).1.2 q = c.1.2 q :=
  flatten_of_notMem fun e => e.2 hq

/-- Outside its pits a part of a sheet is plain. -/
theorem IsPart.map_of_notMem (hq : q ∉ G'.pit) : (hG.map c).1.2 q = G.plain c.1.2 q := by
  by_cases h : q ∈ G.pit
  · exact flatten_of_mem ⟨h, hq⟩
  · exact (flatten_of_notMem fun e => h e.1).trans ((IsSurface.sheet_eq c.2).2.2.2.1 q h)

end Pits

/-- The labels of the sheets over a surface, for a state that depends on a parameter. -/
theorem PairChart.cylinderLift_labels {s : (Discs.Bord 2 b).Obj} (i : PairChart s)
    (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (hf : IsConstantOnSheets f x) {M : ℕ}
    (hc : IsConstantOnClusters f M) (hM : 2 ≤ M) (q : D ⟶ Fill f s) (v : Fin (l + 1) → i.Sheets)
    {p : D ⟶ (Functor.const _).obj Δ[l]} {t : PairStates x 1 b (p ≫ cellMap f (i.cell v).base)}
    (ht : q ≫ fillingsι _ = t.cell) :
    cylinderLift p q ≫ (i.labels h₀ hf hc hM).map v = (i.cell v).label hf p t := by
  have h {j} (T : (Functor.const _).obj Δ[l] ⟶ (grids R).obj j) :=
    cylinderLift_parameter_assoc p q T
  exact labelledPairs.hom_ext ((cylinderLift_point_assoc p q _).trans ht)
    (h (cellMap f (i.cell v).floor)) (h (cellMap f (i.cell v).lower))
    (h (cellMap f (i.cell v).sheet)) (h (cellMap f (i.cell v).rim)) (h (cellMap f (i.cell v).side))

variable {Z Z' : Stack b} {Y : Colouring Z 2} {Y' : Colouring Z' 2} {s : Fin 2 → (⦋a⦌ ⟶ ⦋1⦌)}
  {G : Y.Ground} {S : Middle (Y.site s G)} {γ : Fin 2 → Fin 3} {φ : ⦋1⦌ ⟶ ⦋a⦌}

namespace Colouring.IsSplit

variable (hS : Y.IsSplit S) (hY : Y.IsFold Y' γ)
  (hφ : ∀ β, γ β = if φ ≫ s β = 𝟙 _ then β.succ else 0) (P : Y'.Ground)

include hY hφ in
omit hS in
theorem part_subset (j : Fin 2) : Y'.part j ⊆ Y.part j := fun q hq => by
  obtain ⟨β, hβ, hq⟩ := mem_iUnion₂.1 (hY.part j ▸ hq)
  rw [hφ] at hβ
  split_ifs at hβ with h
  · exact Fin.succ_injective _ hβ ▸ hq
  · exact absurd hβ.symm (Fin.succ_ne_zero j)

/-- The middle level of the part of a sheet between two lines. -/
def columnMiddle : Middle (Y'.site (fun _ => 𝟙 ⦋1⦌) P) where
  lo := S.lo
  mid := S.mid
  hi := S.hi
  lo_lt := S.lo_lt
  lt_hi := S.lt_hi
  split q hq := S.split q (hY.iUnion_subset hq)
  below := S.below
  above := S.above
  rim := S.rim ∩ {_q | γ 0 = 1}
  isOpen_rim := S.isOpen_rim.inter isOpen_const
  rim_subset q hq := by
    have h := S.rim_subset hq.1
    have h' : q ∈ Y.part 0 := hS.leftSite_pit.subset ⟨h.1, (show q.1 < S.lo from h.2).le⟩
    exact ⟨mem_iUnion.2 ⟨0, hY.part 0 ▸ mem_iUnion₂.2 ⟨0, hq.2, h'⟩⟩, h.2⟩
  cover q hq := by
    refine (S.cover ⟨hY.iUnion_subset hq.1, hq.2⟩).imp_right fun h => ⟨h, ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq.1
    obtain ⟨β, hβ, hj⟩ := mem_iUnion₂.1 (hY.part j ▸ hj)
    obtain rfl := part_eq hj (hS.leftSite_pit.subset
      ⟨hY.iUnion_subset hq.1, (show q.1 < S.lo from hq.2).le⟩)
    change γ 0 = 1
    rw [hφ] at hβ ⊢
    split_ifs at hβ ⊢
    exacts [rfl, absurd hβ.symm (Fin.succ_ne_zero j)]
  nonempty := S.nonempty

include hY hφ in
omit hS in
theorem isPart_over_column (hP : P.1 ⊆ G.1) : Z.IsPart (Y.site s G) (columnMap φ (b + 1)) id Z'
    (Y'.site (fun _ => 𝟙 ⦋1⦌) P) :=
  hY.isPart φ (fun β j hj => by
    by_contra h'
    exact Fin.succ_ne_zero j (hj.symm.trans ((hφ β).trans (if_neg fun e => h' e.symm))))
    (fun β hβ => eq_one_or_eq_zero_of_ne_id fun e =>
      Fin.succ_ne_zero β (((if_pos e).symm.trans (hφ β).symm).trans hβ)) G P hP

/-- **The part of a sheet between two lines.** -/
theorem isPart_column (hP : P.1 ⊆ G.1) :
    Middle.IsPart Z S (columnMap φ (b + 2)) id Z' (hS.columnMiddle hY hφ P) :=
  have h := isPart_over_column hY hφ P hP
  { castSucc := fun _ => rfl
    middle := rfl
    last := rfl
    c_eq := h.c_eq
    agree := h.agree
    mem := fun q hq h' => ⟨hY.iUnion_subset hq, Y'.isInside_iUnion q h'⟩
    isClosed := h.isClosed
    le := h.le
    ground := h.ground
    left := h.left
    right := h.right
    mid_le := le_rfl
    le_hi := le_rfl
    below := subset_rfl
    mem_pit := fun _ hq _ _ => hY.iUnion_subset hq
    above := fun _ _ _ h => h
    rim := inter_subset_left }

/-- **The sheets over the colours between two lines**, as sheets with a middle level. -/
def column {N : (Discs.Bord 2 b).Obj} (hN : Y'.bordism 0 = N) : PairChart N where
  stack := Z'
  colouring := Y'
  bordism_eq := hN
  ground := P
  middle := hS.columnMiddle hY hφ P
  isSplit :=
    { left := fun q hq => hS.left q (part_subset hY hφ 0 hq)
      right := fun q hq => hS.right q (part_subset hY hφ 1 hq) }

end Colouring.IsSplit

namespace RowStates

variable (hS : Y.IsSplit S) {u : Fin (l + 1) → (Z.pair S).space.carrier}
  {p : D ⟶ (Functor.const _).obj Δ[l]} {N N' : (Discs.Bord 2 b).Obj} {q : D ⟶ Fill f N}
  (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (hf : IsConstantOnSheets f x)
  (X : RowStates f (fun r => (S.isPart_over Y.isInside_iUnion).map (u r)) p q)
  (hY : Y.IsFold Y' γ) (hφ : ∀ β, γ β = if φ ≫ s β = 𝟙 _ then β.succ else 0) {P : Y'.Ground}
  (hP : P.1 ⊆ G.1) (hN' : Y'.bordism 0 = N')
  (hN : objMap (gridsMap (ofFun γ) (𝟙 _) (𝟙 _)) N = N') {M : ℕ} (hc : IsConstantOnClusters f M)
  (hM : 2 ≤ M)

/-- **The columns of a label** of a sheet with a middle level. -/
theorem pairLabel_restrict : X.pairLabel hS h₀ hf ≫ ColumnSystem.restrict φ =
    cylinderLift p (q ≫ Fill.fold f (ofFun γ) hN) ≫ ((hS.column hY hφ P hN').labels h₀ hf hc hM).map
      fun r => (hS.isPart_column hY hφ P hP).isPart_pair.map (u r) := by
  have h := hS.isPart_column hY hφ P hP
  have hX := (Colouring.IsSplit.isPart_over_column hY hφ P hP).left_or_right
  let i := hS.column hY hφ P hN'
  let v (r : Fin (l + 1)) : i.Sheets := h.isPart_pair.map (u r)
  let t : PairStates x 1 b (p ≫ cellMap f (i.cell v).base) :=
    fillPairStates h₀ (q ≫ Fill.fold f (ofFun γ) hN) (by
      rw [PairChart.cell, i.isSplit.cellMap_base hc hM v, comp_constHom, i.bordism_eq])
  have hl := hS.isPiece_left
  have hr := hS.isPiece_right
  have hl' := i.isSplit.isPiece_left
  have hr' := i.isSplit.isPiece_right
  refine (PairCell.label_restrict hf φ (h.reindex_floor hl hr hl' hr' u hX ?_)
    (h.reindex_lower hl hr hl' hr' u hX ?_) (h.reindex_sheet hl hr hl' hr' u hX)
    (h.reindex_rim hl hr hl' hr' u hX ?_) (h.reindex_side hl hr hl' hr' u hX)
    (t' := t) ?_).trans (i.cylinderLift_labels h₀ hf hc hM _ v (t := t) rfl).symm
  · exact fun i => by fin_cases i <;> rfl
  · exact fun i => by fin_cases i <;> rfl
  · exact fun i => by fin_cases i <;> rfl
  have e : between s φ = ofFun γ := SegalGamma.hom_ext fun i => by
    induction i using Fin.cases with
    | zero => exact (between s φ).hom.map_point
    | succ i => exact (between_succ s φ i).trans (hφ i).symm
  refine (comp_map_comp_map X.cell _ _ (Prod.ext (Category.comp_id _)
    (Prod.ext (Category.id_comp _) (Category.comp_id _)))).trans
      ((IsRow.column X.isRow φ).trans ?_)
  rw [e]
  exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (fillingsMap_ι _ _ _ _)).symm.trans
    (Category.assoc _ _ _).symm)

end RowStates

section Sides

variable (hS : Y.IsSplit S) (hY : Y.IsFold Y' γ)
  (hφ : ∀ β, γ β = if φ ≫ s β = 𝟙 _ then β.succ else 0) {P : Y'.Ground} (hP : P.1 ⊆ G.1)
  {N : (Discs.Bord 2 b).Obj} (hN : Y'.bordism 0 = N) {N₁ : (Discs.Bord 1 b).Obj}
  (v : (Z.pair S).space.carrier)

/-- **The column of the sheet over the first colour** is the sheet over the first colour of the
column. -/
theorem leftSheet_column (hN₁ : objMap (gridsMap (ofFun ![1, 0]) (𝟙 _) (𝟙 _)) N = N₁)
    (h₀ : φ ≫ s 0 = 𝟙 _) {P₁ : (Y.single 0).Ground} (hP₁ : P₁.1 ⊆ G.1) :
    ((hS.column hY hφ P hN).leftSheet ((hS.isPart_column hY hφ P hP).isPart_pair.map v) hN₁).1 =
      (Colouring.lineColumn h₀ (RowStates.leftSheet hS v P₁ hP₁)).1 := by
  refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
  · fin_cases i <;> rfl
  have hi := (hS.column hY hφ P hN).isSplit
  have A := (hS.isPart_column hY hφ P hP).isPart_pair
  have A' := ((hS.column hY hφ P hN).middle.isPart_left hi.isPiece_left).isPart_pair
  have A'' := (hS.column hY hφ P hN).middle.leftMiddle.isPart_over hi.isPiece_left.isInside
  have B := (S.isPart_left hS.isPiece_left).isPart_pair
  have B' := S.leftMiddle.isPart_over hS.isPiece_left.isInside
  have B'' := ((Y.single 0).isFold_self.isPart (s := fun _ => s 0) (s' := fun _ => 𝟙 ⦋1⦌) φ
    (fun _ _ _ => h₀.symm) (fun _ e => absurd e one_ne_zero) P₁ P₁ subset_rfl).isPart_over
  have hp : Y'.part 0 = Y.part 0 := by
    refine (Colouring.IsSplit.part_subset hY hφ 0).antisymm fun q hq => ?_
    exact hY.part 0 ▸ mem_iUnion₂.2 ⟨0, (hφ 0).trans (if_pos h₀), hq⟩
  by_cases hq : q ∈ Y.part 0
  · have h₁ : q ∈ (Y'.site (fun _ => 𝟙 ⦋1⦌) P).pit := mem_iUnion.2 ⟨0, hp ▸ hq⟩
    have h₂ : q ∈ (hS.column hY hφ P hN).middle.leftSite.pit := hi.leftSite_pit ▸ hp ▸ hq
    have h₃ : q ∈ S.leftSite.pit := hS.leftSite_pit ▸ hq
    have h₄ : q ∈ ((Y.single 0).site (fun _ => 𝟙 ⦋1⦌) P₁).pit := mem_iUnion.2 ⟨0, hq⟩
    exact ((A''.map_of_mem _ h₂).trans ((A'.map_of_mem _ h₂).trans (A.map_of_mem v h₁))).trans
      ((B''.map_of_mem _ h₄).trans ((B'.map_of_mem _ h₃).trans (B.map_of_mem v h₃))).symm
  · have h₂ : q ∉ (hS.column hY hφ P hN).middle.leftSite.pit := hi.leftSite_pit ▸ hp ▸ hq
    have h₄ : q ∉ ((Y.single 0).site (fun _ => 𝟙 ⦋1⦌) P₁).pit := fun e =>
      hq ((iUnion_const (ι := Fin 1) _).subset e)
    exact ((A''.map_of_notMem _ h₂).trans ((A'.plain_map _ q).trans (A.plain_map v q))).trans
      ((B''.map_of_notMem (RowStates.leftSheet hS v P₁ hP₁) h₄).trans
        ((B'.plain_map _ q).trans (B.plain_map v q))).symm

/-- **The column of the sheet over the second colour** is the sheet over the second colour of the
column. -/
theorem rightSheet_column (hN₁ : objMap (gridsMap (ofFun ![0, 1]) (𝟙 _) (𝟙 _)) N = N₁)
    (h₁ : φ ≫ s 1 = 𝟙 _) {P₁ : (Y.single 1).Ground} (hP₁ : P₁.1 ⊆ G.1 ∩ {q | S.hi ≤ q.1}) :
    ((hS.column hY hφ P hN).rightSheet ((hS.isPart_column hY hφ P hP).isPart_pair.map v) hN₁).1 =
      (Colouring.lineColumn h₁ (RowStates.rightSheet hS v P₁ hP₁)).1 := by
  refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
  · fin_cases i <;> rfl
  have hi := (hS.column hY hφ P hN).isSplit
  have A := (hS.isPart_column hY hφ P hP).isPart_pair
  have A' := (hS.column hY hφ P hN).middle.isPart_right hi.isPiece_right
  have B := S.isPart_right hS.isPiece_right
  have B' := ((Y.single 1).isFold_self.isPart (s := fun _ => s 1) (s' := fun _ => 𝟙 ⦋1⦌) φ
    (fun _ _ _ => h₁.symm) (fun _ e => absurd e one_ne_zero) P₁ P₁ subset_rfl).isPart_over
  have hp : Y'.part 1 = Y.part 1 := by
    refine (Colouring.IsSplit.part_subset hY hφ 1).antisymm fun q hq => ?_
    exact hY.part 1 ▸ mem_iUnion₂.2 ⟨1, (hφ 1).trans (if_pos h₁), hq⟩
  by_cases hq : q ∈ Y.part 1
  · have h₁ : q ∈ (Y'.site (fun _ => 𝟙 ⦋1⦌) P).pit := mem_iUnion.2 ⟨1, hp ▸ hq⟩
    have h₂ : q ∈ (hS.column hY hφ P hN).middle.rightSite.pit := hi.rightSite_pit ▸ hp ▸ hq
    have h₃ : q ∈ S.rightSite.pit := hS.rightSite_pit ▸ hq
    have h₄ : q ∈ ((Y.single 1).site (fun _ => 𝟙 ⦋1⦌) P₁).pit := mem_iUnion.2 ⟨0, hq⟩
    exact ((A'.map_of_mem _ h₂).trans (A.map_of_mem v h₁)).trans
      ((B'.map_of_mem _ h₄).trans (B.map_of_mem v h₃)).symm
  · have h₂ : q ∉ (hS.column hY hφ P hN).middle.rightSite.pit := hi.rightSite_pit ▸ hp ▸ hq
    have h₄ : q ∉ ((Y.single 1).site (fun _ => 𝟙 ⦋1⦌) P₁).pit := fun e =>
      hq ((iUnion_const (ι := Fin 1) _).subset e)
    exact ((A'.map_of_notMem _ h₂).trans (A.plain_map v q)).trans
      ((B'.map_of_notMem (RowStates.rightSheet hS v P₁ hP₁) h₄).trans (B.plain_map v q)).symm

end Sides

end AdditionalLemmas.CircleCore

end
