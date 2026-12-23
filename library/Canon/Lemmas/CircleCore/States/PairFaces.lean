/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.ColumnProducts
import Canon.Lemmas.CircleCore.States.PairFrames

/-!
# Faces of the sheets over a surface in two colours

The sheets over a surface in two colours are also sheets over this surface without one of its
levels. So products of states beside each other do not change if a level is forgotten.

## Main definitions and results

* `AdditionalLemmas.CircleCore.PairChart.face`, `AdditionalLemmas.CircleCore.PairChart.faceSheet`
* `AdditionalLemmas.CircleCore.PairChart.isMap_face`: labels without a level.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set
open SimplexCategory (δ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore.PairChart

variable {b l : ℕ} {s : (Discs.Bord 2 (b + 1)).Obj} {s' : (Discs.Bord 2 b).Obj} (k : Fin (b + 2))
  (hs : objMap (gridsMap (𝟙 _) (𝟙 _) (δ k)) s = s') (i : PairChart s)

/-- The chart without the level `k`. -/
def face : PairChart s' where
  toChart := i.toChart.face k hs
  middle := i.middle
  isSplit := ⟨i.isSplit.left, i.isSplit.right⟩

theorem isPart_face : Middle.IsPart i.stack i.middle (levelMap 1 (δ k.castSucc.castSucc))
    k.succAbove (i.face k hs).stack (i.face k hs).middle where
  castSucc j := Fin.castSucc_succAbove_castSucc.trans
    (congrArg Fin.castSucc Fin.castSucc_succAbove_castSucc)
  middle := Fin.castSucc_succAbove_castSucc.trans
    (congrArg Fin.castSucc (Fin.succAbove_ne_last_last (Fin.castSucc_lt_last k).ne))
  last := Fin.succAbove_ne_last_last (Fin.castSucc_lt_last _).ne
  c_eq _ := rfl
  agree := agree_self (i.stack.contDiff.differentiable (by simp))
  mem q hq hM := ⟨hq, (i.face k hs).colouring.isInside_iUnion q hM⟩
  isClosed := by
    change IsClosed ((⋃ β, i.colouring.part β) \ ⋃ β, i.colouring.part β)
    exact sdiff_self (a := ⋃ β, i.colouring.part β) ▸ isClosed_empty
  le := le_rfl
  ground := subset_rfl
  left _ := subset_rfl
  right _ := subset_rfl
  mid_le := le_rfl
  le_hi := le_rfl
  below := subset_rfl
  mem_pit _ hq _ _ := hq
  above _ _ _ hq := hq
  rim := subset_rfl

/-- Sheets without the level `k`. -/
def faceSheet (u : i.Sheets) : (i.face k hs).Sheets :=
  (i.isPart_face k hs).isPart_pair.map u

theorem faceSheet_val (u : i.Sheets) : (i.faceSheet k hs u).1 =
    (fun n m => u.1.1 n (levelMap 1 (δ k.castSucc.castSucc) n m), u.1.2) :=
  Prod.ext rfl flatten_sdiff_self

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {M : ℕ} (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
  (hf : IsConstantOnSheets f x) (hc : IsConstantOnClusters f M) (hM : 2 ≤ M)

theorem face_comp_fillingsι : Fill.face f k hs ≫ fillingsι _ =
    fillingsι _ ≫ gridsMap (𝟙 _) (𝟙 _) (δ k.succ) :=
  fillingsMap_ι _ _ _ _

/-- **Labels without the level `k`.** -/
theorem isMap_face : (i.labels h₀ hf hc hM).IsMap ((i.face k hs).labels h₀ hf hc hM)
    (labelledPairs.face k) (Fill.face f k hs) (i.faceSheet k hs) where
  map_comp {l} u := by
    have hP := i.isPart_face k hs
    have hl := i.isSplit.isPiece_left
    have hr := i.isSplit.isPiece_right
    have hl' := (i.face k hs).isSplit.isPiece_left
    have hr' := (i.face k hs).isSplit.isPiece_right
    have hX (q) (hq : q ∈ (i.colouring.site (fun _ => 𝟙 ⦋1⦌) i.ground).pit)
        (hq' : q ∉ ((i.face k hs).colouring.site (fun _ => 𝟙 ⦋1⦌) (i.face k hs).ground).pit) :
        q ∈ (i.colouring.site (fun _ => 𝟙 ⦋1⦌) i.ground).left 0 ∨
          q ∈ (i.colouring.site (fun _ => 𝟙 ⦋1⦌) i.ground).right (Fin.last 1) := absurd hq hq'
    have h₁ := whiskerRight_parameter (l := l) (Fill.face f k hs)
    have h₂ := whiskerRight_point (l := l) (Fill.face f k hs)
    have h₃ : δ k ≫ δ (Fin.last (b + 2)) = δ (Fin.last (b + 1)) ≫ δ k.castSucc :=
      SimplexCategory.δ_comp_δ (Fin.le_last k)
    have h₄ : δ k.castSucc ≫ δ (Fin.last (b + 3)) = δ (Fin.last (b + 2)) ≫ δ k.castSucc.castSucc :=
      SimplexCategory.δ_comp_δ (Fin.le_last k.castSucc)
    have hg (n : Fin 3) : (Stack.middleLevels 1 (b + 1) n).comp (levelMap 1 (δ k.castSucc) n) =
        (levelMap 1 (δ k.castSucc.castSucc) n).comp (Stack.middleLevels 1 b n) := by
      match n with
      | 0 => rfl
      | 1 => exact congrArg (·.toOrderHom) h₄
      | 2 => rfl
    have hg' (n : Fin 3) : (Stack.lowerLevels 1 (b + 1) n).comp (levelMap 1 (δ k) n) =
        (levelMap 1 (δ k.castSucc.castSucc) n).comp (Stack.lowerLevels 1 b n) := by
      match n with
      | 0 => rfl
      | 1 => exact congrArg (·.toOrderHom) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) h₃).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) h₄).trans (Category.assoc _ _ _).symm))))
      | 2 => rfl
    let w := (i.face k hs).cell (i.faceSheet k hs ∘ u)
    refine (PairCell.label_face hf k (w' := w)
      (hP.reindex_floor hl hr hl' hr' u hX hg') (hP.reindex_lower hl hr hl' hr' u hX hg)
      (hP.reindex_sheet hl hr hl' hr' u hX) (hP.reindex_rim hl hr hl' hr' u hX hg)
      (hP.reindex_side hl hr hl' hr' u hX)
      (t' := fillPairStates h₀ (cylinderPoint _ l ≫ Fill.face f k hs)
        ((i.face k hs).constHom_eq_base hc hM _ _)) ?_).trans ?_
    · exact congrArg (cylinderPoint _ l ≫ ·) (face_comp_fillingsι k hs).symm
    · refine (PairCell.label_ext hf (w := w) (w' := w) ?_ (congrArg (· ≫ cellMap f w.floor) h₁.symm)
        (congrArg (· ≫ cellMap f w.lower) h₁.symm) (congrArg (· ≫ cellMap f w.sheet) h₁.symm)
        (congrArg (· ≫ cellMap f w.rim) h₁.symm) (congrArg (· ≫ cellMap f w.side) h₁.symm)).trans
          (PairCell.comp_label hf w _ (t' := fillPairStates h₀
            (cylinderPoint _ l ≫ Fill.face f k hs)
            ((i.face k hs).constHom_eq_base hc hM _ _)) ?_).symm
      · exact (fillPairStates_cell h₀ _ _).trans (fillPairStates_cell h₀ _ _).symm
      · exact congrArg (· ≫ fillingsι _) h₂

section Over

variable {s₁ : (Discs.Bord 1 (b + 1)).Obj} {s₁' : (Discs.Bord 1 b).Obj}
  (g₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ k)) s₁ = s₁') (u : i.Sheets)

theorem levelMap_face (n : Fin 3) (m : Fin (steps 1 (b + 1) n + 1)) :
    levelMap 1 (δ (Fin.last (b + 2)).castSucc) n (levelMap 1 (δ k.castSucc) n m) =
      levelMap 1 (δ k.castSucc.castSucc) n (levelMap 1 (δ (Fin.last (b + 1)).castSucc) n m) := by
  match n with
  | 0 => rfl
  | 1 => exact DFunLike.congr_fun (congrArg (·.toOrderHom)
      (SimplexCategory.δ_comp_δ (j := (Fin.last (b + 1)).castSucc)
        (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last k)))) m
  | 2 => rfl

theorem face_leftOver (hs₁ : objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) s = s₁)
    (hs₁' : objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) s' = s₁') :
    ((i.leftOver u hs₁).face g₁).2.1 =
      ((i.face k hs).leftOver (i.faceSheet k hs u) hs₁').2.1 := by
  refine ((i.left hs₁).faceSheet_val k g₁ _).trans ?_
  rw [leftSheet_val, leftSheet_val, faceSheet_val]
  refine Prod.ext (funext fun n => funext fun m => congrArg (u.1.1 n) (levelMap_face k n m)) ?_
  have e := (i.isPart_face k hs).middle
  exact e.symm ▸ rfl

theorem levelMap_face_last (n : Fin 3) (m : Fin (steps 1 (b + 1) n + 1)) :
    levelMap 1 (δ (Fin.last (b + 3))) n (levelMap 1 (δ k.castSucc) n m) =
      levelMap 1 (δ k.castSucc.castSucc) n (levelMap 1 (δ (Fin.last (b + 2))) n m) := by
  match n with
  | 0 => rfl
  | 1 => exact DFunLike.congr_fun (congrArg (·.toOrderHom)
      (SimplexCategory.δ_comp_δ (Fin.le_last k.castSucc))) m
  | 2 => rfl

theorem face_rightOver (hs₁ : objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) s = s₁)
    (hs₁' : objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) s' = s₁') :
    ((i.rightOver u hs₁).face g₁).2.1 =
      ((i.face k hs).rightOver (i.faceSheet k hs u) hs₁').2.1 := by
  refine ((i.right hs₁).faceSheet_val k g₁ _).trans ?_
  rw [rightSheet_val, rightSheet_val, faceSheet_val]
  refine Prod.ext (funext fun n => funext fun m => congrArg (u.1.1 n) (levelMap_face_last k n m)) ?_
  have e := (i.isPart_face k hs).middle
  exact e.symm ▸ rfl

theorem face_bothOver (hs₁ : objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) s = s₁)
    (hs₁' : objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) s' = s₁') :
    ((i.bothOver u hs₁).face g₁).2.1 =
      ((i.face k hs).bothOver (i.faceSheet k hs u) hs₁').2.1 := by
  refine ((i.both hs₁).faceSheet_val k g₁ _).trans ?_
  rw [bothSheet_val, bothSheet_val, faceSheet_val]
  exact Prod.ext (funext fun n => funext fun m => congrArg (u.1.1 n) (levelMap_face k n m)) rfl

end Over

section Product

variable {s₁ s₂ s₃ : (Discs.Bord 1 (b + 1)).Obj} {s₁' s₂' s₃' : (Discs.Bord 1 b).Obj}
  (h : IsAdapted f x) (u : i.Sheets)
  (hs₁ : objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) s = s₁)
  (hs₂ : objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) s = s₂)
  (hs₃ : objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) s = s₃)
  (hs₁' : objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) s' = s₁')
  (hs₂' : objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) s' = s₂')
  (hs₃' : objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) s' = s₃')
  (g₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ k)) s₁ = s₁')
  (g₂ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ k)) s₂ = s₂')
  (g₃ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ k)) s₃ = s₃')

theorem label_comp_face : i.label h u ≫ labelledPairs.face k =
    Fill.face f k hs ≫ (i.face k hs).label h (i.faceSheet k hs u) :=
  (i.isMap_face k hs h.target.point h.sheets h.clusters (by norm_num)).obj u

variable {T : (Fill f s).Obj} {t₁ : (Fill f s₁).Obj} {t₂ : (Fill f s₂).Obj} {t₃ : (Fill f s₃).Obj}
  {T' : (Fill f s').Obj} {t₁' : (Fill f s₁').Obj} {t₂' : (Fill f s₂').Obj} {t₃' : (Fill f s₃').Obj}
  (hT : objMap (Fill.face f k hs) T = T')
  (ht₁ : objMap (Fill.fold f _ hs₁) T = t₁) (ht₂ : objMap (Fill.fold f _ hs₂) T = t₂)
  (ht₃ : objMap (Fill.fold f _ hs₃) T = t₃) (ht₁' : objMap (Fill.fold f _ hs₁') T' = t₁')
  (ht₂' : objMap (Fill.fold f _ hs₂') T' = t₂') (ht₃' : objMap (Fill.fold f _ hs₃') T' = t₃')
  (m₁ : objMap (Fill.face f k g₁) t₁ = t₁') (m₂ : objMap (Fill.face f k g₂) t₂ = t₂')
  (m₃ : objMap (Fill.face f k g₃) t₃ = t₃')
  {B : Type*} [Category* B] [MonoidalCategory B] {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  (τ : (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (0 : Fin 3))) ⋙ F).prod'
    (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (2 : Fin 3))) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (1 : Fin 3))) ⋙ F)
  (e₁ : SheetOver s₁) (e₂ : SheetOver s₂) (e₃ : SheetOver s₃) (e₁' : SheetOver s₁')
  (e₂' : SheetOver s₂') (e₃' : SheetOver s₃')

include hT in
/-- **A level of the surfaces may be forgotten before or after states are multiplied.** -/
theorem faceAt_comp_columnAt :
    (e₁.faceAt h F g₁ e₁' t₁ m₁ ⊗ᵢ e₂.faceAt h F g₂ e₂' t₂ m₂) ≪≫
        i.columnAt h u hs₁ hs₂ hs₃ T ht₁ ht₂ ht₃ (columnProduct h.target τ (b + 1)) e₁ e₂ e₃ =
      (i.face k hs).columnAt h (i.faceSheet k hs u) hs₁' hs₂' hs₃' T' ht₁' ht₂' ht₃'
        (columnProduct h.target τ b) e₁' e₂' e₃' ≪≫ e₃.faceAt h F g₃ e₃' t₃ m₃ := by
  have k₁ := i.face_leftOver k hs g₁ u hs₁ hs₁'
  have k₂ := i.face_rightOver k hs g₂ u hs₂ hs₂'
  have k₃ := i.face_bothOver k hs g₃ u hs₃ hs₃'
  have n₁ := (i.face k hs).objMap_left h (i.faceSheet k hs u) hs₁' T' ht₁'
  have n₂ := (i.face k hs).objMap_right h (i.faceSheet k hs u) hs₂' T' ht₂'
  have n₃ := (i.face k hs).objMap_both h (i.faceSheet k hs u) hs₃' T' ht₃'
  have hL : objMap (labelledPairs.face k) (objMap (i.label h u) T) =
      objMap ((i.face k hs).label h (i.faceSheet k hs u)) T' :=
    (congrArg (fun t => objMap t T) (i.label_comp_face k hs h u)).trans
      (congrArg (objMap ((i.face k hs).label h (i.faceSheet k hs u))) hT)
  have l₁ := n₁.trans (SimplexCover.objMap_eq (S := h.cover s₁') (w := t₁') k₁ rfl)
  have l₂ := n₂.trans (SimplexCover.objMap_eq (S := h.cover s₂') (w := t₂') k₂ rfl)
  have l₃ := n₃.trans (SimplexCover.objMap_eq (S := h.cover s₃') (w := t₃') k₃ rfl)
  have key := columnProduct_face h.target τ k hL l₁ l₂ l₃ (i.objMap_left h u hs₁ T ht₁)
    (i.objMap_right h u hs₂ T ht₂) (i.objMap_both h u hs₃ T ht₃)
    ((i.leftOver u hs₁).objMap_label h g₁ m₁) ((i.rightOver u hs₂).objMap_label h g₂ m₂)
    ((i.bothOver u hs₃).objMap_label h g₃ m₃)
  have H := SheetOver.faceAt_comp_tensorAt (f₀ := labelledPairs.left (n := 1))
    (f₁ := labelledPairs.both (n := 1)) (f₂ := labelledPairs.right (n := 1))
    (f₀' := labelledPairs.left (n := 1)) (f₁' := labelledPairs.both (n := 1))
    (f₂' := labelledPairs.right (n := 1)) h (columnProduct h.target τ b) e₁' e₂' e₃' g₁ g₂ g₃ m₁ m₂
    m₃ e₁ e₂ e₃ (columnProduct h.target τ (b + 1)) (i.objMap_left h u hs₁ T ht₁)
    (i.objMap_right h u hs₂ T ht₂) (i.objMap_both h u hs₃ T ht₃) l₁ l₂ l₃ key
  exact H.trans (congrArg (· ≪≫ _) (SheetOver.tensorAt_congr h _ e₁' e₂' e₃' l₁ l₂ l₃ n₁ n₂ n₃ rfl
    k₁ k₂ k₃))

end Product

end AdditionalLemmas.CircleCore.PairChart

end
