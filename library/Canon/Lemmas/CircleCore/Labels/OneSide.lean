/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Labels.ColumnParts

/-!
# Sheets with surfaces on one side of the middle level

The cells of a sheet with a middle level are simpler if one of the two families of surfaces is
empty. Without surfaces on the right the middle level is one more level below the sheet. Without
surfaces on the left the highest level may be lowered to the middle one.

## Main results

* `AdditionalLemmas.CircleCore.Stack.rim_eq_lower`, `AdditionalLemmas.CircleCore.Stack.side_eq_sheet`,
  `AdditionalLemmas.CircleCore.Stack.gamma_rim`: no surfaces on the right.
* `AdditionalLemmas.CircleCore.Stack.gamma_floor_eq_self`,
  `AdditionalLemmas.CircleCore.Stack.gamma_lower_eq_self`, `AdditionalLemmas.CircleCore.Stack.isPlain_rim`,
  `AdditionalLemmas.CircleCore.Stack.isPlain_side`, `AdditionalLemmas.CircleCore.Stack.reindex_gamma_lower`:
  no surfaces on the left.
* `AdditionalLemmas.CircleCore.Stack.isPart_lowered`: the sheet with its highest level lowered.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion Set
open SegalGamma (ofFun)
open SimplexCategory (δ σ)

noncomputable section

namespace AdditionalLemmas.CircleCore.Stack

variable {a b l : ℕ} {X : Site a} {S : Middle X} {Z Zl Zr : Stack b}
  (hl : Z.IsPiece S.leftSite.pit Zl) (hr : Z.IsPiece S.rightSite.pit Zr)
  (u : Fin (l + 1) → (Z.pair S).space.carrier)

section Left

variable (hX : S.rightSite.pit = ∅)

include hX

/-- **If there are no surfaces on the right** the middle level has passed all of them. -/
theorem rim_eq_lower : (pairCell hl hr u).rim = (pairCell hl hr u).lower := by
  refine (hasGraph_rimFamily u).toTuple_eq (hasGraph_lowerFamily hr u) fun j s x t ht => ?_
  have H : (Z.pair S).IsSurface ((Z.pair S).space.mix u s).1 := ((Z.pair S).space.mix u s).2
  fin_cases j
  · refine Eq.congr_left ?_
    by_cases h : (x, t 0) ∈ S.leftSite.pit
    · exact (Pits.flatten_of_mem h).symm
    · exact (eq_plain H fun h' => hX.subset (S.pit_diff_leftSite.subset ⟨h', h⟩)).symm.trans
        (Pits.flatten_of_notMem h).symm
  · rfl

/-- The sheet over the surfaces on the left is the whole one. -/
theorem side_eq_sheet : (pairCell hl hr u).side = (pairCell hl hr u).sheet :=
  (hasGraph_onLeft hl u).toTuple_eq (Pits.hasGraph_simplex u) fun _ _ _ _ _ =>
    Eq.congr_left (Pits.flatten_of_notMem fun h => hX.subset h)

/-- What lies below the middle level is the sheet over the surfaces on the left. -/
theorem gamma_rim : StableStrTuple.gamma (ofFun (m' := 3) ![1, 2]).hom.toFun
    (StableStrTuple.reindex (levelMap a (δ (Fin.last (b + 1)))) (pairCell hl hr u).rim) =
      (pairCell hl hr u).floor := by
  have h := (hasGraph_rimFamily u).reindex (levelMap a (δ (Fin.last (b + 1))))
  have e : (fun i => ((Pits.outer u (middleLevels a b)).I i).reindex
      (levelMap a (δ (Fin.last (b + 1))) i)) = (Pits.outer u (lowerLevels a b)).I :=
    funext fun i => by fin_cases i <;> rfl
  rw [e] at h
  refine (congrArg _ (PlanarFamily.toTuple_reindex _ _)).trans (h.gamma_eq
    (hasGraph_floorFamily hl hr u) fun j s x t ht => ?_)
  have hq : (x, t 0) ∉ S.rightSite.pit := fun h => hX.subset h
  fin_cases j <;> simp [Fin.exists_fin_succ, ofFun, rimPoints, floorPoints, hq]

end Left

section Right

variable (hX : S.leftSite.pit = ∅)

include hX

omit u hl hr in
theorem notMem_leftSite (q : ℝ × ℝ) : q ∉ S.leftSite.pit := fun h => hX.subset h

/-- There is nothing on the left in the lowest part of the sheet. -/
theorem gamma_floor_eq_self : StableStrTuple.gamma (ofFun (m' := 3) ![1, 0, 3]).hom.toFun
    (pairCell hl hr u).floor = (pairCell hl hr u).floor := by
  refine (hasGraph_floorFamily hl hr u).gamma_eq (hasGraph_floorFamily hl hr u) fun j s x t ht => ?_
  have hq := notMem_leftSite hX (x, t 0)
  fin_cases j <;> simp [Fin.exists_fin_succ, ofFun, floorPoints, hq]

/-- There is nothing on the left below the middle level. -/
theorem gamma_lower_eq_self : StableStrTuple.gamma (ofFun (m' := 2) ![1, 0]).hom.toFun
    (pairCell hl hr u).lower = (pairCell hl hr u).lower := by
  refine (hasGraph_lowerFamily hr u).gamma_eq (hasGraph_lowerFamily hr u) fun j s x t ht => ?_
  have hq := notMem_leftSite hX (x, t 0)
  fin_cases j <;> simp [Fin.exists_fin_succ, ofFun, lowerPoints, hq]

/-- The sheet over the surfaces on the left is plain below the middle level. -/
theorem isPlain_rim : IsPlain (a := a) (b := b + 1) (ofFun ![1]) (pairCell hl hr u).rim := by
  refine ⟨Pits.outer u (middleLevels a b), (Pits.hasGraph_outer u _).gamma_eq (hasGraph_rimFamily u)
    fun j s x t ht => ?_⟩
  have hq := notMem_leftSite hX (x, t 0)
  fin_cases j <;> simp [ofFun, rimPoints, hq]

/-- The sheet over the surfaces on the left is plain. -/
theorem isPlain_side : IsPlain (a := a) (b := b + 2) (𝟙 _) (pairCell hl hr u).side := by
  refine ⟨Pits.outer u fun _ => OrderHom.id, (Pits.hasGraph_outer u _).gamma_eq
    (hasGraph_onLeft hl u)
    fun j s x t ht => ?_⟩
  have H : (Z.pair S).IsSurface ((Z.pair S).space.mix u s).1 := ((Z.pair S).space.mix u s).2
  have h : Pits.flatten (Z.pair S) S.rightSite.pit ((Z.pair S).space.mix u s).1.2 (x, t 0) =
      (Z.pair S).plain ((Z.pair S).space.mix u s).1.2 (x, t 0) := by
    by_cases hq : (x, t 0) ∈ S.rightSite.pit
    · exact Pits.flatten_of_mem hq
    · exact (Pits.flatten_of_notMem hq).trans (eq_plain H fun h' =>
        notMem_leftSite hX _ (S.pit_diff_rightSite.subset ⟨h', hq⟩))
  fin_cases j
  refine (Eq.congr_left h).trans ⟨fun e => ⟨0, rfl, e⟩, fun ⟨β, _, e⟩ => e⟩

/-- If the highest level is the middle one, the sheet is that below the middle level. -/
theorem reindex_gamma_lower
    (hu : ∀ r, (u r).1.1 1 (Fin.last (b + 2)) = (u r).1.1 1 (Fin.last (b + 1)).castSucc) :
    StableStrTuple.reindex (levelMap a (σ (Fin.last (b + 1))))
      (StableStrTuple.gamma (ofFun (m' := 1) ![1, 0]).hom.toFun (pairCell hl hr u).lower) =
        (pairCell hl hr u).sheet := by
  have h := (Pits.hasGraph_simplex u)
  have h' := (hasGraph_onRight hr u).reindex (levelMap a (σ (Fin.last (b + 1))))
  have e : (fun i => ((Pits.outer u (middleLevels a b)).I i).reindex
      (levelMap a (σ (Fin.last (b + 1))) i)) = (Z.pair S).space.cuts u := by
    have hm (s) (j : Fin (b + 3)) : ((Z.pair S).space.mix u s).1.1 1 (middleLevels a b 1
        (levelMap a (σ (Fin.last (b + 1))) 1 j)) = ((Z.pair S).space.mix u s).1.1 1 j := by
      have hj : middleLevels a b 1 (levelMap a (σ (Fin.last (b + 1))) 1 j) =
          Fin.castSucc (n := b + 2) ((Fin.last (b + 1)).predAbove j) := Fin.succAbove_last_apply _
      rw [hj]
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.predAbove_right_last]
        have key (j : Fin (steps a (b + 2) 1 + 1)) : ((Z.pair S).space.mix u s).1.1 1 j =
            ∑ r, ExtSimplex.mixWeight r s.1 • (u r).1.1 1 j := by
          simp [PlanarSpace.mix, Prod.fst_sum, Finset.sum_apply]
        exact (key _).trans ((Finset.sum_congr rfl fun r _ => congrArg (_ • ·) (hu r).symm).trans
          (key _).symm)
      | cast j => rw [Fin.predAbove_last_castSucc]
    funext i
    fin_cases i
    · rfl
    · exact IntSimplex.ext (funext fun j => funext fun s => congrArg Prod.fst (hm s j))
        (funext fun j => funext fun s => congrArg Prod.snd (hm s j))
    · rfl
  rw [e] at h'
  refine (congrArg _ ((hasGraph_lowerFamily hr u).gamma_eq (hasGraph_onRight hr u)
    fun j s x t ht => ?_)).trans ((PlanarFamily.toTuple_reindex _ _).trans
      (h'.toTuple_eq (Pits.hasGraph_simplex u) fun j s x t ht => ?_))
  · fin_cases j
    simp [Fin.exists_fin_succ, ofFun, lowerPoints]
  · exact Eq.congr_left (Pits.flatten_of_notMem (notMem_leftSite hX _))

/-- **If there are no surfaces on the left** the highest level may be lowered to the middle one. -/
theorem isPart_lowered (hZ : Z.IsInside X.pit) (hG : ∀ q ∈ X.ground, S.hi ≤ q.1) :
    (Z.pair S).IsPart (levelMap a (σ (Fin.last (b + 1)) ≫ δ (Fin.last (b + 2)))) (Z.pair S) := by
  have h : Middle.IsPart Z S (fun _ => OrderHom.id) id Z S :=
    { castSucc := fun _ => rfl
      middle := rfl
      last := rfl
      c_eq := fun _ => rfl
      agree := agree_self (Z.contDiff.differentiable (by simp))
      mem := fun q hq h => ⟨hq, hZ q h⟩
      isClosed := (Set.sdiff_self : X.pit \ X.pit = ∅) ▸ isClosed_empty
      le := le_rfl
      ground := subset_rfl
      left := fun _ => subset_rfl
      right := fun _ => subset_rfl
      mid_le := le_rfl
      le_hi := le_rfl
      below := subset_rfl
      mem_pit := fun _ hq _ _ => hq
      above := fun _ _ _ h => h
      rim := subset_rfl }
  have e (j : Fin (b + 2)) : levelMap a (σ (Fin.last (b + 1)) ≫ δ (Fin.last (b + 2))) 1 j.castSucc =
      j.castSucc := (Fin.succAbove_last_apply _).trans
        (congrArg Fin.castSucc (Fin.predAbove_last_castSucc (i := j)))
  have e' : levelMap a (σ (Fin.last (b + 1)) ≫ δ (Fin.last (b + 2))) 1 (Fin.last (b + 2)) =
      (Fin.last (b + 1)).castSucc := (Fin.succAbove_last_apply _).trans
        (congrArg Fin.castSucc (Fin.predAbove_right_last (i := Fin.last (b + 1))))
  have h₁ (j : Fin (b + 3)) : (Z.pair S).low j ⊆ (Z.pair S).low (levelMap a (σ (Fin.last (b + 1)) ≫
      δ (Fin.last (b + 2))) 1 j) ∧ (Z.pair S).high j ⊆
        (Z.pair S).high (levelMap a (σ (Fin.last (b + 1)) ≫ δ (Fin.last (b + 2))) 1 j) := by
    induction j using Fin.lastCases with
    | last =>
      rw [e', pair_low_last, pair_low_mid, pair_high_last]
      exact ⟨hG, empty_subset _⟩
    | cast j =>
      rw [e]
      exact ⟨subset_rfl, subset_rfl⟩
  refine
    { isClosed := h.isClosed
      le := le_rfl
      left_subset := fun _ => subset_rfl
      right_subset := fun _ => subset_rfl
      low_subset := fun j => (h₁ j).1
      high_subset := fun j => (h₁ j).2
      level := fun c hc w hw => ?_ }
  have key (j : Fin (b + 3)) : ((c.1 1 (levelMap a (σ (Fin.last (b + 1)) ≫
      δ (Fin.last (b + 2))) 1 j)).1, w) ∈ ((Z.pair S).level j).carrier := by
    induction j using Fin.lastCases with
    | last =>
      rw [e', pair_level_last]
      exact fun q hq => (hw q hq).trans_lt (lt_middle_of_right hc
        (S.pit_diff_leftSite.subset ⟨hq, notMem_leftSite hX q⟩)).1
    | cast j =>
      rw [e]
      exact h.isPart_pair.level c hc w hw j.castSucc
  exact key

end Right

end AdditionalLemmas.CircleCore.Stack

end
