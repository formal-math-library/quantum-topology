/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Sites
import Canon.Lemmas.CircleCore.Labels.Planar

/-!
# Sheets over surfaces as sheets with wells

A sheet over a planar surface is a sheet with wells: the surface, up to its highest level, lies in
the wells. Parts of the sheet are sheets over parts of the surface.

## Main definitions

* `AdditionalLemmas.CircleCore.Stack.cell`: families of sheets over a surface.

## Main results

* `AdditionalLemmas.CircleCore.Stack.reindex_cell`: their parts.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion Set
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore.Stack

variable {a a' b b' l : ℕ} {Z : Stack b} {X : Site a}

variable (Z X) in
theorem isWell_over : (Z.over X).IsWell where
  low q hq := by
    rw [over_low_last, over_level_last]
    exact ⟨X.subset hq, fun p hp => hp q hq⟩
  high q hq := by
    rw [over_high_castSucc]
    exact X.subset hq

theorem IsInside.lt {P : Set (ℝ × ℝ)} (h : Z.IsInside P) {q : ℝ × ℝ} (hq : q ∉ P) :
    Z.c (Fin.last b) + 1 < Z.M q :=
  not_le.1 fun h' => hq (interior_subset (h q h'))

theorem levels_over {c} (hc : (Z.over X).IsSurface c) (j : Fin (b + 1)) :
    (c.1 1 j.castSucc).1 = Z.c j ∧ (c.1 1 j.castSucc).2 = Z.c j + 1 := by
  have h := hc.level j.castSucc
  rw [over_level_castSucc] at h
  exact ⟨h.1, (hc.one _).trans (congrArg (· + 1) h.1)⟩

variable (hZ : Z.IsInside X.pit)

include hZ in
theorem isOver_over : (Z.over X).IsOver Z.M where
  contDiff := Z.contDiff
  regular c hc j q hq := Z.regular j q (by rwa [(levels_over hc j).1, (levels_over hc j).2] at hq)
  agree c hc := by
    have h := hc.level (Fin.last b).castSucc
    rw [over_level_castSucc] at h
    have h' := (levels_over hc 0).1
    rw [(levels_over hc (Fin.last b)).2]
    exact h' ▸ h.2
  gt c hc q hq := (levels_over hc (Fin.last b)).2.trans_lt (hZ.lt hq)

/-- **Families of sheets over a surface.** -/
def cell (u : Fin (l + 1) → (Z.over X).space.carrier) : WellCell a b l :=
  Pits.sheetCell (Z.isWell_over X) u (isOver_over hZ)

section Congr

variable {Z' : Stack b} {X' : Site a} (hZ' : Z'.IsInside X'.pit)
  {u : Fin (l + 1) → (Z.over X).space.carrier} {u' : Fin (l + 1) → (Z'.over X').space.carrier}
  (h : ∀ r, (u r).1 = (u' r).1)

include h

theorem mix_congr (s : ExtSimplex l) :
    ((Z.over X).space.mix u s).1 = ((Z'.over X').space.mix u' s).1 := by
  change ∑ r, ExtSimplex.mixWeight r s.1 • (u r).1 = ∑ r, ExtSimplex.mixWeight r s.1 • (u' r).1
  exact Finset.sum_congr rfl fun r _ => congrArg _ (h r)

theorem cuts_congr : ((Z.over X).space.simplex u).I = ((Z'.over X').space.simplex u').I :=
  funext fun i => IntSimplex.ext
    (funext fun j => funext fun s => congrArg (fun c => (c.1 i j).1) (mix_congr h s))
    (funext fun j => funext fun s => congrArg (fun c => (c.1 i j).2) (mix_congr h s))

/-- The same sheets over other surfaces, with other pits. -/
theorem cell_sheet_congr : (cell hZ u).sheet = (cell hZ' u').sheet :=
  toTuple_eq_of_iff (cuts_congr h) fun s x t _ => by
    have e := congrArg (fun c => c.2 (x, t 0)) (mix_congr h s)
    simp only [PlanarSpace.mix_apply] at e
    exact Eq.congr_left e

/-- Their lower parts agree if the surfaces have the same graph. -/
theorem cell_floor_congr (hR : X.R = X'.R) (hM : ∀ q, ∀ t ∈ Ioo (Z.c 0) (Z.c (Fin.last b) + 1),
    (Z.M q = t ↔ Z'.M q = t)) : (cell hZ u).floor = (cell hZ' u').floor := by
  have hslope (w : ℝ × ℝ → ℝ) : (Z.over X).slope w = (Z'.over X').slope w := by
    change w (X.R + 1, 0) - w (X.R + 2, 0) = _
    rw [hR]
    rfl
  have hposition (w : ℝ × ℝ → ℝ) : (Z.over X).position w = (Z'.over X').position w := by
    change w (X.R + 1, 0) + (Z.over X).slope w * (X.R + 1) = _
    rw [hR, hslope]
    rfl
  have hl : Pits.line u = Pits.line u' :=
    Sheet.ext (funext fun i => congrArg (IntSimplex.reindex
        (levelMap a (SimplexCategory.δ (Fin.last (b + 1))) i)) (congrFun (cuts_congr h) i))
      (funext fun s => (hposition _).trans
        (congrArg (fun c => (Z'.over X').position c.2) (mix_congr h s)))
      (funext fun s => (hslope _).trans
        (congrArg (fun c => (Z'.over X').slope c.2) (mix_congr h s)))
  refine ext_of_members fun i => (Pits.gamma_floor_sheetCell _ _ _ i).trans
    (Eq.trans ?_ (Pits.gamma_floor_sheetCell _ _ _ i).symm)
  fin_cases i
  · exact congrArg (fun T => T.toFamily.toTuple) hl
  · refine toTuple_eq_of_iff (congrArg Sheet.I hl) fun s x t ht => hM _ _ ?_
    have ht₁ := Pits.box_line u ht
    have hv := levels_over ((Z.over X).space.mix u s).2
    exact ⟨(hv 0).1.symm.trans_lt ht₁.1, ht₁.2.trans_eq (hv _).2⟩

end Congr

section Part

variable {Z' : Stack b'} {X' : Site a'}
  {g : ∀ i, Fin (steps a' (b' + 1) i + 1) →o Fin (steps a (b + 1) i + 1)}
  {β : Fin (b' + 1) → Fin (b + 1)} (h : Z.IsPart X g β Z' X') (hZ' : Z'.IsInside X'.pit)
  (u : Fin (l + 1) → (Z.over X).space.carrier)

/-- The sheet of a part. -/
theorem IsPart.reindex_sheet : StableStrTuple.reindex g (cell hZ u).sheet =
    (cell hZ' fun r => h.isPart_over.map (u r)).sheet :=
  h.isPart_over.toTuple_reindex u fun q hq hq' =>
    (h.left_or_right q hq hq').imp_right .inl

/-- The lower part of a part. -/
theorem IsPart.reindex_floor {g₀ : ∀ i, Fin (steps a' b' i + 1) →o Fin (steps a b i + 1)}
    (hg : ∀ i, (levelMap a (SimplexCategory.δ (Fin.last (b + 1))) i).comp (g₀ i) =
      (g i).comp (levelMap a' (SimplexCategory.δ (Fin.last (b' + 1))) i)) :
    StableStrTuple.reindex g₀ (cell hZ u).floor =
      (cell hZ' fun r => h.isPart_over.map (u r)).floor := by
  refine Pits.IsPart.floor _ u _ h.isPart_over _ _ hg fun s x t ht => ?_
  let v (r : Fin (l + 1)) := h.isPart_over.map (u r)
  have ht1 := Pits.box_line v ht
  have hv := levels_over ((Z'.over X').space.mix v s).2
  have h1 : t 1 ∈ Ioo (Z'.c 0) (Z'.c (Fin.last b') + 1) :=
    ⟨(hv 0).1.symm.trans_lt ht1.1, ht1.2.trans_eq (hv _).2⟩
  have h2 : t 1 < Z.c (Fin.last b) + 1 :=
    h1.2.trans_le (h.c_eq _ ▸ add_le_add_left (Z.mono (Fin.le_last _)) 1)
  by_cases hq : (x, t 0) ∈ X.pit <;> by_cases hq' : (x, t 0) ∈ X'.pit
  · exact h.agree.eq_iff ⟨hq, hq'⟩ ⟨h1.1.le, h1.2.le⟩
  · have H : (Z.over X).IsSurface ((Z.over X).space.mix u s).1 := ((Z.over X).space.mix u s).2
    have hI := congrFun (h.isPart_over.cuts_map u) 0
    have h0 : t 0 ∈ Ioo ((((Z'.over X').space.simplex v).I 0).a 0 s)
      ((((Z'.over X').space.simplex v).I 0).b (Fin.last _) s) := ht 0
    rw [hI] at h0
    exact (h.left_or_right _ hq hq').elim (fun h' => absurd (H.left _ _ h') h0.1.not_gt)
      fun h' => absurd (H.right _ _ h') h0.2.not_gt
  · exact iff_of_false (fun e => (hZ.lt hq).not_gt (e.trans_lt h2))
      fun e => hq (interior_subset (h.isInside _ (e.trans_le h1.2.le))).1
  · exact iff_of_false (fun e => (hZ.lt hq).not_gt (e.trans_lt h2))
      fun e => (hZ'.lt hq').not_gt (e.trans_lt h1.2)

end Part

end AdditionalLemmas.CircleCore.Stack

end
