/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Joins
import Canon.Lemmas.CircleCore.Geometry.Inner
import Canon.Lemmas.CircleCore.Geometry.Middle
import Canon.Lemmas.CircleCore.Labels.Columns
import Canon.Lemmas.CircleCore.Labels.Surfaces

/-!
# Planar sheets over two families of surfaces

A sheet over a planar surface with a middle level is a sheet over two families of surfaces: below
the middle level it passes those on the right, and above it those on the left.

## Main definitions

* `AdditionalLemmas.CircleCore.Stack.pairCell`: families of such sheets.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion Set
open SegalGamma (ofFun)
open SimplexCategory (δ)
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

namespace Pits

variable {k k' : Fin 3 → ℕ} {l : ℕ} {G : Pits k} (u : Fin (l + 1) → G.space.carrier)
  (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))

/-- The height of the plain sheet outside the pits. -/
def plain (G : Pits k) (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := G.position h - G.slope h * q.1

theorem hasGraph_simplex : HasGraph (G.space.simplex u) (G.space.cuts u)
    fun _ s q t => (G.space.mix u s).1.2 q = t :=
  ⟨rfl, fun _ s _ _ _ => Eq.congr_left (G.space.mix_apply u s _).symm⟩

theorem hasGraph_outer : HasGraph (outer u g).toFamily (outer u g).I
    fun _ s q t => G.plain (G.space.mix u s).1.2 q = t :=
  ⟨rfl, fun _ s x t _ => Eq.congr_left ((outer u g).height_apply s (x, t 0))⟩

theorem hasGraph_inner {P : Set (ℝ × ℝ)} {σ : ℝ × ℝ → ℝ × ℝ}
    (hσ : G.IsRetraction (g 1 (Fin.last _)) P σ) : HasGraph (inner u g hσ) (outer u g).I
      fun _ s q t => q ∈ P ∧ (G.space.mix u s).1.2 q = t :=
  ⟨rfl, fun _ s _ _ ht => (Eq.congr_left (G.space.mix_apply u s _).symm).trans (hσ.isIn u g ht)⟩

/-- The sheet with the pits of a part alone. -/
theorem IsPart.hasGraph {G' : Pits k'} {g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)}
    (hG : G.IsPart g G') : HasGraph (G'.space.simplex fun r => hG.map (u r)) (outer u g).I
      fun _ s q t => flatten G (G.pit \ G'.pit) (G.space.mix u s).1.2 q = t :=
  ⟨hG.cuts_map u, fun _ s _ _ _ =>
    Eq.congr_left ((G'.space.mix_apply _ s _).symm.trans (hG.mix_map u s _))⟩

/-- The surfaces below a part of a sheet. -/
theorem IsPart.hasGraph_lower {a b : ℕ} {G' : Pits (steps a (b + 1))}
    {g : ∀ i, Fin (steps a (b + 1) i + 1) →o Fin (k i + 1)} (hG : G.IsPart g G') {M : ℝ × ℝ → ℝ}
    (hM : G'.IsOver M) : HasGraph (lower (fun r => hG.map (u r)) hM)
      (outer u fun i => (g i).comp (levelMap a (δ (Fin.last (b + 1))) i)).I
      fun _ s q t => q ∈ G'.pit ∧ (G.space.mix u s).1.2 q = t := by
  have hI : (line fun r => hG.map (u r)) =
      outer u fun i => (g i).comp (levelMap a (δ (Fin.last (b + 1))) i) := hG.outer_map u _
  refine ⟨congrArg Sheet.I hI, fun _ s x t ht => (hM.isIn _ (hI ▸ ht)).trans
    (and_congr_right fun hq => Eq.congr_left ?_)⟩
  exact (hG.mix_map u s _).trans (flatten_of_notMem fun h => h.2 hq)

/-- Plain sheets among selected parts of planar bordisms. -/
theorem isPlain_of_hasGraph {a b m : ℕ} {g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)}
    {P : PlanarFamily m k' l} {E : Fin m → ExtSimplex l → ℝ × ℝ → ℝ → Prop}
    (h : HasGraph P (outer u g).I E) (g' : ∀ i, Fin (steps a b i + 1) →o Fin (k' i + 1))
    {r : @Quiver.Hom SegalGamma _ (1 : ℕ) m}
    (hE : ∀ j (s : ExtSimplex l) x (t : Fin 3 → ℝ),
      (t, s) ∈ boxFamily (outer u fun i => (g i).comp (g' i)).I →
        (E j s (x, t 0) (t 1) ↔ r.hom.toFun (1 : Fin 2) = j.succ ∧
          G.plain (G.space.mix u s).1.2 (x, t 0) = t 1)) :
    IsPlain (a := a) (b := b) r (StableStrTuple.reindex g' P.toTuple) :=
  ⟨outer u fun i => (g i).comp (g' i), ((hasGraph_outer u _).gamma_eq (h.reindex g')
    fun j s x t ht => (hE j s x t ht).trans ⟨fun h => ⟨0, h⟩, fun ⟨β, h⟩ => by
      obtain rfl := Fin.fin_one_eq_zero β; exact h⟩).trans (PlanarFamily.toTuple_reindex _ _).symm⟩

end Pits

namespace Stack

variable {a b l : ℕ} {X : Site a} {S : Middle X} {Z : Stack b}

section Surface

variable {c : (∀ i : Fin 3, Fin (steps a (b + 2) i + 1) → ℝ × ℝ) × (ℝ × ℝ → ℝ)}
  (H : (Z.pair S).IsSurface c) {q : ℝ × ℝ} {t : ℝ}

include H

/-- Outside the pits there is only the plain sheet. -/
theorem eq_plain (hq : q ∉ X.pit) : c.2 q = (Z.pair S).plain c.2 q :=
  H.sheet_eq.2.2.2.1 q hq

/-- Up to the middle level the plain sheet has not reached the left pits. -/
theorem lt_plain_of_left (hq : q ∈ S.leftSite.pit) :
    (c.1 1 (Fin.last (b + 1)).castSucc).2 < (Z.pair S).plain c.2 q :=
  (H.sheet_eq.2.2.2.2 (Fin.last (b + 1)).castSucc).2 q (by
    rw [pair_high_mid]
    exact le_trans hq.2 S.lo_lt.le)

/-- Up to the last of the lower levels the plain sheet has not reached the pits. -/
theorem lt_plain_of_mem (hq : q ∈ X.pit) :
    (c.1 1 (Fin.last b).castSucc.castSucc).2 < (Z.pair S).plain c.2 q :=
  (H.sheet_eq.2.2.2.2 (Fin.last b).castSucc.castSucc).2 q (by
    rw [pair_high_castSucc]
    exact X.subset hq)

/-- At the middle level the sheet has passed the right pits. -/
theorem lt_middle_of_right (hq : q ∈ S.rightSite.pit) :
    c.2 q < (c.1 1 (Fin.last (b + 1)).castSucc).1 ∧
      (Z.pair S).plain c.2 q < (c.1 1 (Fin.last (b + 1)).castSucc).1 := by
  have h := H.level (Fin.last (b + 1)).castSucc
  rw [pair_level_mid] at h
  exact ⟨h.1 q ⟨hq.1, fun h' => absurd h' ((S.lo_lt.trans S.lt_hi).trans_le hq.2).not_gt⟩,
    (H.sheet_eq.2.2.2.2 (Fin.last (b + 1)).castSucc).1 q (by
      rw [pair_low_mid]
      exact hq.2)⟩

/-- At the highest level the sheet has passed all pits. -/
theorem lt_top_of_mem (hq : q ∈ X.pit) : c.2 q < (c.1 1 (Fin.last (b + 2))).1 ∧
    (Z.pair S).plain c.2 q < (c.1 1 (Fin.last (b + 2))).1 := by
  have h := H.level (Fin.last (b + 2))
  rw [pair_level_last] at h
  exact ⟨h q hq, (H.sheet_eq.2.2.2.2 (Fin.last (b + 2))).1 q (by
    rw [pair_low_last]
    exact X.subset hq)⟩

/-- Up to the middle level there are the sheet over the right pits and the surface over the left
ones. -/
theorem eq_iff_of_lt_middle (ht : t < (c.1 1 (Fin.last (b + 1)).castSucc).2) :
    c.2 q = t ↔
      Pits.flatten (Z.pair S) S.leftSite.pit c.2 q = t ∨ q ∈ S.leftSite.pit ∧ c.2 q = t := by
  by_cases hq : q ∈ S.leftSite.pit
  · rw [Pits.flatten_of_mem hq]
    exact ⟨fun h => .inr ⟨hq, h⟩, fun h => h.elim
      (fun h => absurd (h ▸ lt_plain_of_left H hq) ht.not_gt) And.right⟩
  · rw [Pits.flatten_of_notMem hq]
    exact ⟨.inl, fun h => h.elim id fun h => absurd h.1 hq⟩

/-- Up to the middle level the sheet over the left pits is a plain one beside the surface over
them. -/
theorem flatten_right_iff (ht : t < (c.1 1 (Fin.last (b + 1)).castSucc).2) :
    Pits.flatten (Z.pair S) S.rightSite.pit c.2 q = t ↔
      (Z.pair S).plain c.2 q = t ∨ q ∈ S.leftSite.pit ∧ c.2 q = t := by
  by_cases hr : q ∈ S.rightSite.pit
  · rw [Pits.flatten_of_mem hr]
    exact ⟨.inl, fun h => h.elim id fun h =>
      absurd (hr.2.trans h.1.2) (S.lo_lt.trans S.lt_hi).not_ge⟩
  rw [Pits.flatten_of_notMem hr]
  by_cases hq : q ∈ S.leftSite.pit
  · exact ⟨fun h => .inr ⟨hq, h⟩, fun h => h.elim
      (fun h => absurd (h ▸ lt_plain_of_left H hq) ht.not_gt) And.right⟩
  · have hq' : q ∉ X.pit := fun h => hr (S.pit_diff_leftSite ▸ ⟨h, hq⟩)
    rw [eq_plain H hq']
    exact ⟨.inl, fun h => h.elim id And.right⟩

/-- Up to the last of the lower levels the sheet over the right pits is a plain one beside the
surface over them. -/
theorem flatten_left_iff (ht : t < (c.1 1 (Fin.last b).castSucc.castSucc).2) :
    Pits.flatten (Z.pair S) S.leftSite.pit c.2 q = t ↔
      (Z.pair S).plain c.2 q = t ∨ q ∈ S.rightSite.pit ∧ c.2 q = t := by
  by_cases hl : q ∈ S.leftSite.pit
  · rw [Pits.flatten_of_mem hl]
    exact ⟨.inl, fun h => h.elim id fun h =>
      absurd (h.1.2.trans hl.2) (S.lo_lt.trans S.lt_hi).not_ge⟩
  rw [Pits.flatten_of_notMem hl]
  by_cases hq : q ∈ S.rightSite.pit
  · exact ⟨fun h => .inr ⟨hq, h⟩, fun h => h.elim
      (fun h => absurd (h ▸ lt_plain_of_mem H hq.1) ht.not_gt) And.right⟩
  · have hq' : q ∉ X.pit := fun h => hl (S.pit_diff_rightSite ▸ ⟨h, hq⟩)
    rw [eq_plain H hq']
    exact ⟨.inl, fun h => h.elim id And.right⟩

/-- From the middle level on the right pits do not matter. -/
theorem flatten_right_iff_of_gt (ht : (c.1 1 (Fin.last (b + 1)).castSucc).1 < t) :
    Pits.flatten (Z.pair S) S.rightSite.pit c.2 q = t ↔ c.2 q = t := by
  by_cases hr : q ∈ S.rightSite.pit
  · have h := lt_middle_of_right H hr
    rw [Pits.flatten_of_mem hr]
    exact iff_of_false (h.2.trans ht).ne (h.1.trans ht).ne
  · rw [Pits.flatten_of_notMem hr]

/-- At the middle level the sheet over the right pits is plain. -/
theorem flatten_left_iff_of_gt (ht : (c.1 1 (Fin.last (b + 1)).castSucc).1 < t) :
    Pits.flatten (Z.pair S) S.leftSite.pit c.2 q = t ↔ (Z.pair S).plain c.2 q = t := by
  by_cases hl : q ∈ S.leftSite.pit
  · rw [Pits.flatten_of_mem hl]
    rfl
  rw [Pits.flatten_of_notMem hl]
  by_cases hq : q ∈ S.rightSite.pit
  · have h := lt_middle_of_right H hq
    exact iff_of_false (h.1.trans ht).ne (h.2.trans ht).ne
  · rw [eq_plain H fun h => hl (S.pit_diff_rightSite ▸ ⟨h, hq⟩)]

/-- At the highest level the sheet is plain. -/
theorem eq_iff_of_top_lt (ht : (c.1 1 (Fin.last (b + 2))).1 < t) :
    c.2 q = t ↔ (Z.pair S).plain c.2 q = t := by
  by_cases hq : q ∈ X.pit
  · have h := lt_top_of_mem H hq
    exact iff_of_false (h.1.trans ht).ne (h.2.trans ht).ne
  · rw [eq_plain H hq]

/-- The sheet over the right pits alone is plain where the plain sheet has not reached the middle
level. -/
theorem flatten_left_eq : Pits.flatten (Z.pair S) S.leftSite.pit c.2 q =
    if (c.1 1 (Fin.last (b + 1)).castSucc).2 < (Z.pair S).plain c.2 q then (Z.pair S).plain c.2 q
      else c.2 q := by
  by_cases hl : q ∈ S.leftSite.pit
  · exact (Pits.flatten_of_mem hl).trans (if_pos (lt_plain_of_left H hl)).symm
  refine (Pits.flatten_of_notMem hl).trans ?_
  by_cases hq : q ∈ X.pit
  · refine (if_neg fun h => ?_).symm
    have h' := (lt_middle_of_right H (S.pit_diff_leftSite.subset ⟨hq, hl⟩)).2
    exact h.not_gt (h'.trans (H.one _ ▸ lt_add_one _))
  · rw [eq_plain H hq, ite_self]

/-- The sheet over the left pits alone is plain where the plain sheet has passed the middle level.
-/
theorem flatten_right_eq : Pits.flatten (Z.pair S) S.rightSite.pit c.2 q =
    if (c.1 1 (Fin.last (b + 1)).castSucc).2 < (Z.pair S).plain c.2 q then c.2 q
      else (Z.pair S).plain c.2 q := by
  by_cases hr : q ∈ S.rightSite.pit
  · have h := (lt_middle_of_right H hr).2
    exact (Pits.flatten_of_mem hr).trans
      (if_neg fun h' => h'.not_gt (h.trans (H.one _ ▸ lt_add_one _))).symm
  refine (Pits.flatten_of_notMem hr).trans ?_
  by_cases hq : q ∈ X.pit
  · exact (if_pos (lt_plain_of_left H (S.pit_diff_rightSite.subset ⟨hq, hr⟩))).symm
  · rw [eq_plain H hq, ite_self]

/-- Up to the middle level the surfaces on the left are where the plain sheet has not reached it. -/
theorem left_iff (ht : t < (c.1 1 (Fin.last (b + 1)).castSucc).2) :
    q ∈ S.leftSite.pit ∧ c.2 q = t ↔
      (c.1 1 (Fin.last (b + 1)).castSucc).2 < (Z.pair S).plain c.2 q ∧ c.2 q = t := by
  refine and_congr_left fun e => ⟨lt_plain_of_left H, fun h => ?_⟩
  by_cases hq : q ∈ X.pit
  · by_contra hl
    have h' := (lt_middle_of_right H (S.pit_diff_leftSite.subset ⟨hq, hl⟩)).2
    exact h.not_gt (h'.trans (H.one _ ▸ lt_add_one _))
  · exact absurd h (eq_plain H hq ▸ e.trans_lt ht).not_gt

/-- Up to the last of the lower levels the surfaces on the right are above the plain sheet where
this has passed the middle level. -/
theorem right_iff (ht : t < (c.1 1 (Fin.last b).castSucc.castSucc).2) :
    q ∈ S.rightSite.pit ∧ c.2 q = t ↔
      ¬ (c.1 1 (Fin.last (b + 1)).castSucc).2 < (Z.pair S).plain c.2 q ∧
        t < (Z.pair S).plain c.2 q ∧ c.2 q = t := by
  rw [← and_assoc]
  refine and_congr_left fun e => ⟨fun h => ⟨fun h' => ?_, ht.trans (lt_plain_of_mem H h.1)⟩,
    fun h => ?_⟩
  · exact h'.not_gt ((lt_middle_of_right H h).2.trans (H.one _ ▸ lt_add_one _))
  · by_cases hq : q ∈ X.pit
    · by_contra hr
      exact h.1 (lt_plain_of_left H (S.pit_diff_rightSite.subset ⟨hq, hr⟩))
    · exact absurd (eq_plain H hq ▸ e) h.2.ne'

end Surface

/-- The two ways to forget the middle and the highest level. -/
theorem levelMap_last_comp (a b : ℕ) (i : Fin 3) :
    (levelMap a (δ (Fin.last (b + 2))) i).comp (levelMap a (δ (Fin.last (b + 1))) i) =
      (levelMap a (δ (Fin.last (b + 1)).castSucc) i).comp
        (levelMap a (δ (Fin.last (b + 1))) i) := by
  have h {b b' b'' : ℕ} (β : ⦋b''⦌ ⟶ ⦋b'⦌) (β' : ⦋b'⦌ ⟶ ⦋b⦌) :
      (levelMap a β' i).comp (levelMap a β i) = levelMap a (β ≫ β') i := by
    fin_cases i <;> rfl
  rw [h, h]
  exact congrArg (levelMap a · i) (SimplexCategory.δ_comp_δ (le_refl (Fin.last (b + 1))))

variable (S) in
/-- Below the middle level the surface over the left pits stands by itself. -/
theorem isRetraction_squeeze : (Z.pair S).IsRetraction
    (levelMap a (δ (Fin.last (b + 2))) 1 (Fin.last (b + 1))) S.leftSite.pit
      fun q => (squeeze S.lo S.mid q.1, q.2) where
  contDiff := ((contDiff_squeeze _ _).comp contDiff_fst).prodMk contDiff_snd
  subset := inter_subset_left
  eq q hq := by
    have h : q.1 < S.lo := (S.split q hq.1).resolve_right
      ((hq.2.trans_lt (S.lo_lt.trans S.lt_hi)).not_gt)
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h)] with p hp
    exact Prod.ext (squeeze_of_le S.lo_lt hp.le) rfl
  mem q hq := by
    have e : levelMap a (δ (Fin.last (b + 2))) 1 (Fin.last (b + 1)) = (Fin.last (b + 1)).castSucc :=
      Fin.succAbove_last_apply _
    rw [e, pair_high_mid]
    rcases le_or_gt q.1 S.lo with h | h
    · rw [squeeze_of_le S.lo_lt h]
      exact ⟨fun h' => hq ⟨h', h⟩, h.trans S.lo_lt.le⟩
    · have h' := squeeze_mem S.lo_lt h.le
      exact ⟨fun h'' => (S.split _ h'').elim h'.1.not_gt (h'.2.trans_lt S.lt_hi).not_gt, h'.2⟩

/-- The points of the plain sheet, of the surfaces on the left and of those on the right. -/
def floorPoints (Z : Stack b) (S : Middle X) (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) : Fin 3 → Prop :=
  ![(Z.pair S).plain h q = t, q ∈ S.leftSite.pit ∧ h q = t, q ∈ S.rightSite.pit ∧ h q = t]

/-- The points of the sheet over the surfaces on the right, and of those on the left. -/
def lowerPoints (Z : Stack b) (S : Middle X) (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) : Fin 2 → Prop :=
  ![Pits.flatten (Z.pair S) S.leftSite.pit h q = t, q ∈ S.leftSite.pit ∧ h q = t]

/-- The points of a plain sheet, and of the surfaces on the left. -/
def rimPoints (Z : Stack b) (S : Middle X) (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) : Fin 2 → Prop :=
  ![(Z.pair S).plain h q = t, q ∈ S.leftSite.pit ∧ h q = t]

section Cells

variable {Zl Zr : Stack b} (hl : Z.IsPiece S.leftSite.pit Zl) (hr : Z.IsPiece S.rightSite.pit Zr)
  (u : Fin (l + 1) → (Z.pair S).space.carrier)

/-- The sheets over the left pits alone. -/
abbrev onLeft (r : Fin (l + 1)) : (Zl.pair S.leftMiddle).space.carrier :=
  (S.isPart_left hl).isPart_pair.map (u r)

/-- The sheets below the middle level, with the right pits alone. -/
abbrev onRight (r : Fin (l + 1)) : (Zr.over S.rightSite).space.carrier :=
  (S.isPart_right hr).map (u r)

/-- The levels below the middle level. -/
abbrev lowerLevels (a b : ℕ) (i : Fin 3) : Fin (steps a b i + 1) →o Fin (steps a (b + 2) i + 1) :=
  (levelMap a (δ (Fin.last (b + 2))) i).comp (levelMap a (δ (Fin.last (b + 1))) i)

/-- The surfaces over the right pits. -/
theorem hasGraph_right : HasGraph (Pits.lower (onRight hr u) (isOver_over hr.isInside))
    (Pits.outer u (lowerLevels a b)).I
      fun _ s q t => q ∈ S.rightSite.pit ∧ ((Z.pair S).space.mix u s).1.2 q = t :=
  (S.isPart_right hr).hasGraph_lower u (isOver_over hr.isInside)

/-- The surfaces over the left pits. -/
theorem hasGraph_left : HasGraph (Pits.lower (fun r => (S.leftMiddle.isPart_over hl.isInside).map
      (onLeft hl u r)) (isOver_over hl.isInside)) (Pits.outer u (lowerLevels a b)).I
        fun _ s q t => q ∈ S.leftSite.pit ∧ ((Z.pair S).space.mix u s).1.2 q = t := by
  have h := (S.leftMiddle.isPart_over hl.isInside).hasGraph_lower (onLeft hl u)
    (isOver_over hl.isInside)
  have e : Pits.outer (onLeft hl u) (fun i => (levelMap a (δ (Fin.last (b + 1)).castSucc) i).comp
      (levelMap a (δ (Fin.last (b + 1))) i)) = Pits.outer u (lowerLevels a b) := by
    refine ((S.isPart_left hl).isPart_pair.outer_map u _).trans (congrArg (Pits.outer u) ?_)
    exact funext fun i => (levelMap_last_comp a b i).symm
  rw [e] at h
  refine h.congr fun _ s x t _ => and_congr_right fun hq => Eq.congr_left ?_
  exact ((S.isPart_left hl).isPart_pair.mix_map u s _).trans
    (Pits.flatten_of_notMem fun h => h.2 hq)

theorem lowerLevels_last (a b : ℕ) :
    lowerLevels a b 1 (Fin.last b) = (Fin.last b).castSucc.castSucc :=
  (congrArg _ (Fin.succAbove_last_apply (Fin.last b))).trans (Fin.succAbove_last_apply _)

/-- The levels of a box below the middle level. -/
theorem lt_of_mem_lowerLevels {s : ExtSimplex l} {t : Fin 3 → ℝ}
    (ht : (t, s) ∈ boxFamily (Pits.outer u (lowerLevels a b)).I) :
    t 1 < (((Z.pair S).space.mix u s).1.1 1 (Fin.last b).castSucc.castSucc).2 :=
  lowerLevels_last a b ▸ (ht 1).2

/-- The plain sheet, the surfaces on the left and those on the right. -/
def floorFamily : PlanarFamily 3 (steps a b) l :=
  join (I := (Pits.outer u (lowerLevels a b)).I)
    ![(Pits.outer u (lowerLevels a b)).toFamily,
      Pits.lower (fun r => (S.leftMiddle.isPart_over hl.isInside).map (onLeft hl u r))
        (isOver_over hl.isInside), Pits.lower (onRight hr u) (isOver_over hr.isInside)]
    (E := fun β s q t => floorPoints Z S ((Z.pair S).space.mix u s).1.2 q t β)
    (fun
      | 0 => Pits.hasGraph_outer u _
      | 1 => hasGraph_left hl u
      | 2 => hasGraph_right hr u)
    fun β β' s x t hβ ht h h' => by
      have H : (Z.pair S).IsSurface ((Z.pair S).space.mix u s).1 := ((Z.pair S).space.mix u s).2
      fin_cases β <;> fin_cases β' <;> try exact absurd hβ (by decide)
      · exact (lt_of_mem_lowerLevels u ht).not_gt (h ▸ lt_plain_of_mem H h'.1.1)
      · exact (lt_of_mem_lowerLevels u ht).not_gt (h ▸ lt_plain_of_mem H h'.1.1)
      · exact (S.lo_lt.trans S.lt_hi).not_ge (h'.1.2.trans h.1.2)

/-- The levels up to the middle level. -/
abbrev middleLevels (a b : ℕ) (i : Fin 3) :
    Fin (steps a (b + 1) i + 1) →o Fin (steps a (b + 2) i + 1) :=
  levelMap a (δ (Fin.last (b + 2))) i

theorem middleLevels_last (a b : ℕ) :
    middleLevels a b 1 (Fin.last (b + 1)) = (Fin.last (b + 1)).castSucc :=
  Fin.succAbove_last_apply _

theorem lt_of_mem_middleLevels {s : ExtSimplex l} {t : Fin 3 → ℝ}
    (ht : (t, s) ∈ boxFamily (Pits.outer u (middleLevels a b)).I) :
    t 1 < (((Z.pair S).space.mix u s).1.1 1 (Fin.last (b + 1)).castSucc).2 :=
  middleLevels_last a b ▸ (ht 1).2

/-- The sheet over the right pits alone. -/
theorem hasGraph_onRight : HasGraph ((Zr.over S.rightSite).space.simplex (onRight hr u))
    (Pits.outer u (middleLevels a b)).I fun _ s q t =>
      Pits.flatten (Z.pair S) S.leftSite.pit ((Z.pair S).space.mix u s).1.2 q = t := by
  have h := (S.isPart_right hr).hasGraph u
  rwa [show (Z.pair S).pit \ (Zr.over S.rightSite).pit = S.leftSite.pit from
    S.pit_diff_rightSite] at h

/-- The sheet over the left pits alone. -/
theorem hasGraph_onLeft : HasGraph ((Zl.pair S.leftMiddle).space.simplex (onLeft hl u))
    ((Z.pair S).space.cuts u) fun _ s q t =>
      Pits.flatten (Z.pair S) S.rightSite.pit ((Z.pair S).space.mix u s).1.2 q = t := by
  have h := (S.isPart_left hl).isPart_pair.hasGraph u
  rwa [show (Z.pair S).pit \ (Zl.pair S.leftMiddle).pit = S.rightSite.pit from
    S.pit_diff_leftSite] at h

/-- The sheet over the surfaces on the right, and those on the left. -/
def lowerFamily : PlanarFamily 2 (steps a (b + 1)) l :=
  join (I := (Pits.outer u (middleLevels a b)).I)
    ![(Zr.over S.rightSite).space.simplex (onRight hr u), Pits.inner u _ (isRetraction_squeeze S)]
    (E := fun β s q t => lowerPoints Z S ((Z.pair S).space.mix u s).1.2 q t β)
    (fun
      | 0 => hasGraph_onRight hr u
      | 1 => Pits.hasGraph_inner u (middleLevels a b) (isRetraction_squeeze S))
    fun β β' s x t hβ ht h h' => by
      fin_cases β <;> fin_cases β' <;> try exact absurd hβ (by decide)
      exact (lt_of_mem_middleLevels u ht).not_gt (h ▸ (lt_plain_of_left
        ((Z.pair S).space.mix u s).2 h'.1).trans_eq (Pits.flatten_of_mem h'.1).symm)

/-- A plain sheet, and the surfaces on the left. -/
def rimFamily : PlanarFamily 2 (steps a (b + 1)) l :=
  join (I := (Pits.outer u (middleLevels a b)).I)
    ![(Pits.outer u (middleLevels a b)).toFamily, Pits.inner u _ (isRetraction_squeeze S)]
    (E := fun β s q t => rimPoints Z S ((Z.pair S).space.mix u s).1.2 q t β)
    (fun
      | 0 => Pits.hasGraph_outer u _
      | 1 => Pits.hasGraph_inner u (middleLevels a b) (isRetraction_squeeze S))
    fun β β' s x t hβ ht h h' => by
      fin_cases β <;> fin_cases β' <;> try exact absurd hβ (by decide)
      exact (lt_of_mem_middleLevels u ht).not_gt
        (h ▸ lt_plain_of_left ((Z.pair S).space.mix u s).2 h'.1)

theorem hasGraph_floorFamily : HasGraph (floorFamily hl hr u) (Pits.outer u (lowerLevels a b)).I
    fun β s q t => floorPoints Z S ((Z.pair S).space.mix u s).1.2 q t β :=
  hasGraph_join _ _ _

theorem hasGraph_lowerFamily : HasGraph (lowerFamily hr u) (Pits.outer u (middleLevels a b)).I
    fun β s q t => lowerPoints Z S ((Z.pair S).space.mix u s).1.2 q t β :=
  hasGraph_join _ _ _

theorem hasGraph_rimFamily : HasGraph (rimFamily u) (Pits.outer u (middleLevels a b)).I
    fun β s q t => rimPoints Z S ((Z.pair S).space.mix u s).1.2 q t β :=
  hasGraph_join _ _ _

/-- **Families of sheets over a surface with a middle level.** -/
def pairCell : PairCell a b l where
  floor := (floorFamily hl hr u).toTuple
  lower := (lowerFamily hr u).toTuple
  sheet := ((Z.pair S).space.simplex u).toTuple
  rim := (rimFamily u).toTuple
  side := ((Zl.pair S.leftMiddle).space.simplex (onLeft hl u)).toTuple
  lower_floor := by
    refine (PlanarFamily.toTuple_reindex _ _).trans ((hasGraph_floorFamily hl hr u).gamma_eq
      ((hasGraph_lowerFamily hr u).reindex _) fun j s x t ht => ?_).symm
    have H : (Z.pair S).IsSurface ((Z.pair S).space.mix u s).1 := ((Z.pair S).space.mix u s).2
    fin_cases j
    · refine (flatten_left_iff H (lt_of_mem_lowerLevels u ht)).trans ?_
      simp [Fin.exists_fin_succ, ofFun, floorPoints]
    · simp [Fin.exists_fin_succ, ofFun, floorPoints, lowerPoints]
  sheet_lower := by
    refine (PlanarFamily.toTuple_reindex _ _).trans ((hasGraph_lowerFamily hr u).gamma_eq
      ((Pits.hasGraph_simplex u).reindex _) fun j s x t ht => ?_).symm
    have H : (Z.pair S).IsSurface ((Z.pair S).space.mix u s).1 := ((Z.pair S).space.mix u s).2
    fin_cases j
    refine (eq_iff_of_lt_middle H (lt_of_mem_middleLevels u ht)).trans ?_
    simp [Fin.exists_fin_succ, ofFun, lowerPoints]
  rim_lower := by
    have h := Pits.hasGraph_inner u (middleLevels a b) (isRetraction_squeeze S)
    refine ((hasGraph_rimFamily u).gamma_eq h fun j s x t ht => ?_).trans
      ((hasGraph_lowerFamily hr u).gamma_eq h fun j s x t ht => ?_).symm
    · fin_cases j
      simp [Fin.exists_fin_succ, ofFun, rimPoints]
    · fin_cases j
      simp [Fin.exists_fin_succ, ofFun, lowerPoints]
  rim_last := by
    refine (PlanarFamily.toTuple_reindex _ _).trans (Eq.trans (((hasGraph_rimFamily u).reindex
      _).toTuple_eq ((hasGraph_lowerFamily hr u).reindex _) fun j s x t ht => ?_)
        (PlanarFamily.toTuple_reindex _ _).symm)
    have H : (Z.pair S).IsSurface ((Z.pair S).space.mix u s).1 := ((Z.pair S).space.mix u s).2
    fin_cases j
    · exact (flatten_left_iff_of_gt H (middleLevels_last a b ▸ (ht 1).1)).symm
    · rfl
  side_rim := by
    refine (PlanarFamily.toTuple_reindex _ _).trans ((hasGraph_rimFamily u).gamma_eq
      ((hasGraph_onLeft hl u).reindex _) fun j s x t ht => ?_).symm
    have H : (Z.pair S).IsSurface ((Z.pair S).space.mix u s).1 := ((Z.pair S).space.mix u s).2
    fin_cases j
    refine (flatten_right_iff H (lt_of_mem_middleLevels u ht)).trans ?_
    simp [Fin.exists_fin_succ, ofFun, rimPoints]
  side_last := by
    refine (PlanarFamily.toTuple_reindex _ _).trans (Eq.trans (((hasGraph_onLeft hl u).reindex
      _).toTuple_eq ((Pits.hasGraph_simplex u).reindex _) fun j s x t ht => ?_)
        (PlanarFamily.toTuple_reindex _ _).symm)
    have H : (Z.pair S).IsSurface ((Z.pair S).space.mix u s).1 := ((Z.pair S).space.mix u s).2
    have e : levelMap a (lastEdge (b + 1)) 1 0 = (Fin.last (b + 1)).castSucc := rfl
    exact flatten_right_iff_of_gt H (e ▸ (ht 1).1)
  floor_line := by
    have h := (hasGraph_floorFamily hl hr u).gamma_eq (Pits.hasGraph_outer u (lowerLevels a b))
      (f := (ofFun (m' := 1) ![1, 0, 0]).hom.toFun) fun j s x t ht => by
        fin_cases j
        simp [Fin.exists_fin_succ, ofFun, floorPoints]
    exact h ▸ isPlain_toTuple (a := a) (b := b) _
  lower_top := by
    have h := (hasGraph_lowerFamily hr u).gamma_eq (hasGraph_onRight hr u)
      (f := (ofFun (m' := 1) ![1, 0]).hom.toFun) fun j s x t ht => by
        fin_cases j
        simp [Fin.exists_fin_succ, ofFun, lowerPoints]
    refine h ▸ Pits.isPlain_of_hasGraph u (hasGraph_onRight hr u) _ fun j s x t ht => ?_
    have H : (Z.pair S).IsSurface ((Z.pair S).space.mix u s).1 := ((Z.pair S).space.mix u s).2
    fin_cases j
    exact (flatten_left_iff_of_gt H (middleLevels_last a b ▸ (ht 1).1)).trans
      (and_iff_right rfl).symm
  sheet_top := by
    refine Pits.isPlain_of_hasGraph u (g := fun _ => OrderHom.id) (Pits.hasGraph_simplex u) _
      fun j s x t ht => ?_
    have H : (Z.pair S).IsSurface ((Z.pair S).space.mix u s).1 := ((Z.pair S).space.mix u s).2
    fin_cases j
    exact (eq_iff_of_top_lt H (ht 1).1).trans (and_iff_right rfl).symm
  rim_line := by
    have h := (hasGraph_rimFamily u).gamma_eq (Pits.hasGraph_outer u (middleLevels a b))
      (f := (ofFun (m' := 1) ![1, 0]).hom.toFun) fun j s x t ht => by
        fin_cases j
        simp [Fin.exists_fin_succ, ofFun, rimPoints]
    exact h ▸ isPlain_toTuple (a := a) (b := b + 1) _
  floor_wall v := by
    refine Pits.isPlain_of_hasGraph u (hasGraph_floorFamily hl hr u) _ fun j s x t ht => ?_
    have H : (Z.pair S).IsSurface ((Z.pair S).space.mix u s).1 := ((Z.pair S).space.mix u s).2
    have hq : (x, t 0) ∉ X.pit := H.notMem ⟨(ht 0).1.le, (ht 0).2.le⟩
    fin_cases j
    · exact (and_iff_right rfl).symm
    · exact iff_of_false (fun h => hq h.1.1) fun h => absurd h.1 (by decide)
    · exact iff_of_false (fun h => hq h.1.1) fun h => absurd h.1 (by decide)
  lower_wall v := by
    refine Pits.isPlain_of_hasGraph u (hasGraph_lowerFamily hr u) _ fun j s x t ht => ?_
    have H : (Z.pair S).IsSurface ((Z.pair S).space.mix u s).1 := ((Z.pair S).space.mix u s).2
    have hq : (x, t 0) ∉ X.pit := H.notMem ⟨(ht 0).1.le, (ht 0).2.le⟩
    fin_cases j
    · refine (Eq.congr_left ?_).trans (and_iff_right rfl).symm
      exact (Pits.flatten_of_notMem fun h => hq h.1).trans (eq_plain H hq)
    · exact iff_of_false (fun h => hq h.1.1) fun h => absurd h.1 (by decide)
  sheet_wall v := by
    refine Pits.isPlain_of_hasGraph u (g := fun _ => OrderHom.id) (Pits.hasGraph_simplex u) _
      fun j s x t ht => ?_
    have H : (Z.pair S).IsSurface ((Z.pair S).space.mix u s).1 := ((Z.pair S).space.mix u s).2
    have hq : (x, t 0) ∉ X.pit := H.notMem ⟨(ht 0).1.le, (ht 0).2.le⟩
    fin_cases j
    exact (Eq.congr_left (eq_plain H hq)).trans (and_iff_right rfl).symm
  rim_wall v := by
    refine Pits.isPlain_of_hasGraph u (hasGraph_rimFamily u) _ fun j s x t ht => ?_
    have H : (Z.pair S).IsSurface ((Z.pair S).space.mix u s).1 := ((Z.pair S).space.mix u s).2
    have hq : (x, t 0) ∉ X.pit := H.notMem ⟨(ht 0).1.le, (ht 0).2.le⟩
    fin_cases j
    · exact (and_iff_right rfl).symm
    · exact iff_of_false (fun h => hq h.1.1) fun h => absurd h.1 (by decide)
  side_wall v := by
    refine Pits.isPlain_of_hasGraph u (g := fun _ => OrderHom.id) (hasGraph_onLeft hl u) _
      fun j s x t ht => ?_
    have H : (Z.pair S).IsSurface ((Z.pair S).space.mix u s).1 := ((Z.pair S).space.mix u s).2
    have hq : (x, t 0) ∉ X.pit := H.notMem ⟨(ht 0).1.le, (ht 0).2.le⟩
    fin_cases j
    refine (Eq.congr_left ?_).trans (and_iff_right rfl).symm
    exact (Pits.flatten_of_notMem fun h => hq h.1).trans (eq_plain H hq)

end Cells

end Stack

end AdditionalLemmas.CircleCore

end
