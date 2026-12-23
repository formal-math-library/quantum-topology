/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Labels.PlanarColumns

/-!
# Parts of sheets over two families of surfaces

Between selected lines and levels a sheet over two families of surfaces is a sheet of the same kind.
Over each of the two families alone, and over both together, it is a sheet over one surface.

## Main results

* `AdditionalLemmas.CircleCore.Middle.IsPart.reindex_floor` and so on: selected lines and levels.
* `AdditionalLemmas.CircleCore.Stack.gamma_floor_both`, `AdditionalLemmas.CircleCore.Stack.gamma_floor_right`,
  `AdditionalLemmas.CircleCore.Stack.reindex_rim_left` and the sheets: the families alone and together.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion Set
open SegalGamma (ofFun)
open SimplexCategory (δ)
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

namespace Pits

/-- **Faces of families** whose points depend on the sheet alone. -/
theorem spatial_eq {a b l l' m : ℕ} {k : Fin 3 → ℕ} {G : Pits (steps a (b + 1))}
    (u : Fin (l + 1) → G.space.carrier) {ι : Fin (l' + 1) → Fin (l + 1)} (hι : ι.Injective)
    {g : ∀ i, Fin (k i + 1) →o Fin (steps a (b + 1) i + 1)} {P : PlanarFamily m k l}
    {P' : PlanarFamily m k l'} {E : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ → Fin m → Prop}
    (h : HasGraph P (outer u g).I fun β s q t => E (G.space.mix u s).1.2 q t β)
    (h' : HasGraph P' (outer (u ∘ ι) g).I fun β s q t => E (G.space.mix (u ∘ ι) s).1.2 q t β) :
    StableStrTuple.spatial ι P.toTuple = P'.toTuple := by
  have e := h.spatial ι
  rw [show (fun i => ((outer u g).I i).spatial ι) = (outer (u ∘ ι) g).I from
    congrArg Sheet.I (spatial_outer u hι g)] at e
  refine (PlanarFamily.toTuple_spatial _ _).trans (e.toTuple_eq h' fun β s x t _ => ?_)
  rw [show G.space.mix u (ExtSimplex.map ι s) = G.space.mix (u ∘ ι) s from
    Subtype.ext (ExtSimplex.sum_mixWeight_pushforward hι s.1 fun i => (u i).1)]

variable {k k' k₁ k₁' : Fin 3 → ℕ} {l m : ℕ} {G : Pits k} {G' : Pits k'}
  {g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)}

/-- The members of a family of parts are parts. -/
theorem IsPart.mix_eq (hG : G.IsPart g G') (u : Fin (l + 1) → G.space.carrier) (s : ExtSimplex l) :
    G'.space.mix (fun r => hG.map (u r)) s = hG.map (G.space.mix u s) :=
  Subtype.ext (Prod.ext (funext fun i => funext fun j => Prod.ext
    (congrArg (fun I : IntSimplex (k' i) l => I.a j s) (congrFun (hG.cuts_map u) i))
    (congrArg (fun I : IntSimplex (k' i) l => I.b j s) (congrFun (hG.cuts_map u) i)))
      (funext fun q => hG.mix_map u s q))

/-- The plain sheet of a part is the same. -/
theorem IsPart.plain_map (hG : G.IsPart g G') (c : G.space.carrier) (q : ℝ × ℝ) :
    G'.plain (hG.map c).1.2 q = G.plain c.1.2 q := by
  rw [plain, plain, (hG.slope_map c).1, (hG.slope_map c).2]

/-- **Parts of families** whose points depend on the sheet alone. -/
theorem IsPart.reindex_eq (hG : G.IsPart g G') (u : Fin (l + 1) → G.space.carrier)
    {g₁ : ∀ i, Fin (k₁ i + 1) →o Fin (k i + 1)} {g₁' : ∀ i, Fin (k₁' i + 1) →o Fin (k' i + 1)}
    {g₀ : ∀ i, Fin (k₁' i + 1) →o Fin (k₁ i + 1)}
    (hg : ∀ i, (g₁ i).comp (g₀ i) = (g i).comp (g₁' i)) {P : PlanarFamily m k₁ l}
    {P' : PlanarFamily m k₁' l} {E E' : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ → Fin m → Prop}
    (h : HasGraph P (outer u g₁).I fun β s q t => E (G.space.mix u s).1.2 q t β)
    (h' : HasGraph P' (outer (fun r => hG.map (u r)) g₁').I
      fun β s q t => E' (G'.space.mix (fun r => hG.map (u r)) s).1.2 q t β)
    (hE : ∀ (c : G.space.carrier) q t,
      (∀ i : Fin 2, ![q.2, t] i ∈ Ioo ((hG.map c).1.1 i.castSucc (g₁' i.castSucc 0)).1
        ((hG.map c).1.1 i.castSucc (g₁' i.castSucc (Fin.last _))).2) →
          ∀ β, E c.1.2 q t β ↔ E' (hG.map c).1.2 q t β) :
    StableStrTuple.reindex g₀ P.toTuple = P'.toTuple := by
  have e := h.reindex g₀
  rw [show (fun i => ((outer u g₁).I i).reindex (g₀ i)) = (outer (fun r => hG.map (u r)) g₁').I from
    (congrArg (fun g => (outer u g).I) (funext hg)).trans
      (congrArg Sheet.I (hG.outer_map u g₁').symm)] at e
  refine (PlanarFamily.toTuple_reindex _ _).trans (e.toTuple_eq h' fun β s x t ht => ?_)
  rw [hG.mix_eq]
  refine hE _ _ _ (fun i => ?_) β
  rw [← hG.mix_eq]
  fin_cases i
  · exact ht 0
  · exact ht 1

/-- **Unions of members** of a part of a family. -/
theorem IsPart.gamma_eq {m' : ℕ} (hG : G.IsPart g G') (u : Fin (l + 1) → G.space.carrier)
    {g₁ : ∀ i, Fin (k₁ i + 1) →o Fin (k i + 1)} {g₁' : ∀ i, Fin (k₁ i + 1) →o Fin (k' i + 1)}
    (hg : ∀ i, g₁ i = (g i).comp (g₁' i)) {P : PlanarFamily m k₁ l} {P' : PlanarFamily m' k₁ l}
    {E : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ → Fin m → Prop} {E' : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ → Fin m' → Prop}
    (h : HasGraph P (outer u g₁).I fun β s q t => E (G.space.mix u s).1.2 q t β)
    (h' : HasGraph P' (outer (fun r => hG.map (u r)) g₁').I
      fun β s q t => E' (G'.space.mix (fun r => hG.map (u r)) s).1.2 q t β)
    {f : Fin (m + 1) → Fin (m' + 1)}
    (hE : ∀ (c : G.space.carrier) q t j,
      (E' (hG.map c).1.2 q t j ↔ ∃ β : Fin m, f β.succ = j.succ ∧ E c.1.2 q t β)) :
    P.toTuple.gamma f = P'.toTuple := by
  rw [show (outer u g₁).I = (outer (fun r => hG.map (u r)) g₁').I from
    (congrArg (fun g => (outer u g).I) (funext hg)).trans
      (congrArg Sheet.I (hG.outer_map u g₁').symm)] at h
  refine h.gamma_eq h' fun j s x t _ => ?_
  rw [hG.mix_eq]
  exact hE _ _ _ j

section Congr

variable {G₁ : Pits k} {u : Fin (l + 1) → G.space.carrier} {u₁ : Fin (l + 1) → G₁.space.carrier}
  (h : ∀ r, (u r).1 = (u₁ r).1)

include h

theorem mix_congr (s : ExtSimplex l) : (G.space.mix u s).1 = (G₁.space.mix u₁ s).1 := by
  change ∑ r, ExtSimplex.mixWeight r s.1 • (u r).1 = ∑ r, ExtSimplex.mixWeight r s.1 • (u₁ r).1
  exact Finset.sum_congr rfl fun r _ => congrArg _ (h r)

/-- **Families of the same sheets with other pits.** -/
theorem toTuple_congr {g₁ : ∀ i, Fin (k₁ i + 1) →o Fin (k i + 1)} {P P' : PlanarFamily m k₁ l}
    {E E' : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ → Fin m → Prop}
    (hP : HasGraph P (outer u g₁).I fun β s q t => E (G.space.mix u s).1.2 q t β)
    (hP' : HasGraph P' (outer u₁ g₁).I fun β s q t => E' (G₁.space.mix u₁ s).1.2 q t β)
    (hE : ∀ c, G.IsSurface c → G₁.IsSurface c → ∀ q, ∀ t < (c.1 1 (g₁ 1 (Fin.last _))).2,
      ∀ β, E c.2 q t β ↔ E' c.2 q t β) : P.toTuple = P'.toTuple := by
  have e : (outer u₁ g₁).I = (outer u g₁).I := funext fun i => IntSimplex.ext
    (funext fun j => funext fun s => congrArg (fun c => (c.1 i (g₁ i j)).1) (mix_congr h s).symm)
    (funext fun j => funext fun s => congrArg (fun c => (c.1 i (g₁ i j)).2) (mix_congr h s).symm)
  refine hP.toTuple_eq (e ▸ hP') fun β s x t ht => ?_
  have H : G.IsSurface (G.space.mix u s).1 := (G.space.mix u s).2
  have H₁ : G₁.IsSurface (G₁.space.mix u₁ s).1 := (G₁.space.mix u₁ s).2
  rw [← mix_congr h] at H₁ ⊢
  exact hE _ H H₁ _ _ (ht 1).2 β

end Congr

/-- The points of a plain sheet, and of what is in the pits. -/
def floorPoints (G : Pits k) (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) : Fin 2 → Prop :=
  ![G.plain h q = t, q ∈ G.pit ∧ h q = t]

/-- The points of the lower part of a sheet with wells. -/
theorem hasGraph_floor {a b : ℕ} {G : Pits (steps a (b + 1))} (hG : G.IsWell) {M : ℝ × ℝ → ℝ}
    (hM : G.IsOver M) (v : Fin (l + 1) → G.space.carrier) :
    HasGraph (floor hG v (N := lower v hM) rfl (hM.isIn_lower v)) (line v).I
      fun β s q t => G.floorPoints (G.space.mix v s).1.2 q t β := by
  have h : HasGraph (lower v hM) (line v).I
    fun _ s q t => q ∈ G.pit ∧ (G.space.mix v s).1.2 q = t := ⟨rfl, fun _ _ _ _ ht => hM.isIn v ht⟩
  exact (hasGraph_beside _ _ (hasGraph_outer v _) h).congr fun β s x t _ => by fin_cases β <;> rfl

end Pits

namespace Stack

variable {a b l l' : ℕ} {X : Site a} {S : Middle X} {Z Zl Zr : Stack b}
  (hl : Z.IsPiece S.leftSite.pit Zl) (hr : Z.IsPiece S.rightSite.pit Zr)
  (u : Fin (l + 1) → (Z.pair S).space.carrier)

section Spatial

variable {ι : Fin (l' + 1) → Fin (l + 1)} (hι : ι.Injective)

include hι

theorem spatial_floor : StableStrTuple.spatial ι (pairCell hl hr u).floor =
    (pairCell hl hr (u ∘ ι)).floor :=
  Pits.spatial_eq u hι (hasGraph_floorFamily hl hr u) (hasGraph_floorFamily hl hr (u ∘ ι))

theorem spatial_lower : StableStrTuple.spatial ι (pairCell hl hr u).lower =
    (pairCell hl hr (u ∘ ι)).lower :=
  Pits.spatial_eq u hι (hasGraph_lowerFamily hr u) (hasGraph_lowerFamily hr (u ∘ ι))

theorem spatial_sheet : StableStrTuple.spatial ι (pairCell hl hr u).sheet =
    (pairCell hl hr (u ∘ ι)).sheet :=
  (Z.pair S).space.toTuple_simplex_spatial u hι

theorem spatial_rim : StableStrTuple.spatial ι (pairCell hl hr u).rim =
    (pairCell hl hr (u ∘ ι)).rim :=
  Pits.spatial_eq u hι (hasGraph_rimFamily u) (hasGraph_rimFamily (u ∘ ι))

theorem spatial_side : StableStrTuple.spatial ι (pairCell hl hr u).side =
    (pairCell hl hr (u ∘ ι)).side :=
  (Zl.pair S.leftMiddle).space.toTuple_simplex_spatial (onLeft hl u) hι

end Spatial

/-- **The same sheets with other pits**, over other surfaces and with other middle levels. -/
theorem pairCell_congr {X' : Site a} {S' : Middle X'} {Z' Zl' Zr' : Stack b}
    (hl' : Z'.IsPiece S'.leftSite.pit Zl') (hr' : Z'.IsPiece S'.rightSite.pit Zr')
    (hR : X.R = X'.R) {u' : Fin (l + 1) → (Z'.pair S').space.carrier}
    (h : ∀ r, (u r).1 = (u' r).1) : pairCell hl hr u = pairCell hl' hr' u' := by
  have hp (w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : (Z.pair S).plain w q = (Z'.pair S').plain w q := by
    rw [Pits.plain, Pits.plain, Pits.position, Pits.position, Pits.slope, Pits.slope,
      show (Z.pair S).R = (Z'.pair S').R from hR]
  have hm {c : (∀ i : Fin 3, Fin (steps a (b + 2) i + 1) → ℝ × ℝ) × (ℝ × ℝ → ℝ)}
      (H : (Z.pair S).IsSurface c) {t : ℝ} (ht : t < (c.1 1 (Fin.last b).castSucc.castSucc).2) :
      t < (c.1 1 (Fin.last (b + 1)).castSucc).2 :=
    ht.trans_le (H.mono_one (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _))).2
  refine PairCell.ext ?_ ?_ ?_ ?_ ?_
  · refine Pits.toTuple_congr h (hasGraph_floorFamily hl hr u) (hasGraph_floorFamily hl' hr' u')
      fun c H H' q t ht β => ?_
    replace ht : t < (c.1 1 (Fin.last b).castSucc.castSucc).2 := lowerLevels_last a b ▸ ht
    fin_cases β
    · exact Eq.congr_left (hp _ _)
    · exact (left_iff H (hm H ht)).trans (hp c.2 q ▸ (left_iff H' (hm H ht)).symm)
    · exact (right_iff H ht).trans (hp c.2 q ▸ (right_iff H' ht).symm)
  · refine Pits.toTuple_congr h (hasGraph_lowerFamily hr u) (hasGraph_lowerFamily hr' u')
      fun c H H' q t ht β => ?_
    replace ht : t < (c.1 1 (Fin.last (b + 1)).castSucc).2 := middleLevels_last a b ▸ ht
    fin_cases β
    · exact Eq.congr_left ((flatten_left_eq H).trans (hp c.2 q ▸ (flatten_left_eq H').symm))
    · exact (left_iff H ht).trans (hp c.2 q ▸ (left_iff H' ht).symm)
  · exact Pits.toTuple_congr (g₁ := fun _ => OrderHom.id) h (E := fun h q t _ => h q = t)
      (E' := fun h q t _ => h q = t) (Pits.hasGraph_simplex u) (Pits.hasGraph_simplex u')
      fun _ _ _ _ _ _ _ => Iff.rfl
  · refine Pits.toTuple_congr h (hasGraph_rimFamily u) (hasGraph_rimFamily u')
      fun c H H' q t ht β => ?_
    replace ht : t < (c.1 1 (Fin.last (b + 1)).castSucc).2 := middleLevels_last a b ▸ ht
    fin_cases β
    · exact Eq.congr_left (hp _ _)
    · exact (left_iff H ht).trans (hp c.2 q ▸ (left_iff H' ht).symm)
  · exact Pits.toTuple_congr (g₁ := fun _ => OrderHom.id) h
      (E := fun h q t _ => Pits.flatten (Z.pair S) S.rightSite.pit h q = t)
      (E' := fun h q t _ => Pits.flatten (Z'.pair S') S'.rightSite.pit h q = t)
      (hasGraph_onLeft hl u) (hasGraph_onLeft hl' u') fun c H H' q _ _ _ =>
        Eq.congr_left ((flatten_right_eq H).trans (hp c.2 q ▸ (flatten_right_eq H').symm))

/-- **The sheet over all surfaces**: its lower part. -/
theorem gamma_floor_both (hZ : Z.IsInside X.pit) :
    StableStrTuple.gamma (ofFun (m' := 2) ![1, 2, 2]).hom.toFun (pairCell hl hr u).floor =
      (cell hZ fun r => (S.isPart_over hZ).map (u r)).floor := by
  refine (S.isPart_over hZ).gamma_eq u (levelMap_last_comp a b) (hasGraph_floorFamily hl hr u)
    (Pits.hasGraph_floor (Z.isWell_over X) (isOver_over hZ) _) fun c q t j => ?_
  have hq : ((S.isPart_over hZ).map c).1.2 q = c.1.2 q := Pits.flatten_of_notMem fun e => e.2 e.1
  fin_cases j
  · simp [Fin.exists_fin_succ, ofFun, floorPoints, Pits.floorPoints,
      (S.isPart_over hZ).plain_map c q]
  · simp [Fin.exists_fin_succ, ofFun, floorPoints, Pits.floorPoints, hq, ← or_and_right]
    exact fun _ => (S.union_pit ▸ Iff.rfl : q ∈ X.pit ↔ _)

/-- **The sheet over all surfaces.** -/
theorem reindex_sheet_both (hZ : Z.IsInside X.pit) :
    StableStrTuple.reindex (levelMap a (δ (Fin.last (b + 1)).castSucc)) (pairCell hl hr u).sheet =
      (cell hZ fun r => (S.isPart_over hZ).map (u r)).sheet :=
  (S.isPart_over hZ).toTuple_reindex u fun _ hq hq' => absurd hq hq'

/-- **The sheet over the surfaces on the right**: its lower part. -/
theorem gamma_floor_right :
    StableStrTuple.gamma (ofFun (m' := 2) ![1, 0, 2]).hom.toFun (pairCell hl hr u).floor =
      (cell hr.isInside (onRight hr u)).floor := by
  refine (S.isPart_right hr).gamma_eq u (fun _ => rfl) (hasGraph_floorFamily hl hr u)
    (Pits.hasGraph_floor (Zr.isWell_over S.rightSite) (isOver_over hr.isInside) _) fun c q t j => ?_
  fin_cases j
  · simp [Fin.exists_fin_succ, ofFun, floorPoints, Pits.floorPoints,
      (S.isPart_right hr).plain_map c q]
  · simp [Fin.exists_fin_succ, ofFun, floorPoints, Pits.floorPoints]
    exact and_congr_right fun hq => Eq.congr_left (Pits.flatten_of_notMem fun e => e.2 hq)

/-- **The sheet over the surfaces on the right.** -/
theorem gamma_lower_right :
    StableStrTuple.gamma (ofFun (m' := 1) ![1, 0]).hom.toFun (pairCell hl hr u).lower =
      (cell hr.isInside (onRight hr u)).sheet :=
  (hasGraph_lowerFamily hr u).gamma_eq (hasGraph_onRight hr u) fun j s x t ht => by
    fin_cases j
    simp [Fin.exists_fin_succ, ofFun, lowerPoints]

/-- **The sheet over the surfaces on the left**: its lower part. -/
theorem reindex_rim_left :
    StableStrTuple.reindex (levelMap a (δ (Fin.last (b + 1)))) (pairCell hl hr u).rim =
      (cell hl.isInside fun r =>
        (S.leftMiddle.isPart_over hl.isInside).map (onLeft hl u r)).floor := by
  have hP := (S.isPart_left hl).isPart_pair
  have h : HasGraph (rimFamily u) (Pits.outer (onLeft hl u) (middleLevels a b)).I fun β s q t =>
      rimPoints Zl S.leftMiddle ((Zl.pair S.leftMiddle).space.mix (onLeft hl u) s).1.2 q t β := by
    have e := hasGraph_rimFamily u
    rw [show (Pits.outer u (middleLevels a b)).I = (Pits.outer (onLeft hl u) (middleLevels a b)).I
      from congrArg Sheet.I (hP.outer_map u (middleLevels a b)).symm] at e
    refine e.congr fun β s x t _ => ?_
    rw [hP.mix_eq]
    fin_cases β
    · exact Eq.congr_left (hP.plain_map _ _).symm
    · exact ⟨fun h => ⟨⟨h.1, h.1.2⟩, (Pits.flatten_of_notMem fun e => e.2 h.1).trans h.2⟩,
        fun h => ⟨h.1.1, (Pits.flatten_of_notMem fun e => e.2 h.1.1).symm.trans h.2⟩⟩
  refine (S.leftMiddle.isPart_over hl.isInside).reindex_eq (onLeft hl u) (levelMap_last_comp a b)
    h (Pits.hasGraph_floor (Zl.isWell_over S.leftSite) (isOver_over hl.isInside) _)
      fun c q t _ β => ?_
  fin_cases β
  · exact Eq.congr_left ((S.leftMiddle.isPart_over hl.isInside).plain_map c q).symm
  · exact ⟨fun h => ⟨h.1.1, (Pits.flatten_of_notMem fun e => e.2 e.1).trans h.2⟩,
      fun h => ⟨⟨h.1, h.1.2⟩, (Pits.flatten_of_notMem fun e => e.2 e.1).symm.trans h.2⟩⟩

/-- **The sheet over the surfaces on the left.** -/
theorem reindex_side_left :
    StableStrTuple.reindex (levelMap a (δ (Fin.last (b + 1)).castSucc)) (pairCell hl hr u).side =
      (cell hl.isInside fun r =>
        (S.leftMiddle.isPart_over hl.isInside).map (onLeft hl u r)).sheet :=
  (S.leftMiddle.isPart_over hl.isInside).toTuple_reindex _ fun _ hq hq' => absurd hq hq'

end Stack

namespace Middle.IsPart

variable {a a' b b' l : ℕ} {X : Site a} {X' : Site a'} {Z : Stack b} {S : Middle X}
  {g : ∀ i, Fin (steps a' (b' + 2) i + 1) →o Fin (steps a (b + 2) i + 1)}
  {β : Fin (b' + 1) → Fin (b + 1)} {Z' : Stack b'} {S' : Middle X'} (h : IsPart Z S g β Z' S')

include h

section Points

variable (c : (Z.pair S).space.carrier) {q : ℝ × ℝ} {t : ℝ} (hX : q ∈ X.pit → q ∈ X'.pit)

omit hX in
theorem map_middle : (h.isPart_pair.map c).1.1 1 (Fin.last (b' + 1)).castSucc =
    c.1.1 1 (Fin.last (b + 1)).castSucc :=
  congrArg (c.1.1 1) h.middle

include hX

/-- Where no pits are left out the height is the same. -/
theorem map_apply : (h.isPart_pair.map c).1.2 q = c.1.2 q :=
  Pits.flatten_of_notMem fun e => e.2 (hX e.1)

theorem flatten_left_map :
    Pits.flatten (Z'.pair S') S'.leftSite.pit (h.isPart_pair.map c).1.2 q =
      Pits.flatten (Z.pair S) S.leftSite.pit c.1.2 q := by
  rw [Stack.flatten_left_eq (h.isPart_pair.map c).2, Stack.flatten_left_eq c.2, h.map_middle,
    h.map_apply c hX, h.isPart_pair.plain_map]

theorem flatten_right_map :
    Pits.flatten (Z'.pair S') S'.rightSite.pit (h.isPart_pair.map c).1.2 q =
      Pits.flatten (Z.pair S) S.rightSite.pit c.1.2 q := by
  rw [Stack.flatten_right_eq (h.isPart_pair.map c).2, Stack.flatten_right_eq c.2, h.map_middle,
    h.map_apply c hX, h.isPart_pair.plain_map]

/-- Up to the middle level the surfaces on the left are the same. -/
theorem left_iff (ht : t < (c.1.1 1 (Fin.last (b + 1)).castSucc).2) :
    q ∈ S'.leftSite.pit ∧ (h.isPart_pair.map c).1.2 q = t ↔ q ∈ S.leftSite.pit ∧ c.1.2 q = t := by
  rw [Stack.left_iff (h.isPart_pair.map c).2 (h.map_middle c ▸ ht), Stack.left_iff c.2 ht,
    h.map_middle, h.map_apply c hX, h.isPart_pair.plain_map]

/-- Up to the last of the lower levels the surfaces on the right are the same. -/
theorem right_iff (ht : t < (c.1.1 1 (β (Fin.last b')).castSucc.castSucc).2) :
    q ∈ S'.rightSite.pit ∧ (h.isPart_pair.map c).1.2 q = t ↔
      q ∈ S.rightSite.pit ∧ c.1.2 q = t := by
  have H : (Z.pair S).IsSurface c.1 := c.2
  have e : (h.isPart_pair.map c).1.1 1 (Fin.last b').castSucc.castSucc =
      c.1.1 1 (β (Fin.last b')).castSucc.castSucc := congrArg (c.1.1 1) (h.castSucc _)
  rw [Stack.right_iff (h.isPart_pair.map c).2 (e ▸ ht), Stack.right_iff c.2 (ht.trans_le
    (H.mono_one (Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_le_castSucc_iff.2
      (Fin.le_last _)))).2), h.map_middle, h.map_apply c hX, h.isPart_pair.plain_map]

end Points

section Cells

variable {Zl Zr : Stack b} {Zl' Zr' : Stack b'} (hl : Z.IsPiece S.leftSite.pit Zl)
  (hr : Z.IsPiece S.rightSite.pit Zr) (hl' : Z'.IsPiece S'.leftSite.pit Zl')
  (hr' : Z'.IsPiece S'.rightSite.pit Zr') (u : Fin (l + 1) → (Z.pair S).space.carrier)
  (hX : ∀ q ∈ X.pit, q ∉ X'.pit → q ∈ X.left (g 0 0) ∨ q ∈ X.right (g 0 (Fin.last _)))

include hX

omit h in
theorem mem_of_mem_Ioo (c : (Z.pair S).space.carrier) {q : ℝ × ℝ}
    (hq : q.2 ∈ Ioo (c.1.1 0 (g 0 0)).1 (c.1.1 0 (g 0 (Fin.last _))).2) (h : q ∈ X.pit) :
    q ∈ X'.pit := by
  have H : (Z.pair S).IsSurface c.1 := c.2
  by_contra h'
  exact (hX q h h').elim (fun e => (H.left _ q e).not_gt hq.1) fun e => (H.right _ q e).not_gt hq.2

/-- **The plain sheet and the surfaces** of a part. -/
theorem reindex_floor {g₀ : ∀ i, Fin (steps a' b' i + 1) →o Fin (steps a b i + 1)}
    (hg : ∀ i, (Stack.lowerLevels a b i).comp (g₀ i) = (g i).comp (Stack.lowerLevels a' b' i)) :
    StableStrTuple.reindex g₀ (Stack.pairCell hl hr u).floor =
      (Stack.pairCell hl' hr' fun r => h.isPart_pair.map (u r)).floor := by
  refine h.isPart_pair.reindex_eq u hg (Stack.hasGraph_floorFamily hl hr u)
    (Stack.hasGraph_floorFamily hl' hr' _) fun c q t ht j => ?_
  have hX' := mem_of_mem_Ioo hX c (ht 0)
  have e : g 1 (Stack.lowerLevels a' b' 1 (Fin.last b')) = (β (Fin.last b')).castSucc.castSucc :=
    (congrArg (g 1) (Stack.lowerLevels_last a' b')).trans (h.castSucc _)
  have ht₁ : t < (c.1.1 1 (β (Fin.last b')).castSucc.castSucc).2 := e ▸ (ht 1).2
  have H : (Z.pair S).IsSurface c.1 := c.2
  fin_cases j
  · exact Eq.congr_left (h.isPart_pair.plain_map c q).symm
  · exact (h.left_iff c hX' (ht₁.trans_le (H.mono_one
      (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _))).2)).symm
  · exact (h.right_iff c hX' ht₁).symm

/-- **The lower part of the sheet** of a part. -/
theorem reindex_lower {g₀ : ∀ i, Fin (steps a' (b' + 1) i + 1) →o Fin (steps a (b + 1) i + 1)}
    (hg : ∀ i, (Stack.middleLevels a b i).comp (g₀ i) = (g i).comp (Stack.middleLevels a' b' i)) :
    StableStrTuple.reindex g₀ (Stack.pairCell hl hr u).lower =
      (Stack.pairCell hl' hr' fun r => h.isPart_pair.map (u r)).lower := by
  refine h.isPart_pair.reindex_eq u hg (Stack.hasGraph_lowerFamily hr u)
    (Stack.hasGraph_lowerFamily hr' _) fun c q t ht j => ?_
  have hX' := mem_of_mem_Ioo hX c (ht 0)
  have e : g 1 (Stack.middleLevels a' b' 1 (Fin.last _)) = (Fin.last (b + 1)).castSucc :=
    (congrArg (g 1) (Stack.middleLevels_last a' b')).trans h.middle
  fin_cases j
  · exact Eq.congr_left (h.flatten_left_map c hX').symm
  · exact (h.left_iff c hX' (e ▸ (ht 1).2)).symm

/-- **The surfaces on the left** of a part, up to the middle level. -/
theorem reindex_rim {g₀ : ∀ i, Fin (steps a' (b' + 1) i + 1) →o Fin (steps a (b + 1) i + 1)}
    (hg : ∀ i, (Stack.middleLevels a b i).comp (g₀ i) = (g i).comp (Stack.middleLevels a' b' i)) :
    StableStrTuple.reindex g₀ (Stack.pairCell hl hr u).rim =
      (Stack.pairCell hl' hr' fun r => h.isPart_pair.map (u r)).rim := by
  refine h.isPart_pair.reindex_eq u hg (Stack.hasGraph_rimFamily u)
    (Stack.hasGraph_rimFamily _) fun c q t ht j => ?_
  have hX' := mem_of_mem_Ioo hX c (ht 0)
  have e : g 1 (Stack.middleLevels a' b' 1 (Fin.last _)) = (Fin.last (b + 1)).castSucc :=
    (congrArg (g 1) (Stack.middleLevels_last a' b')).trans h.middle
  fin_cases j
  · exact Eq.congr_left (h.isPart_pair.plain_map c q).symm
  · exact (h.left_iff c hX' (e ▸ (ht 1).2)).symm

/-- **The sheet** of a part. -/
theorem reindex_sheet : StableStrTuple.reindex g (Stack.pairCell hl hr u).sheet =
    (Stack.pairCell hl' hr' fun r => h.isPart_pair.map (u r)).sheet :=
  h.isPart_pair.reindex_eq u (g₁ := fun _ => OrderHom.id) (g₁' := fun _ => OrderHom.id)
    (fun _ => rfl) (E := fun h q t _ => h q = t) (E' := fun h q t _ => h q = t)
    (Pits.hasGraph_simplex u) (Pits.hasGraph_simplex _) fun c _ _ ht _ =>
      Eq.congr_left (h.map_apply c (mem_of_mem_Ioo hX c (ht 0))).symm

/-- **The sheet over the surfaces on the left** of a part. -/
theorem reindex_side : StableStrTuple.reindex g (Stack.pairCell hl hr u).side =
    (Stack.pairCell hl' hr' fun r => h.isPart_pair.map (u r)).side :=
  h.isPart_pair.reindex_eq u (g₁ := fun _ => OrderHom.id) (g₁' := fun _ => OrderHom.id)
    (fun _ => rfl) (E := fun h q t _ => Pits.flatten (Z.pair S) S.rightSite.pit h q = t)
    (E' := fun h q t _ => Pits.flatten (Z'.pair S') S'.rightSite.pit h q = t)
    (Stack.hasGraph_onLeft hl u) (Stack.hasGraph_onLeft hl' _) fun c _ _ ht _ =>
      Eq.congr_left (h.flatten_right_map c (mem_of_mem_Ioo hX c (ht 0))).symm

end Cells

end Middle.IsPart

end AdditionalLemmas.CircleCore

end
