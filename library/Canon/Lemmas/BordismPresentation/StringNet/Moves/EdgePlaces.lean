import Canon.Lemmas.BordismPresentation.StringNet.Moves.EdgeDisc
import Canon.Lemmas.BordismPresentation.StringNet.Cells.DualPaths
import Canon.Lemmas.BordismPresentation.StringNet.Value.Pieces

/-!
# Dual graphs drawn for the erasure of an edge

A small square across an edge with different polygons on its two sides holds the two vertices of
a dual graph in these polygons.  Every path of the dual graph then meets the square in a first
stretch at most, and the path across the edge lies in it.

## Main results

* `BordismPresentation.StringNets.exists_edgePlaces`: the square and the places.
* `BordismPresentation.StringNets.IsEdgePlaces.crossPath_mem_of_le`: paths meet it in their first
  stretches.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s t

/-- The points of a segment form a convex family. -/
theorem segment_point_mem_of_le {Q : Set ℂ} (hQ : Convex ℝ Q) {m p : ℂ} {s s' : ℝ} (hm : m ∈ Q)
    (hs : (1 - s') • m + s' • p ∈ Q) (h0 : 0 ≤ s) (hle : s ≤ s') :
    (1 - s) • m + s • p ∈ Q := by
  rcases h0.eq_or_lt with rfl | h0
  · simpa using hm
  have hs' : 0 < s' := h0.trans_le hle
  convert hQ hm hs (a := 1 - s / s') (b := s / s') (sub_nonneg.2 ((div_le_one hs').2 hle))
    (div_nonneg h0.le hs'.le) (sub_add_cancel 1 _) using 1
  rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hs'.ne', ← add_assoc, ← add_smul,
    show 1 - s / s' + s / s' * (1 - s') = 1 - s by field_simp; ring]

/-- An affine map keeps combinations of two points. -/
theorem affineMap_combination (L : ℂ →ᵃ[ℝ] ℂ) (a b : ℂ) (r : ℝ) :
    L ((1 - r) • a + r • b) = (1 - r) • L a + r • L b := by
  simpa only [AffineMap.lineMap_apply_module] using L.apply_lineMap a b r

/-- The upper and the lower half of the square. -/
abbrev upperHalf : Set ℂ := unitSquare ∩ {z | 1 / 2 ≤ z.im}

/-- The lower half of the square. -/
abbrev lowerHalf : Set ℂ := unitSquare ∩ {z | z.im ≤ 1 / 2}

/-- The halves of the square are pieces, with their middle points inside. -/
theorem isPiece_halves : IsPiece upperHalf ∧ IsPiece lowerHalf ∧
    (⟨1 / 2, 3 / 4⟩ : ℂ) ∈ interior upperHalf ∧ (⟨1 / 2, 1 / 4⟩ : ℂ) ∈ interior lowerHalf ∧
      (⟨1 / 2, 1 / 2⟩ : ℂ) ∈ frontier upperHalf ∧ (⟨1 / 2, 1 / 2⟩ : ℂ) ∈ frontier lowerHalf := by
  have hlow : lowerSide Complex.I (1 / 2) = {z : ℂ | z.im ≤ 1 / 2} := by ext z; simp
  have hup : upperSide Complex.I (1 / 2) = {z : ℂ | 1 / 2 ≤ z.im} := by ext z; simp
  have hc : (⟨1 / 2, 1 / 2⟩ : ℂ) ∈ unitSquare :=
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  refine ⟨by rw [upperHalf, ← hup]; exact isPiece_unitSquare.inter_upperSide Complex.I (1 / 2),
    by rw [lowerHalf, ← hlow]; exact isPiece_unitSquare.inter_lowerSide Complex.I (1 / 2),
    ?_, ?_, ?_, ?_⟩
  · rw [upperHalf, interior_inter, Complex.interior_setOfPred_le_im, interior_unitSquare]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩
  · rw [lowerHalf, interior_inter, Complex.interior_setOfPred_im_le, interior_unitSquare]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩
  · refine ⟨subset_closure ⟨hc, by norm_num⟩, fun h => ?_⟩
    rw [upperHalf, interior_inter, Complex.interior_setOfPred_le_im] at h
    exact absurd h.2 (by norm_num)
  · refine ⟨subset_closure ⟨hc, by norm_num⟩, fun h => ?_⟩
    rw [lowerHalf, interior_inter, Complex.interior_setOfPred_im_le] at h
    exact absurd h.2 (by norm_num)

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The square `h` across the edge of `d` has its halves in the polygons on the two sides, read
there by the affine maps `Lp` and `Lm`, and holds the apices and the crossing of `P` there. -/
structure IsEdgePlaces (Δ : CellDecomposition σ M base) (d : D) (P : DualPlaces M) (h : ℂ → S)
    (Lp Lm : ℂ →ᵃ[ℝ] ℂ) : Prop where
  face_ne : M.face d ≠ M.face (M.flip d)
  disc : IsEmbeddedDisc σ (range Δ.point)ᶜ h
  injective_left : Function.Injective Lp
  injective_right : Function.Injective Lm
  left : ∀ z ∈ unitSquare, 1 / 2 ≤ z.im → Lp z ∈ unitSquare ∧
    (1 / 2 < z.im → Lp z ∈ openUnitSquare) ∧ h z = Δ.cell (M.face d) (Lp z)
  right : ∀ z ∈ unitSquare, z.im ≤ 1 / 2 → Lm z ∈ unitSquare ∧
    (z.im < 1 / 2 → Lm z ∈ openUnitSquare) ∧ h z = Δ.cell (M.face (M.flip d)) (Lm z)
  middle : ∀ x ∈ Icc (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, h ⟨x, 1 / 2⟩ = Δ.arc d t
  apex_left : P.apex (M.face d) = Lp ⟨1 / 2, 3 / 4⟩
  apex_right : P.apex (M.face (M.flip d)) = Lm ⟨1 / 2, 1 / 4⟩
  crossing_left : Lp ⟨1 / 2, 1 / 2⟩ = P.sidePoint base d
  crossing_right : Lm ⟨1 / 2, 1 / 2⟩ = P.sidePoint base (M.flip d)

/-- **The square and the places exist.** -/
theorem exists_edgePlaces (Δ : CellDecomposition σ M base) (d : D)
    (hne : M.face d ≠ M.face (M.flip d)) :
    ∃ (P : DualPlaces M) (h : ℂ → S) (Lp Lm : ℂ →ᵃ[ℝ] ℂ), IsEdgePlaces Δ d P h Lp Lm := by
  classical
  obtain ⟨h, u, δ, Lp, Lm, hdisc, hp, hm, hδ, hδu, hδu', hl, hr, hmid⟩ :=
    exists_edgeDisc Δ (sideIndex base d) (get_sideIndex d) (sideIndex base (M.flip d))
      (get_sideIndex (M.flip d))
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨hδ.trans hδu, by linarith⟩
  have hff : M.flip (M.flip d) = d := M.flip_flip d
  let time : D → ℝ := fun y => if y = d then u else if y = M.flip d then 1 - u else 1 / 2
  have ht : ∀ y, time y ∈ Ioo (0 : ℝ) 1 := fun y => by
    show (if _ then _ else _) ∈ _
    split_ifs
    exacts [hu, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ⟨by norm_num, by norm_num⟩]
  have htf : ∀ y, time (M.flip y) = 1 - time y := fun y => by
    simp only [time]
    by_cases h1 : y = d
    · subst h1; simp [M.flip_ne y]
    by_cases h2 : y = M.flip d
    · subst h2; simp [hff, M.flip_ne d]
    have h3 : M.flip y ≠ d := fun e => h2 (by rw [← e, M.flip_flip])
    have h4 : M.flip y ≠ M.flip d := fun e => h1 (M.flip.injective e)
    simp [h1, h2, h3, h4]
    norm_num
  obtain ⟨-, -, hmp, hmm, -, -⟩ := isPiece_halves
  have hp3 : Lp ⟨1 / 2, 3 / 4⟩ ∈ openUnitSquare :=
    (hl _ (interior_subset hmp).1 (by norm_num)).2.1 (by norm_num)
  have hm3 : Lm ⟨1 / 2, 1 / 4⟩ ∈ openUnitSquare :=
    (hr _ (interior_subset hmm).1 (by norm_num)).2.1 (by norm_num)
  let apex : F → ℂ := fun f => if f = M.face d then Lp ⟨1 / 2, 3 / 4⟩
    else if f = M.face (M.flip d) then Lm ⟨1 / 2, 1 / 4⟩ else ⟨1 / 2, 1 / 2⟩
  have ha : ∀ f, apex f ∈ openUnitSquare := fun f => by
    show (if _ then _ else _) ∈ _
    split_ifs
    exacts [hp3, hm3, ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩]
  refine ⟨⟨apex, time, ha, ht, htf⟩, h, Lp, Lm, hne, hdisc, hp, hm, hl, hr,
    fun x hx => ⟨_, ⟨?_, ?_⟩, (hmid x hx).2.2⟩, by simp [apex], by simp [apex, hne.symm], ?_, ?_⟩
  · nlinarith [hx.1, hx.2]
  · nlinarith [hx.1, hx.2]
  · rw [(hmid (1 / 2) ⟨by norm_num, by norm_num⟩).1, DualPlaces.sidePoint]
    simp [time]
  · rw [(hmid (1 / 2) ⟨by norm_num, by norm_num⟩).2.1, DualPlaces.sidePoint]
    simp [time, M.flip_ne d]

variable {Δ : CellDecomposition σ M base} {d : D} {P : DualPlaces M} {h : ℂ → S}
  {Lp Lm : ℂ →ᵃ[ℝ] ℂ} (H : IsEdgePlaces Δ d P h Lp Lm)
include H

/-- A point of the square on the skeleton is on the edge across it. -/
theorem IsEdgePlaces.mem_skeleton {z : ℂ} (hz : z ∈ unitSquare) (hk : h z ∈ Δ.skeleton) :
    z.im = 1 / 2 ∧ ∃ t ∈ Ioo (0 : ℝ) 1, h z = Δ.arc d t := by
  have him : z.im = 1 / 2 := by
    rcases lt_trichotomy z.im (1 / 2) with hlt | heq | hlt
    · obtain ⟨-, ho, he⟩ := H.right z hz hlt.le
      exact absurd (he ▸ hk) (Δ.cell_notMem _ _ (ho hlt))
    · exact heq
    · obtain ⟨-, ho, he⟩ := H.left z hz hlt.le
      exact absurd (he ▸ hk) (Δ.cell_notMem _ _ (ho hlt))
  refine ⟨him, ?_⟩
  rw [show z = ⟨z.re, 1 / 2⟩ from Complex.ext rfl him]
  exact H.middle _ hz.1

/-- A crossing in the square is that of the edge across it. -/
theorem IsEdgePlaces.eq_of_crossing_mem {y : D} (hy : P.halfPath Δ y 1 ∈ h '' unitSquare) :
    y = d ∨ y = M.flip d := by
  obtain ⟨z, hz, he⟩ := hy
  obtain ⟨-, t, ht, hte⟩ := H.mem_skeleton hz (he ▸ (P.halfPath_one_mem Δ y).1)
  rw [hte, P.halfPath_one] at he
  have hed : M.edge d = M.edge y := by
    by_contra hne
    exact Δ.arc_disjoint d y hne t ht _ (P.time_mem y) he
  rcases (M.edge_eq_iff d y).1 hed with h1 | h1
  · exact .inl h1
  · exact .inr h1

/-- A segment in the square stays there back to its start. -/
theorem IsEdgePlaces.halfPath_mem_of_le {y : D} {s s' : ℝ} (hs : 0 ≤ s) (hle : s ≤ s')
    (hs' : s' ≤ 1) (hy : P.halfPath Δ y s' ∈ h '' unitSquare) :
    P.halfPath Δ y s ∈ h '' unitSquare := by
  obtain ⟨hpu, hpl, hmu, hml, hcu, hcl⟩ := isPiece_halves
  -- one of the halves, read in the polygon of `y`
  suffices key : ∃ (Q : Set ℂ) (L : ℂ →ᵃ[ℝ] ℂ) (m : ℂ), Q ⊆ unitSquare ∧ Convex ℝ Q ∧ m ∈ Q ∧
      P.apex (M.face y) = L m ∧ (∀ w ∈ Q, h w = Δ.cell (M.face y) (L w)) ∧
      Function.Injective L ∧ ∃ w ∈ Q, L w = (1 - s') • P.apex (M.face y) + s' • P.sidePoint base y
          by
    obtain ⟨Q, L, m, hQ, hQc, hm, ha, hL, hLi, w, hw, hwe⟩ := key
    rcases hs.eq_or_lt with rfl | hs0
    · exact ⟨m, hQ hm, by rw [hL m hm, ← ha, P.halfPath_zero]⟩
    have hs0' : 0 < s' := hs0.trans_le hle
    set p := m + (1 / s') • (w - m)
    have hwp : (1 - s') • m + s' • p = w := by
      simp only [p, smul_add, smul_smul, mul_one_div_cancel hs0'.ne', one_smul, sub_smul]
      abel
    have hmem := segment_point_mem_of_le hQc hm (hwp.symm ▸ hw) hs hle
    refine ⟨_, hQ hmem, ?_⟩
    have hLp : L p = P.sidePoint base y := by
      have h1 := affineMap_combination L m p s'
      rw [hwp, hwe, ← ha] at h1
      exact (smul_right_injective ℂ hs0'.ne' (add_left_cancel h1)).symm
    rw [hL _ hmem, affineMap_combination, hLp, ← ha]
    rfl
  rcases hs'.eq_or_lt with rfl | hlt
  · rcases H.eq_of_crossing_mem hy with rfl | rfl
    · exact ⟨upperHalf, Lp, _, inter_subset_left, hpu.convex, interior_subset hmu, H.apex_left,
        fun w hw => (H.left w hw.1 hw.2).2.2, H.injective_left, _, hpu.frontier_subset hcu,
        by rw [H.crossing_left]; simp⟩
    · exact ⟨lowerHalf, Lm, _, inter_subset_left, hpl.convex, interior_subset hml, H.apex_right,
        fun w hw => (H.right w hw.1 hw.2).2.2, H.injective_right, _, hpl.frontier_subset hcl,
        by rw [H.crossing_right]; simp⟩
  · obtain ⟨z, hz, he⟩ := hy
    have hPo := (P.segment_mem (base := base) y ⟨hs.trans hle, hs'⟩).2 hlt
    rcases lt_trichotomy z.im (1 / 2) with him | him | him
    · obtain ⟨-, ho, hze⟩ := H.right z hz him.le
      rw [hze] at he
      have hf : M.face (M.flip d) = M.face y := by
        by_contra hne
        exact Δ.cell_disjoint _ _ hne _ (ho him) _ hPo he
      refine ⟨lowerHalf, Lm, _, inter_subset_left, hpl.convex, interior_subset hml,
        hf ▸ H.apex_right, fun w hw => hf ▸ (H.right w hw.1 hw.2).2.2, H.injective_right, z,
        ⟨hz, him.le⟩, ?_⟩
      rw [DualPlaces.halfPath, ← hf] at he
      rw [← hf] at hPo ⊢
      exact Δ.cell_injOn _ (ho him) hPo he
    · refine absurd ?_ (P.halfPath_notMem Δ y ⟨hs.trans hle, hlt⟩)
      rw [← he, show z = ⟨z.re, 1 / 2⟩ from Complex.ext rfl him]
      obtain ⟨t, ht, hte⟩ := H.middle _ hz.1
      rw [hte]
      exact .inr (mem_iUnion.2 ⟨d, t, Ioo_subset_Icc_self ht, rfl⟩)
    · obtain ⟨-, ho, hze⟩ := H.left z hz him.le
      rw [hze] at he
      have hf : M.face d = M.face y := by
        by_contra hne
        exact Δ.cell_disjoint _ _ hne _ (ho him) _ hPo he
      refine ⟨upperHalf, Lp, _, inter_subset_left, hpu.convex, interior_subset hmu,
        hf ▸ H.apex_left, fun w hw => hf ▸ (H.left w hw.1 hw.2).2.2, H.injective_left, z,
        ⟨hz, him.le⟩, ?_⟩
      rw [DualPlaces.halfPath, ← hf] at he
      rw [← hf] at hPo ⊢
      exact Δ.cell_injOn _ (ho him) hPo he

/-- **A path in the square stays there back to its start**, in its first half. -/
theorem IsEdgePlaces.crossPath_mem_of_le {y : D} {t t' : ℝ} (ht : 0 ≤ t) (hle : t ≤ t')
    (ht' : t' ≤ 1 / 2) (hy : P.crossPath Δ y t' ∈ h '' unitSquare) :
    P.crossPath Δ y t ∈ h '' unitSquare := by
  rw [DualPlaces.crossPath, if_pos ht'] at hy
  rw [DualPlaces.crossPath, if_pos (hle.trans ht')]
  exact H.halfPath_mem_of_le (by linarith) (by linarith) (by linarith) hy

/-- The whole path across the edge lies in the square. -/
theorem IsEdgePlaces.crossPath_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.crossPath Δ d t ∈ h '' unitSquare := by
  obtain ⟨-, -, -, -, hcu, hcl⟩ := isPiece_halves
  obtain ⟨hpu, hpl, -⟩ := isPiece_halves
  have hc := hpu.frontier_subset hcu
  have h1 : P.halfPath Δ d 1 ∈ h '' unitSquare := by
    refine ⟨_, hc.1, ?_⟩
    rw [(H.left _ hc.1 hc.2).2.2, H.crossing_left, DualPlaces.halfPath, sub_self, zero_smul,
      zero_add, one_smul]
  rw [DualPlaces.crossPath]
  split_ifs with h2
  · exact H.halfPath_mem_of_le (by linarith [ht.1]) (by linarith) le_rfl h1
  · rw [← P.halfPath_flip_one] at h1
    exact H.halfPath_mem_of_le (by linarith [ht.2]) (by linarith) le_rfl h1

end BordismPresentation.StringNets
