/-
The blocks of the regions.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Chambers
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.PrismCharts
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.StepCharts
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Regions

/-!
# The blocks of the regions

The block of a region is the chamber of the walls that holds its shell.  The charts of its
sections show that its sphere is the shell alone, so distinct regions have disjoint blocks, and a
block meets the sides in the sections of its members and the walls of its region in their
negative halves.

## Main results

* `SkeinStructure.Guts.DiscSystem.nonempty_blocks`
-/

open Set Metric Topology BallCut
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- A cell is on one disc. -/
theorem eq_of_mem_cellsOn (hD : D.IsPrime) {i i' : Fin m} {V : Set (Σ i, Fin (D.sides i))}
    (hV : V ∈ D.cellsOn i) (hV' : V ∈ D.cellsOn i') : i = i' := by
  obtain ⟨s, hs⟩ := nonempty_of_ncard_ne_zero (s := V)
    (by have := two_le_ncard_of_mem_cells hD hV.1; omega)
  exact (hV.2 s hs).symm.trans (hV'.2 s hs)

/-- The end of a chord at a positive parameter is outside the sections at the parameter `0`. -/
theorem gapPoint_zero_notMem_cellSection (hX : IsPared P) (hD : D.IsPrime) (q : D.gaps) {t : ℝ}
    (ht : |t| ≤ 1) (h : 0 < t) {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn q.1.1.1) :
    (D.gapPoint q t 0 : ℂ) ∉ D.cellSection q.1.1.1 V 0 := by
  intro hmem
  obtain rfl : q.1.2.1 = V := eq_of_mem_cellSection hX hD q.2.1 hV ht (by simp)
    (cellChord_subset hD q.2.1.1 q.2.2.1 (q.2.1.2 _ q.2.2.1) ht
      ((range_gapPoint q t).subset ⟨_, mem_range_self 0, rfl⟩)) hmem
  have h0 := hmem.2 _ q.2.2.1 q.2.2.2
  have hs := q.2.1.2 _ q.2.2.1
  obtain ⟨-, -, -, -, h00, hlt⟩ := gap_bounds hD q.2.1.1 q.2.2.1 (t := 0) (by simp)
  obtain ⟨-, -, -, -, htt, -⟩ := gap_bounds hD q.2.1.1 q.2.2.1 ht
  have hw : D.cellWidth q.1.2.2.1 0 < D.cellWidth q.1.2.2.1 t :=
    div_lt_div_of_pos_right (by linarith) (by have := q.1.2.2.2.pos; positivity)
  have ha : D.gapStart q.1.2.1 0 q.1.2.2 < D.gapStart q.1.2.1 t q.1.2.2 := by
    simp only [gapStart]; linarith
  have hb : D.gapStart q.1.2.1 t q.1.2.2 < D.gapStop q.1.2.1 0 q.1.2.2 := by
    have : D.gapStop q.1.2.1 t q.1.2.2 < D.gapStop q.1.2.1 0 q.1.2.2 := by
      simp only [gapStop]; linarith
    linarith
  rw [hs] at hlt
  have hneg := (chordMap_rimAt_neg_iff (i := q.1.1.1) h00 hlt ha.le (hb.trans hlt)).2 ⟨ha, hb⟩
  rw [show (D.gapPoint q t 0 : ℂ) = D.rimAt q.1.1.1 (D.gapStart q.1.2.1 t q.1.2.2) by
    simp [gapPoint]] at h0
  exact h0.not_gt hneg

/-- **The blocks exist.** -/
theorem nonempty_blocks (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P) (hD : D.IsPrime)
    (h2 : D.HasTwoSides) {M : Mating D} (W : WallFamily M) : Nonempty (Blocks W) := by
  classical
  have := hX.t2Space
  obtain ⟨L⟩ := nonempty_links hX hP hD h2 W
  obtain ⟨𝒦, h𝒦⟩ : ∃ 𝒦 : Finset (Set X), D.regions.Nonempty →
      (∀ K ∈ 𝒦, IsBallPair (ℂ × ℝ) K (D.cutSphere ∪ middles W)) ∧
      (⋃ K ∈ 𝒦, K) = D.cut ∧ ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → K ∩ K' ⊆ middles W := by
    by_cases h : D.regions.Nonempty
    · obtain ⟨-, ⟨i, -⟩, -⟩ := id h
      exact (exists_wallChambers hX i.pos W).imp fun _ h' _ => h'
    · exact ⟨∅, fun h' => absurd h' h⟩
  have hex : ∀ Φ ∈ D.regions, ∃ K ∈ 𝒦, regionShell L Φ ⊆ K ∧
      ∀ (q : D.gaps) (p : (I × I) × ℝ), D.gapRegion q = Φ → p.2 ≤ 0 → W.wall q p ∈ K := by
    intro Φ hΦ
    obtain ⟨hK, hU, hmeet⟩ := h𝒦 ⟨Φ, hΦ⟩
    exact exists_shellChamber hX hD L hK hU hmeet hΦ
  choose! B hB hshell hwall using hex
  have hball : ∀ {Φ}, Φ ∈ D.regions → IsBallPair (ℂ × ℝ) (B Φ) (D.cutSphere ∪ middles W) :=
    fun hΦ => (h𝒦 ⟨_, hΦ⟩).1 _ (hB _ hΦ)
  have hcut : ∀ {Φ}, Φ ∈ D.regions → B Φ ⊆ D.cut := fun {Φ} hΦ x hx =>
    (h𝒦 ⟨Φ, hΦ⟩).2.1.subset (mem_iUnion₂.2 ⟨_, hB _ hΦ, hx⟩)
  -- the charts of the sections
  have hsq₀ : ∀ V : Set (Σ i, Fin (D.sides i)), ∃ q, ∀ i, V ∈ D.cellsOn i → V.ncard = 2 →
      D.IsSquareChart i V q := fun V => by
    by_cases h : ∃ i, V ∈ D.cellsOn i ∧ V.ncard = 2
    · obtain ⟨i, hV, h2'⟩ := h
      obtain ⟨q, hq⟩ := exists_isSquareChart hX hD hV h2'
      exact ⟨q, fun i' hV' _ => eq_of_mem_cellsOn hD hV hV' ▸ hq⟩
    · exact ⟨.const _ ⟨0, by simp⟩, fun i hV h2' => absurd ⟨i, hV, h2'⟩ h⟩
  choose square hsq using hsq₀
  have hpc₀ : ∀ V : Set (Σ i, Fin (D.sides i)), ∃ pc, ∀ i, V ∈ D.cellsOn i →
      D.IsPolygonChart i V pc := fun V => by
    by_cases h : ∃ i, V ∈ D.cellsOn i
    · obtain ⟨i, hV⟩ := h
      obtain ⟨pc, hpc⟩ := exists_isPolygonChart hX hD hV
      exact ⟨pc, fun i' hV' => eq_of_mem_cellsOn hD hV hV' ▸ hpc⟩
    · exact ⟨.id _, fun i hV => absurd ⟨i, hV⟩ h⟩
  choose pc hpc using hpc₀
  -- the sphere of a chamber is the shell
  have hsphere : ∀ {Φ}, Φ ∈ D.regions →
      B Φ ∩ (D.cutSphere ∪ middles W) ⊆ regionShell L Φ := by
    intro Φ hΦ
    obtain ⟨w, V, hV, rfl⟩ := id hΦ
    have h2V := two_le_ncard_of_mem_cells hD hV.1
    rcases h2V.eq_or_lt with h | h
    · obtain ⟨H, -, -, hs, -⟩ := exists_prismChart_of_shell hX hD L hΦ
        ((ncard_cellFaces hD hV.1 _).trans h.symm) (fun i V hV hc => hsq V i hV hc) (hball hΦ)
        (hshell _ hΦ)
      exact hs
    · obtain ⟨w', V', hne, hV', hf⟩ := exists_member_ne hD hV
      obtain ⟨H, l, r, -, -, hs, -⟩ := exists_stepChart_of_shell hX hD L hV hV' hne.symm h hf
        (hpc V _ hV) (hpc V' _ hV') (hball hΦ) (hshell _ hΦ)
      exact hs
  have hside : ∀ {Φ}, Φ ∈ D.regions → ∀ {w : Fin m × Bool} {z},
      D.side w.1 w.2 z ∈ B Φ ↔ D.side w.1 w.2 z ∈ D.memberSet Φ := fun {Φ} hΦ {w} {z} =>
    ⟨fun h => (side_mem_regionShell_iff hD L hΦ).1 (hsphere hΦ ⟨h,
        Or.inl (Or.inl (mem_iUnion₂.2 ⟨_, _, z, rfl⟩))⟩),
      fun h => hshell _ hΦ (Or.inl (Or.inl h))⟩
  have hinj : ∀ {Φ Φ'}, Φ ∈ D.regions → Φ' ∈ D.regions → B Φ = B Φ' → Φ = Φ' := by
    intro Φ Φ' hΦ hΦ' he
    obtain ⟨w, V, hV, rfl⟩ := id hΦ'
    obtain ⟨s, hs⟩ := nonempty_of_ncard_ne_zero (s := V)
      (by have := two_le_ncard_of_mem_cells hD hV.1; omega)
    have hz := gapPiece_mem_cellSection hD hV hs 0
    have := (hside hΦ').2 (side_mem_memberSet_iff.2 ⟨V, hV, rfl, hz⟩)
    rw [← he, hside hΦ, side_mem_memberSet_iff] at this
    obtain ⟨V', hV', hf, hz'⟩ := this
    obtain rfl : V' = V := eq_of_mem_cellSection hX hD hV' hV (by simp) (by simp) hz' hz
    exact hf.symm
  have hoff : ∀ {Φ Φ'}, Φ ∈ D.regions → Φ' ∈ D.regions → ∀ {x}, x ∈ B Φ → x ∈ B Φ' →
      x ∉ middles W → Φ = Φ' := fun {Φ Φ'} hΦ hΦ' {x} hx hx' hm => hinj hΦ hΦ' <|
    by_contra fun hne => hm ((h𝒦 ⟨Φ, hΦ⟩).2.2 _ (hB _ hΦ) _ (hB _ hΦ') hne ⟨hx, hx'⟩)
  -- a chamber is a neighbourhood in the cut off the middles
  have hnhds : ∀ {Φ}, Φ ∈ D.regions → ∀ {x}, x ∈ B Φ → x ∉ middles W →
      B Φ ∈ 𝓝[D.cut] x := by
    intro Φ hΦ x hx hm
    obtain ⟨hK, hU, hmeet⟩ := h𝒦 ⟨Φ, hΦ⟩
    let O : Set X := (⋃ K ∈ {K | K ∈ 𝒦 ∧ K ≠ B Φ}, K)ᶜ
    have hO : IsOpen O := (((Finset.finite_toSet 𝒦).subset fun K h => h.1).isClosed_biUnion
      fun K h => (hK K h.1).isClosed).isOpen_compl
    have hxO : x ∈ O := fun h => by
      obtain ⟨K, ⟨hK', hne⟩, hxK⟩ := mem_iUnion₂.1 h
      exact hm (hmeet K hK' _ (hB _ hΦ) hne ⟨hxK, hx⟩)
    refine mem_nhdsWithin.2 ⟨O, hO, hxO, fun y hy => ?_⟩
    obtain ⟨K, hK', hyK⟩ := mem_iUnion₂.1 (hU.symm.subset hy.2)
    by_contra hyB
    exact hy.1 (mem_iUnion₂.2 ⟨K, ⟨hK', fun e => hyB (e ▸ hyK)⟩, hyK⟩)
  refine ⟨{
    block := B
    square := square
    polygonChart := pc
    isCompact_block := fun hΦ => (hball hΦ).isCompact
    isPreconnected_block := fun hΦ => (hball hΦ).isConnected.isPreconnected
    block_subset := hcut
    subset_closure_interior := fun {Φ} hΦ => ?_
    disjoint_block := fun {Φ Φ'} hΦ hΦ' hne => ?_
    side_mem_block_iff := fun hΦ i b z => hside hΦ (w := (i, b))
    wall_mem_block_iff := fun {Φ} hΦ q p => ?_
    block_mem_nhdsWithin := fun {Φ} hΦ x hx h => hnhds hΦ hx fun hm => ?_
    square_spec := fun {i V} hV hc => ⟨(hsq V i hV hc).1, (hsq V i hV hc).2.1,
      (hsq V i hV hc).2.2.1⟩
    polygonChart_spec := fun {i V} hV _ => ⟨(hpc V i hV).1, (hpc V i hV).2.1⟩
    exists_prismChart := fun {Φ} hΦ h => ?_
    exists_stepChart := fun {w w' V V'} hV hV' hne h hf => ?_ }⟩
  · refine (subset_closure_ball_diff (hball hΦ) inter_subset_right).trans (closure_mono ?_)
    rintro x ⟨hx, hxT⟩
    have hc : x ∈ interior D.cut := mem_interior_cut (hcut hΦ hx) fun i b z e =>
      hxT (Or.inl (Or.inl (mem_iUnion₂.2 ⟨i, b, z, e⟩)))
    have := hnhds hΦ hx fun h => hxT (Or.inr h)
    rw [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hc)] at this
    exact mem_interior_iff_mem_nhds.2 this
  · refine disjoint_left.2 fun x hx hx' => hne ?_
    by_cases hm : x ∈ middles W
    · obtain ⟨q, a, rfl⟩ := mem_iUnion.1 hm
      exact (gapRegion_of_middle_mem_regionShell hX hD L hΦ (hsphere hΦ ⟨hx, Or.inr hm⟩)).symm.trans
        (gapRegion_of_middle_mem_regionShell hX hD L hΦ' (hsphere hΦ' ⟨hx', Or.inr hm⟩))
    · exact hoff hΦ hΦ' hx hx' hm
  · obtain ⟨a, t⟩ := p
    refine ⟨fun h => ?_, fun h => hwall _ hΦ q _ h.1 h.2⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact ⟨hoff ⟨q.1.1, q.1.2.1, q.2.1, rfl⟩ hΦ (hwall _ ⟨q.1.1, q.1.2.1, q.2.1, rfl⟩ q _ rfl
        ht.le) h (wall_notMem_middles ht.ne), ht.le⟩
    · exact ⟨gapRegion_of_middle_mem_regionShell hX hD L hΦ (hsphere hΦ
        ⟨h, Or.inr (mem_iUnion.2 ⟨q, a, rfl⟩)⟩), le_rfl⟩
    · exfalso
      obtain ⟨hK, hU, hmeet⟩ := h𝒦 ⟨Φ, hΦ⟩
      have hY : W.wall q '' (univ ×ˢ Ioi (0 : ℝ)) ⊆ B Φ := by
        refine subset_of_chambers hK hU hmeet ((isPreconnected_univ.prod isPreconnected_Ioi).image _
          (W.isEmbedding_wall q).continuous.continuousOn) ?_ (disjoint_left.2 ?_) (hB _ hΦ)
          ⟨_, ⟨(a, t), ⟨mem_univ _, ht⟩, rfl⟩, h⟩
        · exact fun x hx => connectedComponentIn_subset _ _
            (W.range_wall_subset _ (image_subset_range _ _ hx))
        · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
          exact wall_notMem_middles (ne_of_gt hp)
      have h1 := hY ⟨((0, 0), 1), ⟨mem_univ _, show (0 : ℝ) < 1 from one_pos⟩, rfl⟩
      rw [W.wall_left, gapSide, hside hΦ, side_mem_memberSet_iff] at h1
      obtain ⟨V, hV, -, hz⟩ := h1
      exact gapPoint_zero_notMem_cellSection hX hD q (W.abs_width_le _)
        (W.width_zero ▸ W.strictMono_width one_pos) hV hz
  · obtain ⟨q, a, he⟩ := mem_iUnion.1 hm
    exact h q a he.symm
  · obtain ⟨H, hH, hr, -, hrest⟩ := exists_prismChart_of_shell hX hD L hΦ h
      (fun i V hV hc => hsq V i hV hc) (hball hΦ) (hshell _ hΦ)
    exact ⟨H, hH, hr, hrest⟩
  · have hΦ : D.cellFaces w.2 V ∈ D.regions := ⟨w, V, hV, rfl⟩
    obtain ⟨H, l, r, hH, hr, -, hrest⟩ := exists_stepChart_of_shell hX hD L hV hV' hne h hf
      (hpc V _ hV) (hpc V' _ hV') (hball hΦ) (hshell _ hΦ)
    exact ⟨H, l, r, hH, hr, hrest⟩

end SkeinStructure.Guts.DiscSystem

end
