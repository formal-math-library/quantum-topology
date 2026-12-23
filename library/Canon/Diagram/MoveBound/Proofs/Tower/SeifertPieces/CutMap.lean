/-
The map of the frontiers of two cut pieces, and back to a map of the levels.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Band
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.LowDimensionalTopology.Tower.Straightened

/-!
# Maps across a cut

Two levels are cut along bands whose ends correspond under the map `g` of their frontiers, and a
bounded map `G` carries band to band in their coordinates.  With `g` on the old frontier and `G` on
the sides this gives a map of the new frontiers, and a map of the cut pieces equal to it there
gives with `G` one of the levels equal to `g` on their frontiers.

## Main results

* `LowDimensionalTopology.Tower.exists_frontier_map_seifertCut`
* `LowDimensionalTopology.Tower.exists_pieces_of_seifertCut`
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {N B : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
  {h' : ∀ x : X', FundamentalGroup X' x}
  {β β' : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {g g₁ G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The sides of a band lie in its narrow box. -/
theorem sides_subset_seifertBandBox :
    univ ×ˢ Icc (0 : ℝ) 1 ×ˢ ({-1, 1} : Set ℝ) ⊆ seifertBandBox 1 := fun p hp => by
  refine ⟨hp.1, hp.2.1, ?_⟩
  rcases hp.2.2 with h1 | h1 <;> rw [mem_singleton_iff.1 h1] <;> norm_num

/-- A map between two bands that respects their coordinates is a homeomorphism of them. -/
theorem bijOn_band (hb' : IsSeifertBand X' h' β')
    (hG : ∀ p ∈ seifertBandBox 1, G (β p) = β' p) {S : Set (Circle × ℝ × ℝ)}
    (hS : S ⊆ seifertBandBox 1) : BijOn G (β '' S) (β' '' S) := by
  have h2 := fun {p} (hp : p ∈ S) => seifertBandBox_mono one_le_two (hS hp)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, (hG p (hS hp)).symm⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
    rw [hG p (hS hp), hG q (hS hq)] at he
    rw [hb'.injOn (h2 hp) (h2 hq) he]
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨β p, mem_image_of_mem β hp, hG p (hS hp)⟩

/-- A map between two bands that respects their coordinates is continuous. -/
theorem continuousOn_band (hb : IsSeifertBand X h β) (hb' : IsSeifertBand X' h' β')
    (hG : ∀ p ∈ seifertBandBox 1, G (β p) = β' p) : ContinuousOn G (β '' seifertBandBox 1) :=
  continuousOn_image_of_comp (isCompact_seifertBandBox 1)
    (hb.continuousOn.mono (seifertBandBox_mono one_le_two))
    ((hb'.continuousOn.mono (seifertBandBox_mono one_le_two)).congr hG)

/-- The old frontier and the sides meet in the ends of the sides. -/
theorem old_inter_sides (hb : IsSeifertBand X h β) :
    (frontier X ∩ seifertCut X β) ∩ β '' (univ ×ˢ Icc 0 1 ×ˢ ({-1, 1} : Set ℝ)) =
      β '' (univ ×ˢ ({0, 1} : Set ℝ) ×ˢ ({-1, 1} : Set ℝ)) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨⟨hfr, -⟩, p, hp, rfl⟩
    have hp₂ := seifertBandBox_mono one_le_two (sides_subset_seifertBandBox hp)
    exact ⟨p, ⟨hp.1, (hb.mem_frontier_iff p hp₂).1 hfr, hp.2.2⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hmem : p ∈ univ ×ˢ Icc (0 : ℝ) 1 ×ˢ ({-1, 1} : Set ℝ) := by
      refine ⟨hp.1, ?_, hp.2.2⟩
      rcases hp.2.1 with h1 | h1 <;> rw [mem_singleton_iff.1 h1] <;> norm_num
    refine ⟨⟨(hb.mem_frontier_iff p (seifertBandBox_mono one_le_two
      (sides_subset_seifertBandBox hmem))).2 hp.2.1, ?_⟩, mem_image_of_mem β hmem⟩
    exact (hb.inter_seifertCut.superset (mem_image_of_mem β hmem)).1

/-- On the old frontier `g` carries cut piece to cut piece. -/
theorem bijOn_old_frontier (hb : IsSeifertBand X h β) (hb' : IsSeifertBand X' h' β')
    (hclX : IsClosed X) (hclX' : IsClosed X') (hgb : BijOn g (frontier X) (frontier X'))
    (hends : ∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p) :
    BijOn g (frontier X ∩ seifertCut X β) (frontier X' ∩ seifertCut X' β') := by
  have hbox : univ ×ˢ Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ seifertBandBox 2 :=
    (prod_mono subset_rfl (prod_mono subset_rfl Ioo_subset_Icc_self)).trans
      (seifertBandBox_mono one_le_two)
  refine ⟨fun x hx => ⟨hgb.mapsTo hx.1, hclX'.frontier_subset (hgb.mapsTo hx.1), ?_⟩,
    hgb.injOn.mono inter_subset_left, fun y hy => ?_⟩
  · rintro ⟨p, hp, hpx⟩
    have hu := (hb'.mem_frontier_iff p (hbox hp)).1 (hpx ▸ hgb.mapsTo hx.1)
    exact hx.2.2 ⟨p, hp, hgb.injOn ((hb.mem_frontier_iff p (hbox hp)).2 hu) hx.1
      ((hends p (hbox hp) hu).trans hpx)⟩
  · obtain ⟨x, hx, rfl⟩ := hgb.surjOn hy.1
    refine ⟨x, ⟨hx, hclX.frontier_subset hx, ?_⟩, rfl⟩
    rintro ⟨p, hp, rfl⟩
    exact hy.2.2 ⟨p, hp, (hends p (hbox hp) ((hb.mem_frontier_iff p (hbox hp)).1 hx)).symm⟩

/-- **The map of the new frontiers**: `g` on the old frontier and `G` on the sides. -/
theorem exists_frontier_map_seifertCut (hb : IsSeifertBand X h β) (hb' : IsSeifertBand X' h' β')
    (hXc : IsCompact X) (hXc' : IsCompact X') (hgc : ContinuousOn g (frontier X))
    (hgb : BijOn g (frontier X) (frontier X'))
    (hends : ∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p)
    (hG : ∀ p ∈ seifertBandBox 1, G (β p) = β' p) (hN : HasPiecesOn N g (frontier X))
    (hB : HasPiecesOn B G (β '' seifertBandBox 1)) :
    ∃ g₁, HasPiecesOn (N + B) g₁ (frontier (seifertCut X β)) ∧
      ContinuousOn g₁ (frontier (seifertCut X β)) ∧
      BijOn g₁ (frontier (seifertCut X β)) (frontier (seifertCut X' β')) ∧
      EqOn g₁ g (frontier X ∩ seifertCut X β) ∧
      ∀ p ∈ seifertBandBox 1, (p.2.2 = -1 ∨ p.2.2 = 1) → g₁ (β p) = β' p := by
  set S := β '' (univ ×ˢ Icc 0 1 ×ˢ ({-1, 1} : Set ℝ))
  have hsub : S ⊆ β '' seifertBandBox 1 := image_mono sides_subset_seifertBandBox
  have hagree : EqOn g G ((frontier X ∩ seifertCut X β) ∩ S) := by
    rw [old_inter_sides hb]
    rintro _ ⟨p, hp, rfl⟩
    have hp₁ : p ∈ seifertBandBox 1 := sides_subset_seifertBandBox
      ⟨hp.1, by rcases hp.2.1 with h1 | h1 <;> rw [mem_singleton_iff.1 h1] <;> norm_num, hp.2.2⟩
    rw [hG p hp₁, hends p (seifertBandBox_mono one_le_two hp₁) hp.2.1]
  have hmeet : g '' ((frontier X ∩ seifertCut X β) ∩ S) =
      (frontier X' ∩ seifertCut X' β') ∩ β' '' (univ ×ˢ Icc 0 1 ×ˢ ({-1, 1} : Set ℝ)) := by
    rw [old_inter_sides hb, old_inter_sides hb', ← image_comp]
    refine image_congr fun p hp => hends p (seifertBandBox_mono one_le_two
      (sides_subset_seifertBandBox ⟨hp.1, ?_, hp.2.2⟩)) hp.2.1
    rcases hp.2.1 with h1 | h1 <;> rw [mem_singleton_iff.1 h1] <;> norm_num
  obtain ⟨g₁, hg₁N, hg₁c, hg₁b, hold, hside⟩ := exists_glue_pair
    (isClosed_frontier.inter (hb.isCompact_seifertCut hXc).isClosed)
    (((isCompact_univ.prod (isCompact_Icc.prod ((finite_singleton (1 : ℝ)).insert (-1)).isCompact))
      |>.image_of_continuousOn (hb.continuousOn.mono (sides_subset_seifertBandBox.trans
        (seifertBandBox_mono one_le_two)))).isClosed)
    (hN.mono_set inter_subset_left) (hB.mono_set hsub) (hgc.mono inter_subset_left)
    ((continuousOn_band hb hb' hG).mono hsub)
    (bijOn_old_frontier hb hb' hXc.isClosed hXc'.isClosed hgb hends)
    (bijOn_band hb' hG sides_subset_seifertBandBox) hagree hmeet
  rw [hb.frontier_seifertCut hXc, hb'.frontier_seifertCut hXc']
  exact ⟨g₁, hg₁N, hg₁c, hg₁b, hold, fun p hp hs =>
    (hside ⟨p, ⟨hp.1, hp.2.1, hs⟩, rfl⟩).trans (hG p hp)⟩

/-- **Back to the levels**: a map of the cut pieces equal to `g₁` on their frontiers gives with `G`
one of the levels equal to `g` on the frontier. -/
theorem exists_pieces_of_seifertCut {K : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : IsSeifertBand X h β) (hb' : IsSeifertBand X' h' β') (hXc : IsCompact X)
    (hends : ∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p)
    (hG : ∀ p ∈ seifertBandBox 1, G (β p) = β' p)
    (hB : HasPiecesOn B G (β '' seifertBandBox 1))
    (hold : EqOn g₁ g (frontier X ∩ seifertCut X β))
    (hside : ∀ p ∈ seifertBandBox 1, (p.2.2 = -1 ∨ p.2.2 = 1) → g₁ (β p) = β' p)
    (hf₁ : HasPiecesOn K f₁ (seifertCut X β)) (hfc : ContinuousOn f₁ (seifertCut X β))
    (hfb : BijOn f₁ (seifertCut X β) (seifertCut X' β'))
    (hfe : EqOn f₁ g₁ (frontier (seifertCut X β))) :
    ∃ f, HasPiecesOn (K + B) f X ∧ ContinuousOn f X ∧ BijOn f X X' ∧ EqOn f g (frontier X) := by
  have hsides : EqOn f₁ G (seifertCut X β ∩ β '' seifertBandBox 1) := by
    rw [hb.inter_seifertCut]
    rintro _ ⟨p, hp, rfl⟩
    have hp₁ := sides_subset_seifertBandBox hp
    rw [hfe (by rw [hb.frontier_seifertCut hXc]; exact Or.inr (mem_image_of_mem β hp)),
      hside p hp₁ hp.2.2, hG p hp₁]
  have hmeet : f₁ '' (seifertCut X β ∩ β '' seifertBandBox 1) =
      seifertCut X' β' ∩ β' '' seifertBandBox 1 := by
    rw [image_congr hsides, hb.inter_seifertCut, hb'.inter_seifertCut, ← image_comp]
    exact image_congr fun p hp => hG p (sides_subset_seifertBandBox hp)
  obtain ⟨f, hfN, hfc', hfb', hfA, hfB⟩ := exists_glue_pair (hb.isCompact_seifertCut hXc).isClosed
    ((isCompact_seifertBandBox 1).image_of_continuousOn
      (hb.continuousOn.mono (seifertBandBox_mono one_le_two))).isClosed
    hf₁ hB hfc (continuousOn_band hb hb' hG) hfb (bijOn_band hb' hG subset_rfl) hsides hmeet
  rw [hb.union_seifertCut] at hfN hfc' hfb'
  rw [hb'.union_seifertCut] at hfb'
  refine ⟨f, hfN, hfc', hfb', fun x hx => ?_⟩
  rcases hb.union_seifertCut.superset (hXc.isClosed.frontier_subset hx) with hc | ⟨p, hp, rfl⟩
  · rw [hfA hc, hfe (by rw [hb.frontier_seifertCut hXc]; exact Or.inl ⟨hx, hc⟩), hold ⟨hx, hc⟩]
  · rw [hfB (mem_image_of_mem β hp), hG p hp, hends p (seifertBandBox_mono one_le_two hp)
      ((hb.mem_frontier_iff p (seifertBandBox_mono one_le_two hp)).1 hx)]

end LowDimensionalTopology.Tower
