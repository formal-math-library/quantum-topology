/-
Sticks which turn back at the lower edge.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorArcs
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PictureSets
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.StickPictures

/-!
# Straight sticks and sticks which turn back

A stick of straight lines is the set of the lines of its cable.  A stick whose tangle begins with
a cap alone in the share of two neighbouring lines keeps the column of the two lines apart and is
connected there.

## Main results

* `GilmerMasbaum.stickSet_straight`
* `GilmerMasbaum.stickSet_turnback`
-/

noncomputable section

open Set Function
open Canon.BHMVPlanar (sectorMap stripRow stickColumn stickShare)
open WRT (cableRow)
open Canon.Skein (graphPiece mem_graphPiece)

namespace GilmerMasbaum

/-- The map to the window carries a place in the strip to the place over the interval. -/
theorem sectorMap_strand (c : ℕ) (r : Fin c) (t v : ℝ) :
    sectorMap (3 / 2 * Skein.cableStrand c r t / 2, v) =
      (strandPlace c r t, 7 / 2 + 11 / 2 * v) := by
  ext <;> simp [sectorMap, strandPlace]
  ring

/-- The line of a strand in the strip. -/
theorem stripRow_cableRow (c : ℕ) (r : Fin c) :
    stripRow (cableRow (3 / 2) c) r = 3 / 2 * Skein.cableStrand c r 0 / 2 := by
  simp [stripRow, cableRow, Skein.cableStrand]

/-- A stick of straight lines is made of the lines of its cable. -/
theorem stickSet_straight (c : ℕ) :
    stickSet c (⋃ r, graphPiece (fun _ => stripRow (cableRow (3 / 2) c) r) (-1) 1) =
      strandLines c (Icc (-24) 24) := by
  ext p
  simp only [stickSet, mem_union, mem_image, mem_iUnion, strandLines, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ((⟨q, ⟨r, hq⟩, rfl⟩ | ⟨h, hr⟩) | ⟨h, hr⟩)
    · obtain ⟨⟨h1, h2⟩, h3⟩ := mem_graphPiece.1 hq
      have e : q = (3 / 2 * Skein.cableStrand c r 0 / 2, q.2) :=
        Prod.ext (h3.trans (stripRow_cableRow c r)) rfl
      rw [e, sectorMap_strand]
      exact ⟨⟨by linarith, by linarith⟩, r, rfl⟩
    · exact ⟨⟨h.1, by linarith [h.2]⟩, hr⟩
    · exact ⟨⟨by linarith [h.1], h.2⟩, hr⟩
  · rintro ⟨⟨h1, h2⟩, r, hr⟩
    rcases le_or_gt p.2 (-2) with h | h
    · exact Or.inl (Or.inr ⟨⟨h1, h⟩, r, hr⟩)
    rcases le_or_gt 9 p.2 with h' | h'
    · exact Or.inr ⟨⟨h', h2⟩, r, hr⟩
    refine Or.inl (Or.inl ⟨(3 / 2 * Skein.cableStrand c r 0 / 2, (p.2 - 7 / 2) / (11 / 2)),
      ⟨r, mem_graphPiece.2 ⟨⟨?_, ?_⟩, (stripRow_cableRow c r).symm⟩⟩, ?_⟩)
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · rw [div_le_iff₀ (by norm_num)]; linarith
    · rw [sectorMap_strand]
      exact Prod.ext hr.symm (by ring)

/-- **A stick which turns back**: when a tangle of the strip has, below the level `-1/4`, nothing
in the share of two neighbouring lines but a connected set in their column which meets both, the
stick keeps the column apart and is connected there. -/
theorem stickSet_turnback {n : ℕ} (k : Fin (n + 1)) {U W : Set (ℝ × ℝ)} (hU : IsConnected U)
    (hUW : U ⊆ W) (hUc : U ⊆ {p | p.2 < -(1 / 4) ∧ p.1 ∈ interior (stickColumn (3 / 2) k)})
    (hWU : W ∩ {p | p.2 ≤ -(1 / 4) ∧ p.1 ∈ stickShare (3 / 2) k} ⊆ U)
    (hend : ∀ r, r = k.castSucc ∨ r = k.succ →
      (stripRow (cableRow (3 / 2) (n + 2)) r, -1) ∈ U) :
    IsConnected (stickSet (n + 2) W ∩ columnShare (n + 2) k.castSucc k.succ (17 / 8)) ∧
      stickSet (n + 2) W ⊆ columnGuard (n + 2) k.castSucc k.succ (17 / 8) := by
  set N := n + 2
  have hk : (k.castSucc : ℕ) + 1 = k.succ := by simp
  have hN : (0 : ℝ) < N := by positivity
  -- the two edges in the window
  have hcol : ∀ {x : ℝ}, x ∈ interior (stickColumn (3 / 2) k) → 3 + 2 * x ∈
      Ioo (strandPlace N k.castSucc (-1)) (strandPlace N k.succ 1) := fun {x} hx => by
    simp only [stickColumn, interior_Icc, mem_Ioo] at hx
    simp only [strandPlace, mem_Ioo]
    constructor <;> linarith [hx.1, hx.2]
  have hwide : ∀ r : Fin N, strandPlace N r (-2) < strandPlace N r (-1) ∧
      strandPlace N r 1 < strandPlace N r 2 := fun r => by
    simp only [strandPlace, Skein.cableStrand]
    constructor <;> (gcongr; norm_num)
  have hmid : ∀ r : Fin N, r = k.castSucc ∨ r = k.succ → strandPlace N r 0 ∈
      Ioo (strandPlace N k.castSucc (-1)) (strandPlace N k.succ 1) := by
    intro r hr
    have : (k.castSucc : ℝ) + 1 = k.succ := by simp
    simp only [strandPlace, Skein.cableStrand, Skein.cableCentre, mem_Ioo]
    rcases hr with rfl | rfl <;> constructor <;> field_simp <;> nlinarith
  have hlines : ∀ r : Fin N, ¬(r = k.castSucc ∨ r = k.succ) →
      strandPlace N r 0 ∉ Icc (strandPlace N k.castSucc (-2)) (strandPlace N k.succ 2) := by
    intro r hr h
    refine Canon.BHMVPlanar.notMem_stickShare (lam := 3 / 2) (by norm_num) k (not_or.1 hr) ?_
    simp only [strandPlace, Skein.cableStrand, zero_div, add_zero] at h
    simp only [stickShare, Skein.cableStrand, mem_Icc]
    constructor <;> linarith [h.1, h.2]
  have hguard : ∀ p ∈ stickSet N W,
      p ∈ sectorMap '' U ∪ strandLines N (Icc (-24) (-2)) ∧
        p.1 ∈ Ioo (strandPlace N k.castSucc (-1)) (strandPlace N k.succ 1) ∧ p.2 < 17 / 8 ∨
      (p.1 ∉ Icc (strandPlace N k.castSucc (-2)) (strandPlace N k.succ 2) ∨ 17 / 8 < p.2) := by
    rintro p ((⟨q, hq, rfl⟩ | ⟨hp, r, hr⟩) | ⟨hp, -⟩)
    · by_cases h : q.2 ≤ -(1 / 4) ∧ q.1 ∈ stickShare (3 / 2) k
      · have hqU := hWU ⟨hq, h⟩
        refine Or.inl ⟨Or.inl (mem_image_of_mem _ hqU), hcol (hUc hqU).2, ?_⟩
        show 7 / 2 + 11 / 2 * q.2 < 17 / 8
        linarith [(hUc hqU).1]
      · rcases not_and_or.1 h with h | h
        · refine Or.inr (Or.inr ?_)
          show 17 / 8 < 7 / 2 + 11 / 2 * q.2
          linarith [not_le.1 h]
        · refine Or.inr (Or.inl fun hin => h ?_)
          change 3 + 2 * q.1 ∈ _ at hin
          simp only [strandPlace, mem_Icc] at hin
          simp only [stickShare, mem_Icc]
          constructor <;> linarith [hin.1, hin.2]
    · by_cases h : r = k.castSucc ∨ r = k.succ
      · exact Or.inl ⟨Or.inr ⟨hp, r, hr⟩, hr ▸ hmid r h, by linarith [hp.2]⟩
      · exact Or.inr (Or.inl (hr ▸ hlines r h))
    · exact Or.inr (Or.inr (lt_of_lt_of_le (by norm_num) hp.1))
  refine ⟨?_, fun p hp => (hguard p hp).elim (fun h => Or.inl ⟨h.2.2, h.2.1⟩) Or.inr⟩
  set line := fun r : Fin N => ({strandPlace N r 0} : Set ℝ) ×ˢ Icc (-24 : ℝ) (-2)
  have hset : stickSet N W ∩ columnShare N k.castSucc k.succ (17 / 8) =
      sectorMap '' U ∪ line k.castSucc ∪ line k.succ := by
    ext p
    constructor
    · rintro ⟨hp, hv, hx⟩
      rcases hguard p hp with ⟨h | ⟨hl, r, hr⟩, -⟩ | h | h
      · exact Or.inl (Or.inl h)
      · by_cases h : r = k.castSucc ∨ r = k.succ
        · rcases h with rfl | rfl
          exacts [Or.inl (Or.inr ⟨hr, hl⟩), Or.inr ⟨hr, hl⟩]
        · exact absurd (Ioo_subset_Icc_self hx) (hr ▸ hlines r h)
      · exact absurd (Ioo_subset_Icc_self hx) h
      · exact absurd hv h.le.not_gt
    · have hsh : ∀ {x}, x ∈ Ioo (strandPlace N k.castSucc (-1)) (strandPlace N k.succ 1) →
          x ∈ Ioo (strandPlace N k.castSucc (-2)) (strandPlace N k.succ 2) := fun h =>
        ⟨(hwide _).1.trans h.1, h.2.trans (hwide _).2⟩
      rintro ((⟨q, hq, rfl⟩ | ⟨hr, hl⟩) | ⟨hr, hl⟩)
      · refine ⟨Or.inl (Or.inl (mem_image_of_mem _ (hUW hq))), ?_, hsh (hcol (hUc hq).2)⟩
        show 7 / 2 + 11 / 2 * q.2 < 17 / 8
        linarith [(hUc hq).1]
      all_goals
        refine ⟨Or.inl (Or.inr ⟨hl, _, hr⟩), by linarith [hl.2], ?_⟩
        rw [mem_singleton_iff.1 hr]
      exacts [hsh (hmid _ (Or.inl rfl)), hsh (hmid _ (Or.inr rfl))]
  rw [hset]
  have hline : ∀ r, IsConnected (line r) := fun r =>
    isConnected_singleton.prod (isConnected_Icc (by norm_num))
  have hU' : IsConnected (sectorMap '' U) :=
    hU.image _ (by unfold Canon.BHMVPlanar.sectorMap; fun_prop)
  have htouch : ∀ r, r = k.castSucc ∨ r = k.succ →
      ((strandPlace N r 0, -2) : ℝ × ℝ) ∈ sectorMap '' U ∧
        ((strandPlace N r 0, -2) : ℝ × ℝ) ∈ line r := fun r hr => by
    refine ⟨⟨_, hend r hr, ?_⟩, rfl, right_mem_Icc.2 (by norm_num)⟩
    rw [stripRow_cableRow, sectorMap_strand]
    exact Prod.ext rfl (by norm_num)
  exact (hU'.union ⟨_, htouch _ (Or.inl rfl)⟩ (hline _)).union
    ⟨_, Or.inl (htouch _ (Or.inr rfl)).1, (htouch _ (Or.inr rfl)).2⟩ (hline _)

end GilmerMasbaum

end
