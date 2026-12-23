/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Loops.Tracks

/-!
# The part over the sector of a figure straight in the windows

A figure near the loops which is one straight strand in every window has a straight ball as its
part in the column over the sector: the ends of that column lie in the middles of the windows.

## Main results

* `ShortProofs.SurgeryHQFT.isStraightBall_sector`: the straight ball.
-/

open scoped ContDiff Topology
open Set Filter CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB
open FieldTheoryResults.SurgeryHQFT SkeinStructure.GraphBasis

noncomputable section

universe v u

namespace ShortProofs.SurgeryHQFT

variable {C : Type u} {g : ℕ}

/-- A point of a track lies on it at the angle by which it is given, up to whole turns. -/
theorem mem_loopTrack_singleton {i : ℕ} {c : C} {S : Set ℝ} {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.1)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ loopTrack g i c S)
    (e : z.1 = loopPlace g p) : z ∈ loopTrack g i c {p.2.2} := by
  obtain ⟨φ, -, α, hα, β, hβ, ε, rfl⟩ := hz
  have hR : (0 : ℝ) < loopRadius i := by
    simp only [loopRadius]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  obtain ⟨-, -, m, hm⟩ :=
    (loopPlace_eq_iff (p := (0, loopRadius i, φ)) (q := p) hR hp).1 e
  rw [← loopTrack_shift g i c {p.2.2} m, image_singleton]
  exact ⟨φ, hm, α, hα, β, hβ, ε, rfl⟩

/-- Inside the column the bends stay over the open interval. -/
theorem legPath_mem {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (t : ℝ) : legPath y t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := legBlend_mem t
  simp only [legPath]
  constructor <;> nlinarith [hy.1, hy.2]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Limits.HasZeroMorphisms C]
  {a : Fin g → C} {τ : ℝ → ℝ}

/-- **The part over the sector is a straight ball.** -/
theorem isStraightBall_sector (hg : 0 < g) (hτ : IsPortMap g (rowPort a) τ) {G : Figure C}
    (hGN : PointsIn G (loopNear g))
    (hwin : ∀ i : Fin g, IsStraightOver (windowColumn g i) midHeights (some (a i)) G) :
    IsStraightBall (loopRow a) (loopRow a) (1 / 12) (columnPart G (sectorColumn g τ)) := by
  obtain ⟨U, hU⟩ := exists_isChartInto_sectorColumn (C := C) hg hτ
  have hpi := Real.pi_pos
  -- the part in the middles of the windows
  have htrack := fun i => window_track (hwin i)
  -- a point of the column in the neighbourhood is in a window or between the legs
  have hcases : ∀ p ∈ column, sectorColumn g τ p ∈ loopNear g →
      (∃ i : Fin g, sectorColumn g τ p ∈ windowColumn g i '' overSquare midHeights) ∨
        (p.1, p.2.1) ∈ openSquare ∧ p.2.2 ∈ Ioo (2 / 9 : ℝ) (7 / 9) := by
    intro p hp hN
    rcases loopNear_cases hg hτ hN with ⟨i, hi, h⟩ | ⟨q, hq, hq', e⟩
    · exact Or.inl ⟨⟨i, hi⟩, h⟩
    · have hqc : q ∈ column := ⟨⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩,
        by linarith [hq'.1], by linarith [hq'.2]⟩
      obtain rfl := hU.2.2.2.1 (hU.2.1 hqc) (hU.2.1 hp) e
      exact Or.inr ⟨hq, hq'⟩
  -- over a window the part is made of bent lines
  have hline : ∀ z ∈ (columnPart G (sectorColumn g τ)).1, ∀ i : Fin g,
      sectorColumn g τ z.1 ∈ windowColumn g i '' overSquare midHeights →
        z ∈ rowLines (loopRow a) legPath {z.1.2.2} := by
    intro z hz i hi
    have hpos : 0 < sectorSpan g τ z.1.2 :=
      (flat_of_sector (g := g) (φ := Real.pi) (show sectorSpan g τ z.1.2 ∈ _ from
        ⟨by linarith [(sectorSpan_mem hg hτ hz.1.1.2 z.1.2.2).1],
          by linarith [(sectorSpan_mem hg hτ hz.1.1.2 z.1.2.2).2]⟩)
        ⟨by linarith, by linarith⟩).1
    have h := mem_loopTrack_singleton
      (p := (sheetHeight g / 2 * (2 * z.1.1 - 1), sectorSpan g τ z.1.2, sectorTurn z.1.2.2)) hpos
      ((htrack i).subset ⟨hz.2, hi⟩) rfl
    change _ ∈ loopTrack g i (a i) {sectorTurn z.1.2.2} at h
    rw [← image_singleton (f := sectorTurn)] at h
    obtain ⟨z', hz', e⟩ := (map_rowLines_sector hτ {z.1.2.2}).superset (mem_iUnion_of_mem i h)
    obtain ⟨b, hb, t, ht, r⟩ := hz'
    have hz'c : z'.1 ∈ column := by
      obtain ⟨x, -, y, -, k, rfl⟩ := r
      obtain ⟨-, -, hy⟩ := RibbonDiagramB.boundary_point_shape hb
      obtain rfl : t = z.1.2.2 := ht
      exact ⟨⟨⟨by norm_num, by norm_num⟩, Ioo_subset_Icc_self (legPath_mem hy _)⟩,
        Ioo_subset_Icc_self hz.1.2⟩
    obtain rfl := hU.eq_of_push_eq hz'c (columnSlab_subset_column hz.1) e
    exact ⟨b, hb, t, ht, r⟩
  -- the ends
  have hend : ∀ S ⊆ Ioo (-1 : ℝ) 2, (∀ t ∈ S, t < 1 / 9 ∨ 8 / 9 < t) →
      (∀ t ∈ S, ∃ m : ℤ, sectorTurn t + (m : ℝ) * (2 * Real.pi) ∈
        Icc (-(11 / 16 * Real.pi)) (11 / 16 * Real.pi)) →
      ∀ z, z ∈ (columnPart G (sectorColumn g τ)).1 ∧ z.1.2.2 ∈ S ↔
        z ∈ rowLines (loopRow a) (fun y _ => y) S := by
    intro S hS hfree hangle z
    rw [← rowLines_legPath_of_free _ hfree]
    constructor
    · rintro ⟨hz, ht⟩
      rcases hcases z.1 (columnSlab_subset_column hz.1) (hGN.1 _ hz.2) with ⟨i, hi⟩ | ⟨-, hb⟩
      · obtain ⟨b, hb, t, rfl, r⟩ := hline z hz i hi
        exact ⟨b, hb, _, ht, r⟩
      · exfalso
        rcases hfree _ ht with h | h <;> linarith [hb.1, hb.2]
    · intro hz
      have hp := (map_rowLines_sector hτ S).subset (mem_image_of_mem _ hz)
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      obtain ⟨_, ⟨t, ht, rfl⟩, r⟩ := hi
      obtain ⟨m, hm⟩ := hangle t ht
      have hw : _ ∈ loopTrack g i (a i) {sectorTurn t} := ⟨_, rfl, r⟩
      rw [← loopTrack_shift g i (a i) {sectorTurn t} m, image_singleton] at hw
      obtain ⟨φ, rfl, r'⟩ := hw
      have hG := (htrack i).superset ⟨_, hm, r'⟩
      obtain ⟨b, hb, u, hu, x, hx, y, hy, k, rfl⟩ := hz
      obtain ⟨-, -, hb'⟩ := RibbonDiagramB.boundary_point_shape hb
      exact ⟨⟨⟨⟨⟨by norm_num, by norm_num⟩, Ioo_subset_Icc_self (legPath_mem hb' u)⟩, hS hu⟩,
        hG.1⟩, hu⟩
  obtain ⟨v₁, v₂, -, -, -, -, v₃, v₄⟩ := sectorTurn_values
  refine ⟨by norm_num, by norm_num, fun z => ?_, fun z => ?_, fun z hz hzz => ?_, fun w hw q => ?_⟩
  · refine Iff.trans ⟨fun h => ⟨h.1, h.1.1.2.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
      (hend _ (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) (fun t ht => Or.inl (by linarith [ht.2]))
        (fun t ht => ⟨0, ?_⟩) z)
    have h₁ := strictMono_sectorTurn.monotone ht.1.le
    have h₂ := strictMono_sectorTurn.monotone ht.2
    rw [v₁] at h₁
    rw [v₂] at h₂
    constructor <;> push_cast <;> linarith
  · refine Iff.trans ⟨fun h => ⟨h.1, h.2, h.1.1.2.2⟩, fun h => ⟨h.1, h.2.1⟩⟩
      (hend _ (fun t ht => ⟨by linarith [ht.1], ht.2⟩) (fun t ht => Or.inr (by linarith [ht.1]))
        (fun t ht => ⟨-1, ?_⟩) z)
    have h₁ := strictMono_sectorTurn.monotone ht.1
    have h₂ := strictMono_sectorTurn.monotone ht.2.le
    rw [show (1 : ℝ) - 1 / 12 = 11 / 12 by norm_num, v₃] at h₁
    rw [v₄] at h₂
    constructor <;> push_cast <;> linarith
  · rcases hcases z.1 (columnSlab_subset_column hz.1) (hGN.1 _ hz.2) with ⟨i, hi⟩ | ⟨h, -⟩
    · obtain ⟨b, hb, t, -, x, -, y, -, k, rfl⟩ := hline z hz i hi
      obtain ⟨-, -, hb'⟩ := RibbonDiagramB.boundary_point_shape hb
      exact ⟨⟨⟨by norm_num, by norm_num⟩, legPath_mem hb' t⟩, hzz⟩
    · exact ⟨h, hzz⟩
  · rcases hcases (w.1 q) (hw.1 q) (hGN.2 _ hw.2 q) with ⟨i, hi⟩ | ⟨h, h'⟩
    · exact ((hwin i).2 _ hw.2 q hi).elim
    · exact ⟨h, by linarith [h'.1], by linarith [h'.2]⟩

end ShortProofs.SurgeryHQFT

end
