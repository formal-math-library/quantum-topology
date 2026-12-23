/-
The points of a joined drawing.
-/
import Canon.Lemmas.CGP.GluingExists.Chart
import Canon.Lemmas.CGP.Union.Figure

/-!
# The points of a joined drawing

A point of a joined drawing in the open cube is a point of one of the two drawings away from the
seam, or a point of the segment of a joint.

## Main results

* `CGP.GluingExists.Seams.low_cases`, `CGP.GluingExists.Seams.high_cases`: the points of the two
  drawings near the seam.
* `CGP.GluingExists.Seams.support_cases`: the points of the joined drawing.
* `CGP.GluingExists.Seams.support_subset_nhd`.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB RibbonGraphB.Diagram QuantumGroup.UnrolledSl2 Set Filter Manifold

noncomputable section

namespace CGP.GluingExists

variable {r : ℕ} [NeZero r]

/-- A point of a diagram is in the open cube or is a point of a face. -/
theorem mem_openCube_or_face {A B : Boundary (WeightModuleB r)} (D : Diagram A B)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ D.support) :
    y ∈ openCube ∨ ∃ top, ∃ a ∈ (if top then B else A).pts, y = (a.1.1, a.1.2, level top) := by
  rcases hy with hy | hy
  · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hy
    by_cases h : ∀ e, D.graph.IsFree (ρ, e) → s ≠ level e
    · exact Or.inl (D.strand_mem_openCube ρ s hs h)
    · push Not at h
      obtain ⟨e, he, rfl⟩ := h
      obtain ⟨top, a, ha, -, -, hv, -⟩ := D.free_end (ρ, e) he
      exact Or.inr ⟨top, a, ha, hv⟩
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hy
    exact Or.inl (D.plaque_mem_openCube c q hq)

namespace FaceGerm

variable {F : ClosedOrientedManifold 2} {Y : Type}
  {c : EuclideanHalfSpace 1 × F.carrier → Y} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → Y}
  {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F}

omit [NeZero r] in
/-- At the top face the collar parameter decreases with the height. -/
theorem strictAntiOn_height (G : FaceGerm c N φ true a p) :
    StrictAntiOn G.height (nearLevel true G.width) :=
  strictAntiOn_of_deriv_neg (convex_nearLevel _ _) G.contDiffOn_height.continuousOn fun z hz => by
    simpa [outward] using G.height_deriv z (interior_subset hz)

omit [NeZero r] in
/-- At the bottom face the collar parameter increases with the height. -/
theorem strictMonoOn_height (G : FaceGerm c N φ false a p) :
    StrictMonoOn G.height (nearLevel false G.width) :=
  strictMonoOn_of_deriv_pos (convex_nearLevel _ _) G.contDiffOn_height.continuousOn fun z hz => by
    simpa [outward] using G.height_deriv z (interior_subset hz)

end FaceGerm

theorem lowCoord_quarter (y : ℝ × ℝ × ℝ) : lowCoord (quarter y) = y := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show 4 * (y.2.2 / 4) = y.2.2
  ring

theorem highCoord_squeeze (y : ℝ × ℝ × ℝ) : highCoord (squeeze true y) = y := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show 2 * ((1 + y.2.2) / 2) - 1 = y.2.2
  ring

variable {R S T : DecoratedSurface r}
  {W₁ : BordismB R.surface S.surface} {W₂ : BordismB S.surface T.surface}
  {X : BordismB R.surface T.surface} {j₁ : W₁.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier} {P : CobordismGraph (S := R) (S' := S) W₁}
  {Q : CobordismGraph (S := S) (S' := T) W₂}

namespace Seams

variable (A : Seams j₁ j₂ P Q) (i : ↥S.marks)

theorem core_of_le {z : ℝ} (hz : z ≤ 1 / 4) :
    A.core i z = ((A.lowEnd i).1.1, (A.lowEnd i).1.2, z) := by
  rw [core, (A.path_low i z hz).1]

theorem core_of_ge {z : ℝ} (hz : 1 / 2 ≤ z) :
    A.core i z = ((A.highEnd i).1.1, (A.highEnd i).1.2, z) := by
  rw [core, (A.path_high i z hz).1]

theorem quarter_eq_core {z : ℝ} (hz : z ≤ 1) :
    quarter ((A.lowEnd i).1.1, (A.lowEnd i).1.2, z) = A.core i (z / 4) :=
  (A.core_of_le i (by linarith)).symm

theorem squeeze_eq_core {z : ℝ} (hz : 0 ≤ z) :
    squeeze true ((A.highEnd i).1.1, (A.highEnd i).1.2, z) = A.core i ((1 + z) / 2) :=
  (A.core_of_ge i (show (1 / 2 : ℝ) ≤ (1 + z) / 2 by linarith)).symm

/-- The lower end of a segment is in the product end below, at the parameter of the bicollar. -/
theorem lo_spec : 4 * (A.joint i).lo ∈ nearLevel true (A.lowGerm i).width ∧
    (A.joint i).level (A.joint i).lo = -(A.lowGerm i).height (4 * (A.joint i).lo) := by
  have h := (A.joint i).low _ ((A.joint i).core_mem _ ⟨le_rfl,
    ((A.joint i).lo_lt.trans (by norm_num)).le.trans (A.joint i).lt_hi.le⟩) (A.joint i).lo_lt
  exact ⟨h.1, h.2.2 (Or.inl (A.joint i).level_lo)⟩

/-- The upper end of a segment is in the product end above, at the parameter of the bicollar. -/
theorem hi_spec : 2 * (A.joint i).hi - 1 ∈ nearLevel false (A.highGerm i).width ∧
    (A.joint i).level (A.joint i).hi = (A.highGerm i).height (2 * (A.joint i).hi - 1) := by
  have h := (A.joint i).high _ ((A.joint i).core_mem _
    ⟨((A.joint i).lo_lt.trans (by norm_num)).le.trans (A.joint i).lt_hi.le, le_rfl⟩)
    (A.joint i).lt_hi
  exact ⟨h.1, h.2.2.2 (Or.inl (A.joint i).level_hi)⟩

/-- The bicollar parameter takes on a segment every value between those at its ends. -/
theorem exists_level_eq {s : ℝ}
    (hs : s ∈ Icc ((A.joint i).level (A.joint i).lo) ((A.joint i).level (A.joint i).hi)) :
    ∃ z ∈ Icc (A.joint i).lo (A.joint i).hi, (A.joint i).level z = s :=
  intermediate_value_Icc (((A.joint i).lo_lt.trans (by norm_num)).le.trans (A.joint i).lt_hi.le)
    (A.joint i).contDiff_level.continuous.continuousOn hs

/-- **The points of the first drawing near the seam.** -/
theorem low_cases {y : ℝ × ℝ × ℝ} (hy : y ∈ P.diagram.support ∩ openCube) :
    quarter y ∈ A.lowDom ∨ ∃ i, ∃ z ∈ nearLevel true (A.lowGerm i).width,
      (A.lowGerm i).height z ≤ A.width ∧ y = ((A.lowEnd i).1.1, (A.lowEnd i).1.2, z) ∧
        (A.joint i).lo < z / 4 := by
  by_cases h : ∀ h, P.chart h y ∉ collarPart W₁.outCollar A.width
  · exact Or.inl ⟨by rw [lowCoord_quarter]; exact ⟨P.support_subset_nhd hy, hy.2⟩,
      by rw [lowCoord_quarter]; exact h⟩
  push Not at h
  obtain ⟨h, q, hq, e⟩ := h
  obtain ⟨i, hi⟩ := A.near_low h y hy q hq e.symm
  obtain ⟨u, v⟩ := q
  obtain rfl : v = i.1.pt := hi
  have hu : 0 < halfLineCoord u := by
    refine lt_of_le_of_ne (halfLineCoord_nonneg u) fun h0 => ?_
    refine P.chart_ne_outEnd h (P.support_subset_nhd hy) i.1.pt ?_
    rw [← e, ← halfLineMk_coord u, ← h0]
  obtain ⟨z₁, hz₁, hz₁'⟩ := (A.good_lowGerm i).1
  obtain ⟨z, hz, hzu⟩ := (A.lowGerm i).exists_height_eq hz₁ hu (le_trans hq hz₁'.le)
  obtain ⟨hm, hc⟩ := (A.lowGerm i).product _ (A.lowGerm i).mem_dom z hz
  rw [hzu, (A.lowGerm i).map_eq, halfLineMk_coord] at hc
  refine Or.inr ⟨i, z, hz, hzu ▸ hq, P.injOn_chart h (P.support_subset_nhd hy) hm
    (e.symm.trans hc.symm), ?_⟩
  by_contra hlo
  obtain ⟨h4, hl⟩ := A.lo_spec i
  have := ((A.lowGerm i).strictAntiOn_height.le_iff_ge h4 hz).2 (by linarith [not_lt.1 hlo])
  linarith [(A.joint i).level_lo, show halfLineCoord u ≤ A.width from hq]

/-- **The points of the second drawing near the seam.** -/
theorem high_cases {y : ℝ × ℝ × ℝ} (hy : y ∈ Q.diagram.support ∩ openCube) :
    squeeze true y ∈ A.highDom ∨ ∃ i, ∃ z ∈ nearLevel false (A.highGerm i).width,
      (A.highGerm i).height z ≤ A.width ∧ y = ((A.highEnd i).1.1, (A.highEnd i).1.2, z) ∧
        (1 + z) / 2 < (A.joint i).hi := by
  by_cases h : ∀ h, Q.chart h y ∉ collarPart W₂.inCollar A.width
  · exact Or.inl ⟨by rw [highCoord_squeeze]; exact ⟨Q.support_subset_nhd hy, hy.2⟩,
      by rw [highCoord_squeeze]; exact h⟩
  push Not at h
  obtain ⟨h, q, hq, e⟩ := h
  obtain ⟨i, hi⟩ := A.near_high h y hy q hq e.symm
  obtain ⟨u, v⟩ := q
  obtain rfl : v = i.1.pt := hi
  have hu : 0 < halfLineCoord u := by
    refine lt_of_le_of_ne (halfLineCoord_nonneg u) fun h0 => ?_
    refine Q.chart_ne_inEnd h (Q.support_subset_nhd hy) i.1.pt ?_
    rw [← e, ← halfLineMk_coord u, ← h0]
    rfl
  obtain ⟨z₁, hz₁, hz₁'⟩ := (A.good_highGerm i).1
  obtain ⟨z, hz, hzu⟩ := (A.highGerm i).exists_height_eq hz₁ hu (le_trans hq hz₁'.le)
  obtain ⟨hm, hc⟩ := (A.highGerm i).product _ (A.highGerm i).mem_dom z hz
  rw [hzu, (A.highGerm i).map_eq, halfLineMk_coord] at hc
  refine Or.inr ⟨i, z, hz, hzu ▸ hq, Q.injOn_chart h (Q.support_subset_nhd hy) hm
    (e.symm.trans hc.symm), ?_⟩
  by_contra hlo
  obtain ⟨h4, hl⟩ := A.hi_spec i
  have := ((A.highGerm i).strictMonoOn_height.le_iff_le h4 hz).2 (by linarith [not_lt.1 hlo])
  linarith [(A.joint i).level_hi, show halfLineCoord u ≤ A.width from hq]

/-- The points of the joined drawing. -/
theorem mem_support_iff {x : ℝ × ℝ × ℝ} : x ∈ A.drawing.support ↔
    (∃ y ∈ P.diagram.support, quarter y = x) ∨
      (∃ i, ∃ t ∈ Icc (1 / 4 : ℝ) (1 / 2), A.core i t = x) ∨
      ∃ y ∈ Q.diagram.support, squeeze true y = x := by
  simp only [Diagram.support_eq_figure, A.figure_fst, A.figure_snd, image_union, image_image,
    mem_union, mem_image, mem_iUnion, mem_range, exists_prop]
  constructor
  · rintro (((⟨w, hw, e⟩ | ⟨_, ⟨i, t, ht, a, -, b, -, c, rfl⟩, e⟩) | ⟨w, hw, e⟩) |
      ⟨_, (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩), q, e⟩)
    exacts [Or.inl ⟨w.1, Or.inl ⟨w, hw, rfl⟩, e⟩, Or.inr (Or.inl ⟨i, t, ht, e⟩),
      Or.inr (Or.inr ⟨w.1, Or.inl ⟨w, hw, rfl⟩, e⟩),
      Or.inl ⟨w.1 q, Or.inr ⟨w, hw, q, rfl⟩, e⟩,
      Or.inr (Or.inr ⟨w.1 q, Or.inr ⟨w, hw, q, rfl⟩, e⟩)]
  · rintro (⟨y, ⟨w, hw, rfl⟩ | ⟨w, hw, q, rfl⟩, e⟩ | ⟨i, t, ht, e⟩ |
      ⟨y, ⟨w, hw, rfl⟩ | ⟨w, hw, q, rfl⟩, e⟩)
    exacts [Or.inl (Or.inl (Or.inl ⟨w, hw, e⟩)), Or.inr ⟨_, Or.inl ⟨w, hw, rfl⟩, q, e⟩,
      Or.inl (Or.inl (Or.inr ⟨_, ⟨i, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, e⟩)),
      Or.inl (Or.inr ⟨w, hw, e⟩), Or.inr ⟨_, Or.inr ⟨w, hw, rfl⟩, q, e⟩]

/-- **The points of the joined drawing in the cube.** -/
theorem support_cases {x : ℝ × ℝ × ℝ} (hx : x ∈ A.drawing.support ∩ openCube) :
    (∃ y ∈ P.diagram.support ∩ openCube, quarter y = x ∧ x ∈ A.lowDom) ∨
      (∃ y ∈ Q.diagram.support ∩ openCube, squeeze true y = x ∧ x ∈ A.highDom) ∨
      ∃ i, ∃ z ∈ Icc (A.joint i).lo (A.joint i).hi, A.core i z = x := by
  rcases A.mem_support_iff.1 hx.1 with ⟨y, hy, rfl⟩ | ⟨i, t, ht, rfl⟩ | ⟨y, hy, rfl⟩
  · rcases mem_openCube_or_face P.diagram hy with hc | ⟨top, a, ha, rfl⟩
    · rcases A.low_cases ⟨hy, hc⟩ with h | ⟨i, z, hz, -, rfl, hlo⟩
      · exact Or.inl ⟨y, ⟨hy, hc⟩, rfl, h⟩
      · exact Or.inr (Or.inr ⟨i, z / 4, ⟨hlo.le, by
          linarith [(A.joint i).lt_hi, hz.1.2]⟩, (A.quarter_eq_core i hz.1.2.le).symm⟩)
    · cases top
      · exact absurd hx.2.2.1 (by simp [quarter, level])
      · obtain ⟨i, rfl⟩ : a ∈ range A.lowEnd := A.range_lowEnd ▸ ha
        exact Or.inr (Or.inr ⟨i, 1 / 4, ⟨(A.joint i).lo_lt.le, by
          linarith [(A.joint i).lt_hi]⟩, (A.quarter_eq_core i le_rfl).symm⟩)
  · exact Or.inr (Or.inr ⟨i, t, ⟨(A.joint i).lo_lt.le.trans ht.1,
      ht.2.trans (A.joint i).lt_hi.le⟩, rfl⟩)
  · rcases mem_openCube_or_face Q.diagram hy with hc | ⟨top, a, ha, rfl⟩
    · rcases A.high_cases ⟨hy, hc⟩ with h | ⟨i, z, hz, -, rfl, hlo⟩
      · exact Or.inr (Or.inl ⟨y, ⟨hy, hc⟩, rfl, h⟩)
      · exact Or.inr (Or.inr ⟨i, (1 + z) / 2, ⟨by
          linarith [(A.joint i).lo_lt, hz.1.1], hlo.le⟩, (A.squeeze_eq_core i hz.1.1.le).symm⟩)
    · cases top
      · obtain ⟨i, rfl⟩ : a ∈ range A.highEnd := A.range_highEnd ▸ ha
        exact Or.inr (Or.inr ⟨i, (1 + 0) / 2, ⟨by
          linarith [(A.joint i).lo_lt], by linarith [(A.joint i).lt_hi]⟩,
          (A.squeeze_eq_core i le_rfl).symm⟩)
      · exact absurd hx.2.2.2 (by simp [squeeze, level])

/-- **The neighbourhood contains the drawing in the cube.** -/
theorem support_subset_nhd : A.drawing.support ∩ openCube ⊆ A.nhd := by
  intro x hx
  rcases A.support_cases hx with ⟨y, -, -, h⟩ | ⟨y, -, -, h⟩ | ⟨i, z, hz, rfl⟩
  exacts [Or.inl (Or.inl h), Or.inl (Or.inr h),
    Or.inr (mem_iUnion.2 ⟨i, (A.joint i).core_mem z hz⟩)]

end Seams

end CGP.GluingExists
