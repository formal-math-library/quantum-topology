/-
The surface of the layering of the sections near the boxes.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.Box
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.Layered
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.LevelRim
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.PlainGap
import Canon.Lemmas.Jordan.CirclePartition

/-!
# The body of the layering of the sections

Off the heights of the boxes the body is the slice.  At a height of a box it is the slice outside
the window, and at the top and the bottom it fills one side of the slice in the window.

## Main results

* `LowDimensionalTopology.Tower.IsSectionLayering.atLevel_mem_body_of_far`,
  `LowDimensionalTopology.Tower.IsSectionLayering.atLevel_mem_body_iff`.
* `LowDimensionalTopology.Tower.IsSectionLayering.body_at_end`: the top and the bottom of a box.

This file contains auxiliary lemmas only.
-/

open Set Filter Topology Jordan Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A Jordan curve has no isolated points. -/
theorem mem_closure_diff_of_isJordanCurve {J F : Set ℂ} (hJ : IsJordanCurve J) (hF : F.Finite)
    {z : ℂ} (hz : z ∈ J) : z ∈ closure (J \ F) := by
  obtain ⟨γ, -, hinj, hγ⟩ := id hJ
  have hne : J.Nontrivial := by
    have hab : Circle.exp 0 ≠ Circle.exp Real.pi := fun h => by
      have h' := congrArg (fun w : Circle => (w : ℂ)) h
      simp at h'
      norm_num at h'
    exact ⟨_, hγ ▸ mem_range_self _, _, hγ ▸ mem_range_self _, hinj.ne hab⟩
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨y, ⟨hyU, hyJ⟩, hy⟩ := accPt_iff_nhds.1
    (hJ.isPreconnected.preperfect_of_nontrivial hne z hz) (U \ (F \ {z}))
    (inter_mem hU ((hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)))
  exact ⟨y, hyU.1, hyJ, fun h => hyU.2 ⟨h, hy⟩⟩

namespace Layering

variable {D : Layering}

/-- A polygon in its gap lies in the body. -/
theorem atLevel_mem_body_of_gapUnion {g : ℕ} {s : ℝ} {z : ℂ}
    (hs : s ∈ Icc (D.level g) (D.level (g + 1))) (hz : z ∈ D.gapUnion g s) :
    atLevel s z ∈ D.body D.fullSpan := by
  simp only [gapUnion, mem_iUnion, exists_prop, mem_inGap] at hz
  obtain ⟨e, rfl, he⟩ := hz
  exact atLevel_mem_body.2 (.inl ⟨e, _, rfl, hs, he⟩)

/-- At a height the body is the polygons in their gaps and the horizontal piece. -/
theorem atLevel_mem_body_fullSpan {s : ℝ} {z : ℂ} (h : atLevel s z ∈ D.body D.fullSpan) :
    (∃ g < D.gapCount, s ∈ Icc (D.level g) (D.level (g + 1)) ∧ z ∈ D.gapUnion g s) ∨
      z ∈ D.cap D.fullSpan s := by
  refine (atLevel_mem_body.1 h).imp_left ?_
  rintro ⟨e, q, hq, hs, hz⟩
  obtain rfl : (D.level (D.gap e), D.level (D.gap e + 1)) = q := Option.some.inj hq
  refine ⟨_, (D.gap e).2, hs, ?_⟩
  simp only [gapUnion, mem_iUnion, exists_prop, mem_inGap]
  exact ⟨e, rfl, hz⟩

theorem mem_starts_fullSpan {s : ℝ} {e : Fin D.tubeCount} :
    e ∈ D.starts D.fullSpan s ↔ D.level (D.gap e) = s := by
  simp [fullSpan]

theorem mem_stops_fullSpan {s : ℝ} {e : Fin D.tubeCount} :
    e ∈ D.stops D.fullSpan s ↔ D.level (D.gap e + 1) = s := by
  simp [fullSpan]

end Layering

variable {T : Finset (Finset Space3)} {S : Set Space3} {c : ℂ} {ρ η : ℝ} {N : ℕ}
  {v : Fin N → Space3} {D : Layering} {j : Fin N} {s : ℝ} {z : ℂ}

namespace IsSectionLayering

/-- The heights of two boxes are apart. -/
theorem eq_of_height (h : IsSectionLayering T S c ρ η v D) {i : Fin N}
    (hi : |s - v i 2| ≤ η) (hj : |s - v j 2| ≤ η) : i = j := by
  rw [abs_le] at hi hj
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hj hi (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hlev := D.strictMono_level
    (show 2 * (i : ℕ) + 1 < 2 * j by have := Fin.lt_def.1 hlt; omega)
  rw [h.level_top, h.level_bottom] at hlev
  linarith

/-- The interval of the heights of a box. -/
theorem mem_Icc_level (h : IsSectionLayering T S c ρ η v D) :
    s ∈ Icc (D.level (2 * j)) (D.level (2 * j + 1)) ↔ |s - v j 2| ≤ η := by
  rw [h.level_bottom, h.level_top, mem_Icc, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- A height is no vertex if it is the top or bottom of a box. -/
theorem ne_height (h : IsSectionLayering T S c ρ η v D) (hv : range v = (vertices T : Set Space3))
    (hη : 0 < η) (hs : |s - v j 2| = η) : ∀ x ∈ vertices T, x 2 ≠ s := by
  intro x hx hxs
  obtain ⟨i, rfl⟩ : x ∈ range v := hv ▸ hx
  obtain rfl := h.eq_of_height (i := i) (by rw [hxs, sub_self, abs_zero]; exact hη.le) hs.le
  rw [hxs, sub_self, abs_zero] at hs
  exact hη.ne hs

variable (hU : S = ⋃ t ∈ T, convexHull ℝ (t : Set Space3))
  (hv : range v = (vertices T : Set Space3))

include hU hv

/-- A point of the slice is between the heights of two vertices. -/
theorem exists_between (hz : z ∈ sliceSet S s) : (∃ i, v i 2 ≤ s) ∧ ∃ i, s ≤ v i 2 := by
  have hne : ¬ sliceSet S s = ∅ := fun h0 => by simp [h0] at hz
  refine ⟨?_, ?_⟩ <;> by_contra hno <;> push Not at hno
  · exact hne (sliceSet_triangles_eq_empty hU (.inl fun x hx => by
      obtain ⟨i, rfl⟩ : x ∈ range v := hv ▸ hx
      exact hno i))
  · exact hne (sliceSet_triangles_eq_empty hU (.inr fun x hx => by
      obtain ⟨i, rfl⟩ : x ∈ range v := hv ▸ hx
      exact hno i))

/-- **Off the boxes' heights the body is the slice.** -/
theorem atLevel_mem_body_of_far (h : IsSectionLayering T S c ρ η v D) (hη : 0 < η)
    (hs : ∀ i, η < |s - v i 2|) : atLevel s z ∈ D.body D.fullSpan ↔ z ∈ sliceSet S s := by
  have habs : |η| = η := abs_of_pos hη
  refine ⟨fun hb => ?_, fun hz => ?_⟩
  · rcases Layering.atLevel_mem_body_fullSpan hb with ⟨g, hg, hsI, hz⟩ | hz
    · rw [h.gapCount_eq] at hg
      obtain ⟨k, rfl | rfl⟩ := g.even_or_odd'
      · exact absurd ((h.mem_Icc_level (j := ⟨k, by omega⟩)).1 hsI) (hs _).not_ge
      · rwa [h.plain ⟨k, by omega⟩ s hsI] at hz
    rw [Layering.cap_eq_empty fun e => ?_] at hz
    · exact hz.elim
    have hg := (D.gap e).2.trans_le h.gapCount_eq.le
    rw [Layering.mem_starts_fullSpan, Layering.mem_stops_fullSpan]
    obtain ⟨k, hk | hk⟩ := (D.gap e : ℕ).even_or_odd'
    · rw [hk, h.level_bottom ⟨k, by omega⟩, h.level_top ⟨k, by omega⟩]
      constructor <;> rintro rfl <;> simpa [habs] using hs ⟨k, by omega⟩
    refine ⟨fun he => ?_, fun he => ?_⟩
    · rw [hk, h.level_top ⟨k, by omega⟩] at he
      subst he
      simpa [habs] using hs ⟨k, by omega⟩
    -- the level over all the boxes
    have hI : s ∈ Icc (D.level (2 * k + 1)) (D.level (2 * k + 1 + 1)) :=
      ⟨by rw [← he, hk]; exact D.strictMono_level.monotone (Nat.le_succ _), by rw [← he, hk]⟩
    obtain ⟨w, hw⟩ : (D.polygon e s).Nonempty :=
      ⟨_, (D.isSimple e s (by rw [hk]; exact hI)).vertex_mem 0⟩
    have hslice : w ∈ sliceSet S s := by
      rw [← h.plain ⟨k, by omega⟩ s hI]
      exact mem_iUnion₂.2 ⟨e, Layering.mem_inGap.2 hk, hw⟩
    obtain ⟨i, hi⟩ := (exists_between hU hv hslice).2
    have hki : k < i := by
      by_contra hle
      have hlev := D.strictMono_level (show 2 * (i : ℕ) + 1 < 2 * k + 2 by omega)
      rw [h.level_top i] at hlev
      rw [hk] at he
      linarith
    have := hs ⟨k + 1, by omega⟩
    rw [← he, hk, show 2 * k + 1 + 1 = 2 * ((⟨k + 1, by omega⟩ : Fin N) : ℕ) by simp; omega,
      h.level_bottom] at this
    simp [habs] at this
  · obtain ⟨⟨i, hi⟩, l, hl⟩ := exists_between hU hv hz
    have hi' : D.level (2 * i + 1) < s := by
      have := hs i
      rw [abs_of_nonneg (sub_nonneg.2 hi)] at this
      rw [h.level_top]
      linarith
    have hl' : s < D.level (2 * l) := by
      have := hs l
      rw [abs_of_nonpos (sub_nonpos.2 hl)] at this
      rw [h.level_bottom]
      linarith
    classical
    have hex : ∃ g, s < D.level (2 * g) := ⟨_, hl'⟩
    obtain ⟨g, hg⟩ : ∃ g, Nat.find hex = g + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      have h0' := Nat.find_spec hex
      rw [h0] at h0'
      linarith [D.strictMono_level.monotone (show 2 * 0 ≤ 2 * (i : ℕ) + 1 by omega)]
    have hlt : g + 1 ≤ l := hg ▸ Nat.find_min' hex hl'
    have hup : s < D.level (2 * (g + 1)) := hg ▸ Nat.find_spec hex
    have hlo : D.level (2 * g) ≤ s := not_lt.1 (Nat.find_min hex (by omega))
    have hlo' : D.level (2 * g + 1) ≤ s := by
      by_contra hlt'
      exact (hs ⟨g, by omega⟩).not_ge
        ((h.mem_Icc_level (j := ⟨g, by omega⟩)).1 ⟨hlo, (not_le.1 hlt').le⟩)
    exact Layering.atLevel_mem_body_of_gapUnion (g := 2 * g + 1) ⟨hlo', hup.le⟩
      (by rwa [h.plain ⟨g, by omega⟩ s ⟨hlo', hup.le⟩])

/-- **At the height of a box** the body is the polygons of its gap and, at the top and the bottom,
the slice and the horizontal piece. -/
theorem atLevel_mem_body_iff (h : IsSectionLayering T S c ρ η v D) (hη : 0 < η)
    (hs : |s - v j 2| ≤ η) : atLevel s z ∈ D.body D.fullSpan ↔
      z ∈ D.gapUnion (2 * j) s ∨ |s - v j 2| = η ∧ (z ∈ sliceSet S s ∨ z ∈ D.cap D.fullSpan s) := by
  have hI := h.mem_Icc_level.2 hs
  have hstrict : |s - v j 2| ≠ η → ∀ k, D.level k ≤ s → s ≤ D.level (k + 1) → k = 2 * j := by
    intro hne k hk hk'
    have hlt := abs_lt.1 (lt_of_le_of_ne hs hne)
    have h₁ := D.strictMono_level.lt_iff_lt.1 (show D.level k < D.level (2 * j + 1) by
      rw [h.level_top]; linarith)
    have h₂ := D.strictMono_level.lt_iff_lt.1 (show D.level (2 * j) < D.level (k + 1) by
      rw [h.level_bottom]; linarith)
    omega
  constructor
  · intro hb
    rcases Layering.atLevel_mem_body_fullSpan hb with ⟨g, hg, hsI, hz⟩ | hz
    · rw [h.gapCount_eq] at hg
      obtain ⟨k, rfl | rfl⟩ := g.even_or_odd'
      · obtain rfl : (⟨k, by omega⟩ : Fin N) = j :=
          h.eq_of_height (h.mem_Icc_level.1 hsI) hs
        exact .inl hz
      · rw [h.plain ⟨k, by omega⟩ s hsI] at hz
        refine .inr ⟨?_, .inl hz⟩
        by_contra hne
        have := hstrict hne _ hsI.1 hsI.2
        omega
    · refine .inr ⟨?_, .inr hz⟩
      by_contra hne
      rw [Layering.cap_eq_empty fun e => ?_] at hz
      · exact hz
      have hlt := abs_lt.1 (lt_of_le_of_ne hs hne)
      have hlev : ∀ k, D.level k ≠ s := fun k he => by
        have h₁ := D.strictMono_level.lt_iff_lt.1 (show D.level k < D.level (2 * j + 1) by
          rw [h.level_top]; linarith)
        have h₂ := D.strictMono_level.lt_iff_lt.1 (show D.level (2 * j) < D.level k by
          rw [h.level_bottom]; linarith)
        omega
      rw [Layering.mem_starts_fullSpan, Layering.mem_stops_fullSpan]
      exact ⟨hlev _, hlev _⟩
  · rintro (hz | ⟨he, hz | hz⟩)
    · exact Layering.atLevel_mem_body_of_gapUnion hI hz
    · rcases (abs_eq hη.le).1 he with he | he
      · have hsI : s ∈ Icc (D.level (2 * j + 1)) (D.level (2 * j + 1 + 1)) := by
          have := D.strictMono_level (show 2 * (j : ℕ) + 1 < 2 * j + 1 + 1 by omega)
          rw [h.level_top] at this ⊢
          constructor <;> linarith
        exact Layering.atLevel_mem_body_of_gapUnion hsI (by rwa [h.plain j s hsI])
      · obtain ⟨i, hi⟩ := (exists_between hU hv hz).1
        have hij : (i : ℕ) < j := by
          by_contra hle
          have := D.strictMono_level.monotone (show 2 * (j : ℕ) ≤ 2 * i by omega)
          rw [h.level_bottom, h.level_bottom] at this
          linarith
        obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        have hsI : s ∈ Icc (D.level (2 * k + 1)) (D.level (2 * k + 1 + 1)) := by
          have hb := h.level_bottom j
          rw [show 2 * (j : ℕ) = 2 * k + 1 + 1 by omega] at hb
          have := D.strictMono_level (show 2 * k + 1 < 2 * k + 1 + 1 by omega)
          constructor <;> linarith
        exact Layering.atLevel_mem_body_of_gapUnion hsI
          (by rwa [h.plain ⟨k, by omega⟩ s hsI])
    · exact Layering.atLevel_mem_body.2 (.inr hz)

/-- At the top and the bottom the horizontal piece is between the polygons of the box and a family
of curves that make up the slice. -/
theorem exists_out (h : IsSectionLayering T S c ρ η v D) (hη : 0 < η) (hs : |s - v j 2| = η) :
    ∃ out : Finset (Fin D.tubeCount), (∀ i ∈ out, IsJordanCurve (D.polygon i s)) ∧
      (∀ i ∈ out, ∀ l ∈ out, i ≠ l → Disjoint (D.polygon i s) (D.polygon l s)) ∧
      ⋃ i ∈ out, D.polygon i s = sliceSet S s ∧
      D.cap D.fullSpan s = levelFill (D.inGap (2 * j)) out fun e => D.polygon e s := by
  classical
  have hinj := D.strictMono_level.injective
  have key : ∀ out : Finset (Fin D.tubeCount), ∀ g,
      (∀ e ∈ out, (D.gap e : ℕ) = g) → s ∈ Icc (D.level g) (D.level (g + 1)) →
      (∀ i ∈ out, IsJordanCurve (D.polygon i s)) ∧
      ∀ i ∈ out, ∀ l ∈ out, i ≠ l → Disjoint (D.polygon i s) (D.polygon l s) := fun out g hg hI =>
    ⟨fun i hi => Layering.isJordanCurve_polygon (by rw [hg i hi]; exact hI),
      fun i hi l hl hne => D.disjoint i l hne (Fin.ext ((hg i hi).trans (hg l hl).symm)) s
        (by rw [hg i hi]; exact hI)⟩
  rcases (abs_eq hη.le).1 hs with he | he
  · have hst : D.level (2 * j + 1) = s := by rw [h.level_top]; linarith
    have hsI : s ∈ Icc (D.level (2 * j + 1)) (D.level (2 * j + 1 + 1)) :=
      ⟨hst.le, hst.symm.le.trans (D.strictMono_level.monotone (Nat.le_succ _))⟩
    have h₁ : D.starts D.fullSpan s = D.inGap (2 * j + 1) := by
      ext e
      rw [Layering.mem_starts_fullSpan, Layering.mem_inGap, ← hst, hinj.eq_iff]
    have h₂ : D.stops D.fullSpan s = D.inGap (2 * j) := by
      ext e
      rw [Layering.mem_stops_fullSpan, Layering.mem_inGap, ← hst, hinj.eq_iff]
      omega
    obtain ⟨hJ, hd⟩ := key _ _ (fun e he => Layering.mem_inGap.1 he) hsI
    exact ⟨_, hJ, hd, h.plain j s hsI, by rw [Layering.cap, h₁, h₂, levelFill_comm]⟩
  · have hst : D.level (2 * j) = s := by rw [h.level_bottom]; linarith
    have hmem : ∀ e, e ∈ D.stops D.fullSpan s ↔ (D.gap e : ℕ) + 1 = 2 * j := fun e => by
      rw [Layering.mem_stops_fullSpan, ← hst, hinj.eq_iff]
    have h₁ : D.starts D.fullSpan s = D.inGap (2 * j) := by
      ext e
      rw [Layering.mem_starts_fullSpan, Layering.mem_inGap, ← hst, hinj.eq_iff]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · have hem : D.stops D.fullSpan s = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
        have := (hmem e).1 he
        omega
      refine ⟨∅, by simp, by simp, Eq.symm ?_, by rw [Layering.cap, h₁, hem]⟩
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
      obtain ⟨i, hi⟩ := (exists_between hU hv hz).1
      have := D.strictMono_level.monotone (show 2 * (j : ℕ) ≤ 2 * i by omega)
      rw [h.level_bottom, h.level_bottom] at this
      linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hsI : s ∈ Icc (D.level (2 * k + 1)) (D.level (2 * k + 1 + 1)) :=
      ⟨hst ▸ D.strictMono_level.monotone (by omega), by
        rw [← hst, show 2 * (j : ℕ) = 2 * k + 1 + 1 by omega]⟩
    have h₂ : D.stops D.fullSpan s = D.inGap (2 * k + 1) := by
      ext e
      rw [hmem, Layering.mem_inGap]
      omega
    obtain ⟨hJ, hd⟩ := key _ _ (fun e he => Layering.mem_inGap.1 he) hsI
    exact ⟨_, hJ, hd, h.plain ⟨k, by omega⟩ s hsI, by rw [Layering.cap, h₁, h₂]⟩

/-- **The top and the bottom of a box.**  Outside the window the body is the slice, inside it
changes only at the slice, where both sides differ, and on the rim it follows the polygons. -/
theorem body_at_end (h : IsSectionLayering T S c ρ η v D) (hR : IsRounding T c ρ η)
    (hflatS : ∃ F : Set ℂ, F.Finite ∧ ∀ z ∈ sliceSet S s, z ∉ F → ∃ d : ℂ, d ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, (y ∈ sliceSet S s) ↔ ∃ r : ℝ, y - z = r • d)
    (hs : |s - v j 2| = η) :
    (∀ z ∉ window c ρ (v j), (atLevel s z ∈ D.body D.fullSpan ↔ z ∈ sliceSet S s)) ∧
    (∀ z ∈ window c ρ (v j), z ∉ sliceSet S s → atLevel s z ∈ D.body D.fullSpan →
      ∀ᶠ y in 𝓝 z, y ∈ window c ρ (v j) → atLevel s y ∈ D.body D.fullSpan) ∧
    (∀ z ∈ frontier (window c ρ (v j)), z ∉ sliceSet S s →
      (atLevel s z ∈ D.body D.fullSpan ↔ z ∈ D.gapUnion (2 * j) s)) ∧
    ∀ z ∈ sliceSet S s, z ∈ interior (window c ρ (v j)) →
      z ∈ closure {y | y ∈ window c ρ (v j) ∧ y ∉ sliceSet S s ∧
          atLevel s y ∈ D.body D.fullSpan} ∧
        z ∈ closure {y | y ∈ window c ρ (v j) ∧ atLevel s y ∉ D.body D.fullSpan} := by
  classical
  have hη := hR.height_pos
  obtain ⟨out, houtJ, hout, hslice, hcap⟩ := h.exists_out hU hv hη hs
  have hI := h.mem_Icc_level.2 hs.le
  have hK : IsCompact (window c ρ (v j)) := isCompact_window hR.ne_zero
  have hw : planeProj (v j) ∈ interior (window c ρ (v j)) :=
    planeProj_mem_interior_window hR.ne_zero hR.width_pos
  set J : Fin D.tubeCount → Set ℂ := fun e => D.polygon e s with hJdef
  set mid := D.inGap (2 * j) with hmiddef
  have hmidgap : ∀ i ∈ mid, s ∈ Icc (D.level (D.gap i)) (D.level (D.gap i + 1)) := fun i hi => by
    rw [Layering.mem_inGap.1 hi]
    exact hI
  have hu : ∀ i, i ∈ mid ∨ i ∈ out → IsJordanCurve (J i) := fun i hi =>
    hi.elim (fun hi => Layering.isJordanCurve_polygon (hmidgap i hi)) (houtJ i)
  have hmid : ∀ i ∈ mid, ∀ l ∈ mid, i ≠ l → Disjoint (J i) (J l) := fun i hi l hl hne =>
    D.disjoint i l hne
      (Fin.ext ((Layering.mem_inGap.1 hi).trans (Layering.mem_inGap.1 hl).symm)) s (hmidgap i hi)
  have heq : ∀ y ∉ window c ρ (v j), y ∈ ⋃ i ∈ mid, J i ↔ y ∈ ⋃ i ∈ out, J i := fun y hy => by
    rw [hslice]
    exact h.box_off j s hI y hy
  obtain ⟨F, hF, hflat⟩ := h.box_flat j s hI
  have hdense : ∀ y ∈ frontier (window c ρ (v j)), ∀ G : Set ℂ, G.Finite →
      y ∈ closure (frontier (window c ρ (v j)) \ G) := fun y hy G hG =>
    mem_closure_frontier_window_diff hR.ne_zero hR.width_pos hy hG
  have hopen : ∀ y ∈ frontier (window c ρ (v j)), y ∈ ⋃ i ∈ mid, J i → y ∉ ⋃ i ∈ out, J i →
      ∀ᶠ x in 𝓝 y, x ∈ frontier (window c ρ (v j)) → x ∈ ⋃ i ∈ mid, J i := fun y hy hyU hyO =>
    (((Continuous.prodMk_right s).tendsto y).eventually
      (h.box_open j s hI y hy hyU (hslice ▸ hyO))).mono fun x hx hxf => hx hI hxf
  have hsub := levelFill_subset_window hu hmid hout hK convex_window heq hF hflat
  -- the body in the window off the slice is where the slice encloses oddly
  have hbody : ∀ y ∈ window c ρ (v j), y ∉ sliceSet S s →
      (atLevel s y ∈ D.body D.fullSpan ↔ y ∈ oddInside out J) := fun y hy hyS => by
    rw [h.atLevel_mem_body_iff hU hv hη hs.le, hcap,
      ← mem_levelFill_union_iff hu hmid hout hK convex_window hw heq (h.box_interior j s hI) hF
        hflat (h.box_even j s hI) hdense hopen hy (hslice ▸ hyS)]
    simp only [hs, hyS, true_and, false_or]
    rfl
  have hclosed : IsClosed (sliceSet S s) := hslice ▸
    (out.isCompact_biUnion fun i hi => (houtJ i hi).isCompact).isClosed
  have hconst : ∀ y ∉ sliceSet S s, ∀ᶠ x in 𝓝 y, (x ∈ oddInside out J ↔ y ∈ oddInside out J) :=
    fun y hy => eventually_mem_oddInside_iff (fun i hi => (houtJ i hi).isCompact.isClosed)
      fun i hi hyi => hy (hslice ▸ mem_iUnion₂.2 ⟨i, hi, hyi⟩)
  refine ⟨fun z hz => ?_, fun z hz hzS hzb => ?_, fun z hz hzS => ?_, fun z hz hzi => ?_⟩
  · rw [h.atLevel_mem_body_iff hU hv hη hs.le, h.box_off j s hI z hz, hcap]
    simp only [hs, true_and]
    exact ⟨fun h' => h'.elim id fun h' => h'.elim id fun h' => absurd (hsub h') hz, .inl⟩
  · filter_upwards [hconst z hzS, hclosed.isOpen_compl.mem_nhds hzS] with y hy hyS hyW
    rw [hbody y hyW hyS, hy, ← hbody z hz hzS]
    exact hzb
  · rw [hbody z (hK.isClosed.frontier_subset hz) hzS,
      ← mem_rim_iff hu hmid hout hK convex_window hw heq (h.box_interior j s hI) hF hflat
        (h.box_even j s hI) hdense hopen hz (hslice ▸ hzS)]
    rfl
  obtain ⟨G, hG, hGflat⟩ := hflatS
  obtain ⟨i, hi, hzJ⟩ : ∃ i ∈ out, z ∈ J i := mem_iUnion₂.1 (hslice.symm ▸ hz) |>.imp
    fun i ⟨hi, h'⟩ => ⟨hi, h'⟩
  -- near a flat point both sides appear
  suffices H : ∀ U ∈ 𝓝 z, (∃ y ∈ U, y ∈ window c ρ (v j) ∧ y ∉ sliceSet S s ∧
      atLevel s y ∈ D.body D.fullSpan) ∧
      ∃ y ∈ U, y ∈ window c ρ (v j) ∧ atLevel s y ∉ D.body D.fullSpan from
    ⟨mem_closure_iff_nhds.2 fun U hU' => (H U hU').1,
      mem_closure_iff_nhds.2 fun U hU' => (H U hU').2⟩
  intro U hU'
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.1 (inter_mem hU' (isOpen_interior.mem_nhds hzi))
  obtain ⟨q, hqV, hqJ, hqG⟩ := mem_closure_iff.1
    (mem_closure_diff_of_isJordanCurve (houtJ i hi) hG hzJ) V hVo hzV
  have hqS : q ∈ sliceSet S s := hslice ▸ mem_iUnion₂.2 ⟨i, hi, hqJ⟩
  obtain ⟨d, hd, hline⟩ := hGflat q hqS hqG
  obtain ⟨ε, hε, hflip⟩ := eventually_oddInside_flips houtJ hout hd (by rwa [hslice])
  have htend : ∀ a : ℝ, Tendsto (fun e : ℝ => q + (a * e : ℝ) * Complex.I * d) (𝓝[>] 0) (𝓝 q) :=
    fun a => ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds).trans (by simp)
  obtain ⟨e, ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, he⟩ :=
    ((((htend 1).eventually ((hVo.eventually_mem hqV).and
      (hline.and (Metric.ball_mem_nhds q hε)))).and
      ((htend (-1)).eventually ((hVo.eventually_mem hqV).and
        (hline.and (Metric.ball_mem_nhds q hε))))).and self_mem_nhdsWithin).exists
  have him : ∀ a : ℝ, ((q + (a : ℂ) * Complex.I * d - q) / d).im = a := fun a => by
    rw [add_sub_cancel_left, mul_div_assoc, div_self hd]
    simp
  have hoff : ∀ a : ℝ, a ≠ 0 → ∀ y, y = q + (a : ℂ) * Complex.I * d →
      ((y ∈ sliceSet S s) ↔ ∃ r : ℝ, y - q = r • d) → y ∉ sliceSet S s := by
    rintro a ha y rfl hy hyS
    obtain ⟨r, hr⟩ := hy.1 hyS
    have := him a
    rw [hr, Complex.real_smul, mul_div_assoc, div_self hd] at this
    simp only [mul_one, Complex.ofReal_im] at this
    exact ha this.symm
  have hn₁ := hoff (1 * e) (by simpa using (mem_Ioi.1 he).ne') _ rfl h₂
  have hn₂ := hoff (-1 * e) (by simpa using (mem_Ioi.1 he).ne') _ rfl h₅
  have hW : ∀ y ∈ V, y ∈ U ∧ y ∈ window c ρ (v j) := fun y hy =>
    ⟨(hV hy).1, interior_subset (hV hy).2⟩
  have hiff := hflip _ h₃ _ h₆ (by rw [him, one_mul]; exact he)
    (by rw [him, neg_one_mul]; exact neg_neg_of_pos he)
  by_cases hodd : q + ((1 * e : ℝ) : ℂ) * Complex.I * d ∈ oddInside out J
  · exact ⟨⟨_, (hW _ h₁).1, (hW _ h₁).2, hn₁, (hbody _ (hW _ h₁).2 hn₁).2 hodd⟩,
      _, (hW _ h₄).1, (hW _ h₄).2, fun hb => hiff.1 hodd ((hbody _ (hW _ h₄).2 hn₂).1 hb)⟩
  · exact ⟨⟨_, (hW _ h₄).1, (hW _ h₄).2, hn₂,
        (hbody _ (hW _ h₄).2 hn₂).2 (not_not.1 fun hb => hodd (hiff.2 hb))⟩,
      _, (hW _ h₁).1, (hW _ h₁).2, fun hb => hodd ((hbody _ (hW _ h₁).2 hn₁).1 hb)⟩

end IsSectionLayering

end LowDimensionalTopology.Tower
