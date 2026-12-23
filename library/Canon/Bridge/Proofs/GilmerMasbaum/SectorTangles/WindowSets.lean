/-
The sets of lollipops and sticks in the strip round a hole.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PictureSets
import Canon.Bridge.Proofs.GilmerMasbaum.SectorPicture
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarMatchings

/-!
# The sets of lollipops and sticks in the strip round a hole

Two lollipops on the two sides of a hole are the picture of the strip round the hole with straight
rows in the box, continued by the lines of their cables.  A change of the levels which keeps those
of the strip carries this picture, with the tails of the strip, to the part of the lollipops at
the new levels, and the rest consists of lines only.  The same holds for sticks.

## Main results

* `GilmerMasbaum.lowerSet_union_upperSet`, `GilmerMasbaum.inter_levels_lowerSet_upperSet`
* `GilmerMasbaum.inter_levels_stickSet`
* `GilmerMasbaum.disjoint_lowerSet_upperSet_cylinder`
-/

noncomputable section

open Set Function
open Canon (PlanarMatching)
open Canon.BHMVPlanar (PetalBox netHeight petalCentre petalRow petalStrand petalSide sidePiece
  boxEnd sectorMap sectorInv sectorSet mirror stripRow)
open Canon.PlanarMatching (petalSize)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.BoxAlgebra.TailEnds (stripTails)
open WRT (cableRow)

namespace GilmerMasbaum

variable {c c' : ℕ}

private theorem strandPlace_centre (c : ℕ) (r : Fin c) :
    strandPlace c r 0 = cableRow (3 / 2) c r := by
  simp [strandPlace, cableRow, Skein.cableStrand]

/-- A change of the levels which keeps those of the strip carries a picture of the strip with its
tails to the part of the picture, continued by lines, at the new levels. -/
theorem inter_levels_union_lines {K : Set (ℝ × ℝ)} (hK : ∀ z ∈ K, |z.1| ≤ 10 ∧ |z.2| ≤ 10)
    (c c' : ℕ) {h : ℝ → ℝ} (hh : ∀ x, |x| ≤ 10 → h x = x) (hm : StrictMono h)
    (hb : range h ⊆ Ioo (-24 : ℝ) 24) :
    {z ∈ K ∪ (strandLines c (Icc (-24) (-2)) ∪ strandLines c' (Icc 9 24)) | z.2 ∈ range h} =
        (fun z : ℝ × ℝ => (h z.1, h z.2)) '' (K ∪ sectorMap ''
          stripTails (stripRow (cableRow (3 / 2) c)) (stripRow (cableRow (3 / 2) c'))) ∧
      {z ∈ K ∪ (strandLines c (Icc (-24) (-2)) ∪ strandLines c' (Icc 9 24)) | z.2 ∉ range h} =
        {z ∈ strandLines c (Icc (-24) (-2)) ∪ strandLines c' (Icc 9 24) | z.2 ∉ range h} := by
  have hfix : ∀ z ∈ K, (h z.1, h z.2) = z := fun z hz =>
    Prod.ext (hh _ (hK z hz).1) (hh _ (hK z hz).2)
  have hline : ∀ (n : ℕ) (r : Fin n), h (strandPlace n r 0) = strandPlace n r 0 := fun n r => by
    refine hh _ ?_
    have := (WRT.cableRow_spec (lam := 3 / 2) ⟨by norm_num, le_rfl⟩ n).1 r
    rw [strandPlace_centre]
    rw [abs_lt] at this
    rw [abs_le]
    constructor <;> linarith
  have h2 : h (-2) = -2 := hh _ (by norm_num)
  have h9 : h 9 = 9 := hh _ (by norm_num [abs_of_pos])
  refine ⟨?_, ?_⟩
  swap
  · ext z
    refine ⟨?_, fun ⟨hz, hl⟩ => ⟨.inr hz, hl⟩⟩
    rintro ⟨hz | hz, hl⟩
    · exact absurd ⟨z.2, hh _ (hK z hz).2⟩ hl
    · exact ⟨hz, hl⟩
  ext z
  constructor
  · rintro ⟨hz | hz | hz, v, hv⟩
    · exact ⟨z, .inl hz, hfix z hz⟩
    all_goals
      obtain ⟨hlev, r, hr⟩ := hz
      refine ⟨(z.1, v), .inr ⟨sectorInv (z.1, v), ?_, Canon.BHMVPlanar.sectorMap_sectorInv _⟩,
        Prod.ext (by rw [hr]; exact hline _ r) hv⟩
    · refine .inl ⟨?_, r, by simp [sectorInv, stripRow, hr, strandPlace_centre]⟩
      have hv2 : v ≤ -2 := hm.le_iff_le.1 (by rw [hv, h2]; exact hlev.2)
      simp only [sectorInv]
      linarith
    · refine .inr ⟨?_, r, by simp [sectorInv, stripRow, hr, strandPlace_centre]⟩
      have hv9 : 9 ≤ v := hm.le_iff_le.1 (by rw [hv, h9]; exact hlev.1)
      simp only [sectorInv]
      linarith
  · rintro ⟨w, hw, rfl⟩
    refine ⟨?_, w.2, rfl⟩
    rcases hw with hw | ⟨q, hq | hq, rfl⟩
    · exact .inl (show (h w.1, h w.2) ∈ K by rw [hfix w hw]; exact hw)
    all_goals
      obtain ⟨hlev, r, hr⟩ := hq
      have hp : (sectorMap q).1 = strandPlace _ r 0 := by
        rw [strandPlace_centre]
        simp only [sectorMap, hr, stripRow]
        ring
    · refine .inr (.inl ⟨⟨(hb ⟨_, rfl⟩).1.le, ?_⟩, r, by simp only [hp, hline]⟩)
      exact h2 ▸ hm.monotone (by simp only [sectorMap]; linarith : (sectorMap q).2 ≤ -2)
    · refine .inr (.inr ⟨⟨?_, (hb ⟨_, rfl⟩).2.le⟩, r, by simp only [hp, hline]⟩)
      exact h9 ▸ hm.monotone (by simp only [sectorMap]; linarith : 9 ≤ (sectorMap q).2)

section Box

variable {e e' : ℕ} (B : ∀ j, PetalBox (netHeight 1) (petalCentre j) (![e] j) (![e'] j))

/-- The strands of two petals are their parts beside the box and straight rows in it. -/
theorem strands_union_eq :
    (⋃ i, petalStrand ![e] 0 i) ∪ mirror (netHeight 1) '' (⋃ i, petalStrand ![e'] 0 i) =
      (⋃ s, ⋃ w, sidePiece B 0 s w) ∪
        (B 0).chart '' {p | (∃ r, p.1 = (B 0).row r) ∧ |p.2| < 1} := by
  have harc : ∀ a : Fin 1 → ℕ,
      (⋃ i : Fin (a 0), Canon.BHMVPlanar.petalArc a 0 (B 0).scale i.rev) =
        ⋃ i, Canon.BHMVPlanar.petalArc a 0 (B 0).scale i := fun a =>
    Fin.rev_surjective.iUnion_comp fun i => Canon.BHMVPlanar.petalArc a 0 (B 0).scale i
  have hbool : ∀ S : Bool → Set (ℝ × ℝ), (⋃ s, S s) = S true ∪ S false := fun S => iSup_bool_eq
  simp only [Canon.BHMVPlanar.image_chart_row, hbool, sidePiece, iUnion_sumElim, petalSide,
    ← image_iUnion, harc,
    Canon.BHMVPlanar.petalStrand_eq (B 0).scale_pos (B 0).scale_le, iUnion_union_distrib,
    image_union]
  ext p
  simp only [mem_union]
  tauto

/-- Two lollipops are the picture of the strip, straight rows in the box and lines. -/
theorem lowerSet_union_upperSet (T₁ T₂ : Set (ℝ × ℝ)) :
    lowerSet e c T₁ ∪ upperSet e' c' T₂ =
      sectorMap '' sectorSet B T₁ T₂ ∪ (B 0).chart '' {p | (∃ r, p.1 = (B 0).row r) ∧ |p.2| < 1} ∪
        (strandLines c (Icc (-24) (-2)) ∪ strandLines c' (Icc 9 24)) := by
  simp only [lowerSet, upperSet, sectorSet, image_image, Canon.BHMVPlanar.sectorMap_sectorInv,
    image_id']
  calc
    _ = T₁ ∪ ((⋃ i, petalStrand ![e] 0 i) ∪
          mirror (netHeight 1) '' ⋃ i, petalStrand ![e'] 0 i) ∪ T₂ ∪
        (strandLines c (Icc (-24) (-2)) ∪ strandLines c' (Icc 9 24)) := by ac_rfl
    _ = _ := by rw [strands_union_eq B]; ac_rfl

/-- At the levels of a change which keeps those of the strip, two lollipops are the picture of the
strip with its tails and straight rows in the box; elsewhere they are lines. -/
theorem inter_levels_lowerSet_upperSet {T₁ T₂ : Set (ℝ × ℝ)}
    {Q : PlanarMatching c (petalSize ![e])} {R : PlanarMatching (petalSize ![e']) c'} {k₁ k₂ : ℕ}
    (h₁ : IsPlanarTangle (cableRow (3 / 2) c) (petalRow ![e]) (-2) (-(4 / 5)) T₁ Q k₁)
    (h₁x : ∀ z ∈ T₁, |z.1 - 3| < 2)
    (h₂ : IsPlanarTangle (petalRow ![e']) (cableRow (3 / 2) c') (netHeight 1 + 4 / 5) 9 T₂ R k₂)
    (h₂x : ∀ z ∈ T₂, |z.1 - 3| < 2)
    {h : ℝ → ℝ} (hh : ∀ x, |x| ≤ 10 → h x = x) (hm : StrictMono h)
    (hb : range h ⊆ Ioo (-24 : ℝ) 24) :
    {z ∈ lowerSet e c T₁ ∪ upperSet e' c' T₂ | z.2 ∈ range h} =
        (fun z : ℝ × ℝ => (h z.1, h z.2)) '' (sectorMap '' (sectorSet B T₁ T₂ ∪
          stripTails (stripRow (cableRow (3 / 2) c)) (stripRow (cableRow (3 / 2) c')))) ∪
          (B 0).chart '' {p | (∃ r, p.1 = (B 0).row r) ∧ |p.2| < 1} ∧
      {z ∈ lowerSet e c T₁ ∪ upperSet e' c' T₂ | z.2 ∉ range h} =
        {z ∈ strandLines c (Icc (-24) (-2)) ∪ strandLines c' (Icc 9 24) | z.2 ∉ range h} := by
  have hY : (netHeight 1 : ℝ) = 7 := by norm_num [netHeight]
  set row := (B 0).chart '' {p | (∃ r, p.1 = (B 0).row r) ∧ |p.2| < 1} with hrow
  have hc : petalCentre (0 : Fin 1) = 3 := by simp [petalCentre]
  have hrowb : ∀ z ∈ row, |z.1| ≤ 10 ∧ |z.2| ≤ 10 := by
    rintro _ ⟨p, ⟨⟨r, hr⟩, -⟩, rfl⟩
    obtain ⟨hx, hy, hy'⟩ := Canon.BHMVPlanar.chart_bounds (B := B) (j := 0) (p := p)
      (hr ▸ ((B 0).abs_row_lt r).le.trans (by norm_num))
    rw [abs_lt] at hx
    simp only [abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hc, hY]
  have hsect : ∀ z ∈ sectorMap '' sectorSet B T₁ T₂, |z.1| ≤ 10 ∧ |z.2| ≤ 10 := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [Canon.BHMVPlanar.sectorMap_sectorInv]
    simp only [abs_le]
    rcases hp with (hp | hp) | hp
    · obtain ⟨h3, h4⟩ := abs_lt.1 (h₁x p hp)
      obtain ⟨h5, h6⟩ := h₁.level_mem hp
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · obtain ⟨s, hp⟩ := mem_iUnion.1 hp
      obtain ⟨w, hp⟩ := mem_iUnion.1 hp
      obtain ⟨hx, ⟨hy, hy'⟩, -⟩ := Canon.BHMVPlanar.sidePiece_bounds (B := B)
        Canon.BHMVPlanar.four_le_netHeight_one hp
      rw [abs_lt] at hx
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hc, hY]
    · obtain ⟨h3, h4⟩ := abs_lt.1 (h₂x p hp)
      obtain ⟨h5, h6⟩ := h₂.level_mem hp
      rw [hY] at h5
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hfix : (fun z : ℝ × ℝ => (h z.1, h z.2)) '' row = row :=
    (image_congr fun z hz => show (h z.1, h z.2) = z from
      Prod.ext (hh _ (hrowb z hz).1) (hh _ (hrowb z hz).2)).trans (image_id' row)
  obtain ⟨hin, hout⟩ := inter_levels_union_lines
    (K := sectorMap '' sectorSet B T₁ T₂ ∪ row) (fun z hz => hz.elim (hsect z) (hrowb z))
    c c' hh hm hb
  rw [lowerSet_union_upperSet B]
  refine ⟨hin.trans ?_, hout⟩
  rw [union_right_comm, ← image_union, image_union, hfix]

/-- Two lollipops miss the sides of the cylinder of the meridians in the box. -/
theorem disjoint_lowerSet_upperSet_cylinder {T₁ T₂ : Set (ℝ × ℝ)}
    {Q : PlanarMatching c (petalSize ![e])} {R : PlanarMatching (petalSize ![e']) c'} {k₁ k₂ : ℕ}
    (h₁ : IsPlanarTangle (cableRow (3 / 2) c) (petalRow ![e]) (-2) (-(4 / 5)) T₁ Q k₁)
    (h₂ : IsPlanarTangle (petalRow ![e']) (cableRow (3 / 2) c') (netHeight 1 + 4 / 5) 9 T₂ R k₂) :
    Disjoint (lowerSet e c T₁ ∪ upperSet e' c' T₂)
      ((B 0).chart '' {q | |q.1| = 3 / 4 ∧ |q.2| ≤ 4 / 5}) := by
  have hY : (netHeight 1 : ℝ) = 7 := by norm_num [netHeight]
  rw [Set.disjoint_right, lowerSet_union_upperSet B]
  rintro _ ⟨q, ⟨hq₁, hq₂⟩, rfl⟩ hmem
  have hq : |q.1| ≤ 1 := by rw [hq₁]; norm_num
  obtain ⟨-, hy, hy'⟩ := (B 0).chart_mem q hq
  rcases hmem with (⟨_, ⟨p, hp, rfl⟩, e'⟩ | ⟨p, ⟨⟨r, hr⟩, -⟩, e'⟩) | hl
  · rw [Canon.BHMVPlanar.sectorMap_sectorInv] at e'
    subst e'
    rcases hp with (hp | hp) | hp
    · linarith [(h₁.level_mem hp).2]
    · obtain ⟨s, hp⟩ := mem_iUnion.1 hp
      obtain ⟨w, hp⟩ := mem_iUnion.1 hp
      have h2 : -1 ≤ q.2 ∧ q.2 ≤ 1 := abs_le.1 (hq₂.trans (by norm_num))
      have e2 := congrArg (fun z : ℝ × ℝ => |z.2|) (Canon.BHMVPlanar.eq_boxEnd_of_chart_mem
        (B := B) Canon.BHMVPlanar.four_le_netHeight_one hq h2 hp)
      have e3 : |q.2| = 1 := by
        cases s <;> simpa [boxEnd] using e2
      rw [e3] at hq₂
      norm_num at hq₂
    · linarith [(h₂.level_mem hp).1, hY]
  · obtain rfl := (B 0).injective e'
    rw [hr] at hq₁
    linarith [(B 0).abs_row_lt r]
  · rcases hl with ⟨hlev, -⟩ | ⟨hlev, -⟩
    · linarith [hlev.2]
    · linarith [hlev.1, hY]

end Box

/-- At the levels of a change which keeps those of the strip, a stick is the tangle of the strip
with its tails; elsewhere it is lines. -/
theorem inter_levels_stickSet {W : Set (ℝ × ℝ)}
    (hW : ∀ w ∈ W, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1)
    {h : ℝ → ℝ} (hh : ∀ x, |x| ≤ 10 → h x = x) (hm : StrictMono h)
    (hb : range h ⊆ Ioo (-24 : ℝ) 24) :
    {z ∈ stickSet c W | z.2 ∈ range h} =
        (fun z : ℝ × ℝ => (h z.1, h z.2)) '' (sectorMap '' (W ∪
          stripTails (stripRow (cableRow (3 / 2) c)) (stripRow (cableRow (3 / 2) c)))) ∧
      {z ∈ stickSet c W | z.2 ∉ range h} =
        {z ∈ strandLines c (Icc (-24) (-2)) ∪ strandLines c (Icc 9 24) | z.2 ∉ range h} := by
  have hK : ∀ z ∈ sectorMap '' W, |z.1| ≤ 10 ∧ |z.2| ≤ 10 := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hx, hy, hy'⟩ := hW w hw
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    simp only [sectorMap, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rw [stickSet, union_assoc, image_union]
  exact inter_levels_union_lines hK c c hh hm hb

end GilmerMasbaum

end
