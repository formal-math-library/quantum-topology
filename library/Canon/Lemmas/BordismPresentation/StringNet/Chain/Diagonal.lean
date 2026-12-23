import Canon.Lemmas.BordismPresentation.StringNet.Chain.ConeMap
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Numbering

/-!
# A polygon cut along a diagonal

A diagonal leaves on its left the corners from its end to its start, and with them makes a
polygon, the part of the given one on this side.
-/

namespace BordismPresentation.StringNets

open Set

variable {ι : Type*} {s : Set ι} {next : ι → ι} {pos : ι → ℂ} {a b : ι}

/-- The height of `z` over the chord from the corner `a` to the corner `b`, times its length. -/
def chordHeight (pos : ι → ℂ) (a b : ι) (z : ℂ) : ℝ :=
  cross (pos b - pos a) (z - pos a)

theorem chordHeight_lineMap (x y : ℂ) (t : ℝ) :
    chordHeight pos a b (AffineMap.lineMap x y t) =
      (1 - t) * chordHeight pos a b x + t * chordHeight pos a b y := by
  simp only [chordHeight, cross, AffineMap.lineMap_apply_module, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

@[simp]
theorem chordHeight_left : chordHeight pos a b (pos a) = 0 := by
  simp [chordHeight, cross]

@[simp]
theorem chordHeight_right : chordHeight pos a b (pos b) = 0 :=
  cross_self _

theorem chordHeight_swap (z : ℂ) : chordHeight pos b a z = -chordHeight pos a b z := by
  simp only [chordHeight, cross, Complex.sub_re, Complex.sub_im]; ring

/-- The corners strictly left of the chord or its end. -/
def leftCorners (s : Set ι) (pos : ι → ℂ) (a b : ι) : Set ι :=
  {i | i ∈ s ∧ i ≠ a ∧ 0 ≤ chordHeight pos a b (pos i)}

open Classical in
/-- The next corner of the part on the left of the chord, `none` standing for the chord. -/
noncomputable def cutNext (next : ι → ι) (a b : ι) : Option ι → Option ι
  | none => some b
  | some i => if next i = a then none else some (next i)

/-- The corners of the part on the left of the chord. -/
def cutPos (pos : ι → ℂ) (a : ι) : Option ι → ℂ
  | none => pos a
  | some i => pos i

/-- The index set of the part on the left of the chord. -/
def cutSet (s : Set ι) (pos : ι → ℂ) (a b : ι) : Set (Option ι) :=
  insert none (some '' leftCorners s pos a b)

theorem sideHeight_cut_none (z : ℂ) :
    sideHeight (cutNext next a b) (cutPos pos a) none z = chordHeight pos a b z := rfl

theorem sideHeight_cut_some (i : ι) (z : ℂ) :
    sideHeight (cutNext next a b) (cutPos pos a) (some i) z = sideHeight next pos i z := by
  simp only [sideHeight, cutNext]
  split_ifs with h
  · simp only [cutPos, h]
  · rfl

namespace IsPolygon

variable (h : IsPolygon s next pos) (hd : IsDiagonal s pos a b)
include h hd

omit h in
theorem chord_ne : pos b - pos a ≠ 0 := fun e => by
  obtain ⟨⟨l, -, hl⟩, -⟩ := hd
  simp [e, cross] at hl

/-- Nothing on the boundary lies between two points of the polygon on the line of a diagonal. -/
theorem not_between {i : ι} (hi : i ∈ s) {x y : ℂ} (hxy : x ≠ y) (hx : x ∈ polygon s next pos)
    (hy : y ∈ polygon s next pos) (hx0 : chordHeight pos a b x = 0)
    (hy0 : chordHeight pos a b y = 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    sideHeight next pos i (AffineMap.lineMap x y t) ≠ 0 := by
  intro h0
  rw [sideHeight_lineMap] at h0
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have hP0 := mul_nonneg h1.le (hx i hi)
  have hQ0 := mul_nonneg ht.1.le (hy i hi)
  have ha : sideHeight next pos i x = 0 :=
    (mul_eq_zero.1 (by linarith : (1 - t) * sideHeight next pos i x = 0)).resolve_left h1.ne'
  have hb : sideHeight next pos i y = 0 :=
    (mul_eq_zero.1 (by linarith : t * sideHeight next pos i y = 0)).resolve_left ht.1.ne'
  have hyx : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  obtain ⟨c, hc⟩ := exists_eq_smul_of_cross_eq_zero hyx (v := pos (next i) - pos i) (by
    simp only [sideHeight, cross_sub_right] at ha hb
    rw [cross_swap, cross_sub_right]; linarith)
  obtain ⟨k, hk⟩ := exists_eq_smul_of_cross_eq_zero (chord_ne hd) (v := y - x) (by
    simp only [chordHeight, cross_sub_right] at hx0 hy0
    rw [cross_sub_right]; linarith)
  rw [hk, smul_smul] at hc
  have key : ∀ z, sideHeight next pos i z = c * k * chordHeight pos a b z := by
    intro z
    have e : sideHeight next pos i z =
        cross (pos (next i) - pos i) (z - x) + sideHeight next pos i x := by
      simp only [sideHeight, cross, Complex.sub_re, Complex.sub_im]; ring
    have e' : chordHeight pos a b z = cross (pos b - pos a) (z - x) + chordHeight pos a b x := by
      simp only [chordHeight, cross, Complex.sub_re, Complex.sub_im]; ring
    rw [e, ha, add_zero, hc, cross_smul_left, e', hx0, add_zero]
  obtain ⟨⟨l, hl, hlp⟩, m, hm, hmn⟩ := hd
  have e1 := h.weak i hi l hl
  have e2 := h.weak i hi m hm
  obtain ⟨j, -, hj⟩ := h.strict i hi
  rw [key] at e1 e2 hj
  have hlp' : 0 < chordHeight pos a b (pos l) := hlp
  have hmn' : chordHeight pos a b (pos m) < 0 := hmn
  rcases lt_trichotomy (c * k) 0 with hck | hck | hck
  · nlinarith [mul_neg_of_neg_of_pos hck hlp']
  · rw [hck] at hj; linarith
  · nlinarith [mul_neg_of_pos_of_neg hck hmn']

variable (ha : a ∈ s) (hb : b ∈ s)
include ha hb

/-- A point on the line of the chord that is beyond one of its ends is not in the polygon. -/
theorem mem_segment_of_mem {z : ℂ} (hz : z ∈ polygon s next pos)
    (h0 : chordHeight pos a b z = 0) :
    ∃ t ∈ Icc (0 : ℝ) 1, z = AffineMap.lineMap (pos a) (pos b) t := by
  obtain ⟨t, e⟩ := exists_eq_smul_of_cross_eq_zero (chord_ne hd) h0
  have e' : z = AffineMap.lineMap (pos a) (pos b) t := by
    rw [AffineMap.lineMap_apply_module]
    linear_combination (norm := module) e
  refine ⟨t, ⟨?_, ?_⟩, e'⟩
  · by_contra ht
    have hne : z ≠ pos b := fun e2 => by
      rw [e2] at e
      have : (1 - t) • (pos b - pos a) = 0 := by linear_combination (norm := module) e
      linarith [(smul_eq_zero.1 this).resolve_right (chord_ne hd)]
    refine h.not_between hd ha hne hz (h.pos_mem hb) h0 chordHeight_right
      (t := -t / (1 - t)) ⟨div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).2 (by linarith)⟩ ?_
    have h1 : (1 - t : ℝ) ≠ 0 := by linarith
    have e1 : AffineMap.lineMap z (pos b) (-t / (1 - t)) = pos a := by
      rw [e', AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
      match_scalars <;> field_simp <;> ring
    rw [e1, sideHeight_pos]
  · by_contra ht
    have hne : pos a ≠ z := fun e2 => by
      rw [← e2, sub_self] at e
      linarith [(smul_eq_zero.1 e.symm).resolve_right (chord_ne hd)]
    refine h.not_between hd hb hne (h.pos_mem ha) hz chordHeight_left h0
      (t := t⁻¹) ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩ ?_
    have h1 : t ≠ 0 := by linarith
    have e1 : AffineMap.lineMap (pos a) z t⁻¹ = pos b := by
      rw [AffineMap.lineMap_apply_module', e, smul_smul, inv_mul_cancel₀ h1, one_smul,
        sub_add_cancel]
    rw [e1, sideHeight_pos]

theorem eq_of_chordHeight_eq_zero {i : ι} (hi : i ∈ s)
    (h0 : chordHeight pos a b (pos i) = 0) : i = a ∨ i = b := by
  obtain ⟨t, ⟨ht0, ht1⟩, e⟩ := h.mem_segment_of_mem hd ha hb (h.pos_mem hi) h0
  rcases eq_or_lt_of_le ht0 with rfl | ht0
  · exact .inl (h.injOn hi ha (by simpa using e))
  rcases eq_or_lt_of_le ht1 with rfl | ht1
  · exact .inr (h.injOn hi hb (by simpa using e))
  refine absurd (e ▸ sideHeight_pos (next := next) (pos := pos) i) (h.not_between hd hi ?_
    (h.pos_mem ha) (h.pos_mem hb) chordHeight_left chordHeight_right ⟨ht0, ht1⟩)
  exact fun e => chord_ne hd (by rw [e, sub_self])

/-- After a corner on the left comes one on the left, until the start of the chord. -/
theorem chordHeight_next_nonneg {i : ι} (hi : i ∈ leftCorners s pos a b) :
    0 ≤ chordHeight pos a b (pos (next i)) := by
  obtain ⟨hi, hia, h0⟩ := hi
  rcases eq_or_lt_of_le h0 with h0 | h0
  · obtain rfl := (h.eq_of_chordHeight_eq_zero hd ha hb hi h0.symm).resolve_left hia
    have h1 := h.weak i hi a ha
    simp only [sideHeight, chordHeight, cross, Complex.sub_re, Complex.sub_im] at h1 ⊢
    linarith
  by_contra h1
  rw [not_le] at h1
  set t := chordHeight pos a b (pos i) /
    (chordHeight pos a b (pos i) - chordHeight pos a b (pos (next i))) with ht
  have hden : 0 < chordHeight pos a b (pos i) - chordHeight pos a b (pos (next i)) := by linarith
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos h0 hden, (div_lt_one hden).2 (by linarith)⟩
  have hq : chordHeight pos a b (sidePoint next pos i t) = 0 := by
    rw [sidePoint, chordHeight_lineMap, ht]
    field_simp
    ring
  obtain ⟨u, ⟨hu0, hu1⟩, e⟩ :=
    h.mem_segment_of_mem hd ha hb (h.sidePoint_mem hi (Ioo_subset_Icc_self ht01)) hq
  rcases eq_or_lt_of_le hu0 with rfl | hu0
  · exact h.pos_ne_sidePoint hi ha ht01 (by simpa using e.symm)
  rcases eq_or_lt_of_le hu1 with rfl | hu1
  · exact h.pos_ne_sidePoint hi hb ht01 (by simpa using e.symm)
  refine absurd (e ▸ sideHeight_sidePoint (next := next) (pos := pos) i t) (h.not_between hd hi ?_
    (h.pos_mem ha) (h.pos_mem hb) chordHeight_left chordHeight_right ⟨hu0, hu1⟩)
  exact fun e => chord_ne hd (by rw [e, sub_self])

/-- The corner before the end of the chord is not on its left. -/
theorem next_ne_of_leftCorners {i : ι} (hi : i ∈ leftCorners s pos a b) : next i ≠ b := by
  obtain ⟨hi, hia, h0⟩ := hi
  intro e
  have h1 := h.weak i hi a ha
  rw [sideHeight, e] at h1
  have h2 : chordHeight pos a b (pos i) = 0 := by
    refine le_antisymm ?_ h0
    simp only [chordHeight, cross, Complex.sub_re, Complex.sub_im] at h1 ⊢
    linarith
  obtain rfl := (h.eq_of_chordHeight_eq_zero hd ha hb hi h2).resolve_left hia
  exact h.next_ne hi e

omit h ha in
theorem end_mem_leftCorners : b ∈ leftCorners s pos a b :=
  ⟨hb, fun e => chord_ne hd (by rw [e, sub_self]), chordHeight_right.ge⟩

/-- The part on the left of the chord is a polygon. -/
theorem isPolygon_cut : IsPolygon (cutSet s pos a b) (cutNext next a b) (cutPos pos a) where
  finite := ((h.finite.subset fun _ hi => hi.1).image _).insert _
  nonempty := insert_nonempty _ _
  mapsTo := by
    rintro _ (rfl | ⟨i, hi, rfl⟩)
    · exact .inr ⟨b, IsPolygon.end_mem_leftCorners hd hb, rfl⟩
    · simp only [cutNext]
      split_ifs with e
      · exact .inl rfl
      · exact .inr ⟨_, ⟨h.mapsTo hi.1, e, h.chordHeight_next_nonneg hd ha hb hi⟩, rfl⟩
  injOn_next := by
    rintro _ (rfl | ⟨i, hi, rfl⟩) _ (rfl | ⟨j, hj, rfl⟩) e
    · rfl
    · simp only [cutNext] at e
      split_ifs at e
      exact absurd (Option.some_injective _ e).symm (h.next_ne_of_leftCorners hd ha hb hj)
    · simp only [cutNext] at e
      split_ifs at e
      exact absurd (Option.some_injective _ e) (h.next_ne_of_leftCorners hd ha hb hi)
    · simp only [cutNext] at e
      split_ifs at e with e1 e2
      · rw [h.injOn_next hi.1 hj.1 (e1.trans e2.symm)]
      · rw [h.injOn_next hi.1 hj.1 (Option.some_injective _ e)]
  injOn := by
    rintro _ (rfl | ⟨i, hi, rfl⟩) _ (rfl | ⟨j, hj, rfl⟩) e
    · rfl
    · exact absurd (h.injOn ha hj.1 e).symm hj.2.1
    · exact absurd (h.injOn hi.1 ha e) hi.2.1
    · rw [h.injOn hi.1 hj.1 e]
  weak := by
    rintro _ (rfl | ⟨i, hi, rfl⟩) _ (rfl | ⟨j, hj, rfl⟩)
    · exact (sideHeight_cut_none (pos a)).trans chordHeight_left |>.ge
    · exact (sideHeight_cut_none (pos j)).symm ▸ hj.2.2
    · exact (sideHeight_cut_some i (pos a)).symm ▸ h.weak i hi.1 a ha
    · exact (sideHeight_cut_some i (pos j)).symm ▸ h.weak i hi.1 j hj.1
  strict := by
    obtain ⟨l, hl, hlp⟩ := hd.1
    have hlL : l ∈ leftCorners s pos a b := ⟨hl, fun e => by simp [e, cross] at hlp, hlp.le⟩
    rintro _ (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨some l, .inr ⟨l, hlL, rfl⟩, hlp⟩
    · by_contra hne
      push Not at hne
      have e1 := le_antisymm (hne none (.inl rfl))
        ((sideHeight_cut_some i (pos a)).symm ▸ h.weak i hi.1 a ha)
      have e2 := le_antisymm (hne (some b) (.inr ⟨b, IsPolygon.end_mem_leftCorners hd hb, rfl⟩))
        ((sideHeight_cut_some i (pos b)).symm ▸ h.weak i hi.1 b hb)
      have e3 := le_antisymm (hne (some l) (.inr ⟨l, hlL, rfl⟩))
        ((sideHeight_cut_some i (pos l)).symm ▸ h.weak i hi.1 l hl)
      rw [sideHeight_cut_some] at e1 e2 e3
      simp only [cutPos, sideHeight, cross_sub_right] at e1 e2 e3
      obtain ⟨c, hc⟩ := exists_eq_smul_of_cross_eq_zero (h.next_sub_ne_zero hi.1)
        (v := pos b - pos a) (by rw [cross_sub_right]; linarith)
      have : cross (pos b - pos a) (pos l - pos a) = 0 := by
        rw [hc, cross_smul_left, cross_sub_right]
        rw [show cross (pos (next i) - pos i) (pos l) - cross (pos (next i) - pos i) (pos a) = 0 by
          linarith, mul_zero]
      linarith

/-- The cut gives the part of the polygon on the left of the chord. -/
theorem polygon_cut : polygon (cutSet s pos a b) (cutNext next a b) (cutPos pos a) =
      polygon s next pos ∩ {z | 0 ≤ chordHeight pos a b z} ∧
    openPolygon (cutSet s pos a b) (cutNext next a b) (cutPos pos a) =
      openPolygon s next pos ∩ {z | 0 < chordHeight pos a b z} := by
  have hP := h.isPolygon_cut hd ha hb
  have hsub : polygon (cutSet s pos a b) (cutNext next a b) (cutPos pos a) ⊆
      polygon s next pos := by
    refine hP.polygon_subset_of_convex ?_ ?_
    · intro x hx y hy p q hp hq hpq i hi
      have e : sideHeight next pos i (p • x + q • y) =
          p * sideHeight next pos i x + q * sideHeight next pos i y := by
        have e1 : p • x + q • y = AffineMap.lineMap x y q := by
          rw [AffineMap.lineMap_apply_module, show p = 1 - q by linarith]
        rw [e1, sideHeight_lineMap, show p = 1 - q by linarith]
      rw [e]
      exact add_nonneg (mul_nonneg hp (hx i hi)) (mul_nonneg hq (hy i hi))
    · rintro _ (rfl | ⟨k, hk, rfl⟩)
      · exact h.pos_mem ha
      · exact h.pos_mem hk.1
  constructor
  · refine Subset.antisymm (fun z hz => ⟨hsub hz, hz none (.inl rfl)⟩) ?_
    rintro z ⟨hz, hz0⟩ _ (rfl | ⟨i, hi, rfl⟩)
    · exact hz0
    · rw [sideHeight_cut_some]; exact hz i hi.1
  · refine Subset.antisymm (fun z hz => ⟨fun i hi => ?_, hz none (.inl rfl)⟩) ?_
    · refine lt_of_le_of_ne (hsub (openPolygon_subset hz) i hi) fun e => ?_
      have hopen := isOpen_openPolygon (next := cutNext next a b) (pos := cutPos pos a) hP.finite
      set w : ℂ := -Complex.I * (pos (next i) - pos i) with hw
      have hev : ∀ᶠ ε : ℝ in nhds 0, z + ε • w ∈
          openPolygon (cutSet s pos a b) (cutNext next a b) (cutPos pos a) :=
        (by fun_prop : ContinuousAt (fun ε : ℝ => z + ε • w) 0).preimage_mem_nhds
          (by simpa using hopen.mem_nhds hz)
      obtain ⟨ε, hε, hε0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      have h1 := hsub (openPolygon_subset hε) i hi
      have h2 : sideHeight next pos i (z + ε • w) =
          sideHeight next pos i z - ε * Complex.normSq (pos (next i) - pos i) := by
        simp [sideHeight, cross, hw, Complex.normSq_apply]; ring
      rw [h2, ← e] at h1
      nlinarith [mul_pos (show (0 : ℝ) < ε from hε0)
        (Complex.normSq_pos.2 (h.next_sub_ne_zero hi))]
    · rintro z ⟨hz, hz0⟩ _ (rfl | ⟨i, hi, rfl⟩)
      · exact hz0
      · rw [sideHeight_cut_some]; exact hz i hi.1

end IsPolygon

end BordismPresentation.StringNets
