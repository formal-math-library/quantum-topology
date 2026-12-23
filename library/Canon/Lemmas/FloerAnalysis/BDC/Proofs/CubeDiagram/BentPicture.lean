/-
Layouts of pictures with smoothed crossings present the resolutions.
-/
import Canon.Lemmas.BranchedCover.BridgeLink.Proofs.FromPicture
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.BentLayout
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.PictureLayout

/-!
# Smoothed layouts of pictures

In a layout from a picture, smoothing crossings with straight chords gives data that fits the
picture with the same crossings smoothed, so the data with bent chords has the link of every
resolution of the code.

## Main definitions

* `FloerAnalysis.BDC.StripLayout.IsPictured`: a layout from a picture.

## Main results

* `FloerAnalysis.BDC.StripLayout.IsPictured.coarseEquivalent`: the link of a smoothed layout.
* `FloerAnalysis.BDC.exists_isPictured`: every picture has such a layout.
-/

open Set Metric Diagram BranchedCover BranchedCover.BridgeModel
open scoped Manifold

noncomputable section

namespace FloerAnalysis.BDC

open StripModel

/-- Coordinates of the frame of a crossing from coordinates of its strip. -/
def axesScale (q : ℝ × ℝ) (z : ℂ) : ℝ × ℝ :=
  (q.1 * z.re, q.2 * z.im)

theorem image_axesScale_segment (q : ℝ × ℝ) (P Q : ℂ) :
    axesScale q '' segment ℝ P Q = PD.segSet (axesScale q P) (axesScale q Q) := by
  rw [segment_eq_image', image_image]
  refine image_congr fun t _ => ?_
  simp only [axesScale, PD.segPoint, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  refine Prod.ext ?_ ?_ <;> simp <;> ring

/-- The four straight pieces of the diagonals of a crossing outside the arcs to be smoothed. -/
def outerPieces (k : ℝ × ℝ) : Set (ℝ × ℝ) :=
  PD.segSet (-1, 0) (-k.1, 0) ∪ PD.segSet (0, -1) (0, -k.2) ∪ PD.segSet (-k.1 / 2, 0) (1, 0) ∪
    PD.segSet (0, k.2 / 2) (0, 1)

theorem mem_segSet_fst {a b : ℝ} (hab : a ≤ b) (p : ℝ × ℝ) :
    p ∈ PD.segSet (a, 0) (b, 0) ↔ p.2 = 0 ∧ p.1 ∈ Icc a b := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨by simp [PD.segPoint], ?_, ?_⟩ <;> simp [PD.segPoint] <;> nlinarith [ht.1, ht.2]
  · rintro ⟨h0, h1, h2⟩
    rcases hab.eq_or_lt with rfl | hlt
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Prod.ext (by simp [PD.segPoint]; linarith)
        (by simp [PD.segPoint, h0])⟩
    · refine ⟨(p.1 - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, Prod.ext ?_ (by simp [PD.segPoint, h0])⟩
      simp [PD.segPoint]
      field_simp [sub_ne_zero.2 hlt.ne']
      ring

theorem mem_segSet_snd {a b : ℝ} (hab : a ≤ b) (p : ℝ × ℝ) :
    p ∈ PD.segSet (0, a) (0, b) ↔ p.1 = 0 ∧ p.2 ∈ Icc a b := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨by simp [PD.segPoint], ?_, ?_⟩ <;> simp [PD.segPoint] <;> nlinarith [ht.1, ht.2]
  · rintro ⟨h0, h1, h2⟩
    rcases hab.eq_or_lt with rfl | hlt
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Prod.ext (by simp [PD.segPoint, h0])
        (by simp [PD.segPoint]; linarith)⟩
    · refine ⟨(p.2 - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, Prod.ext (by simp [PD.segPoint, h0]) ?_⟩
      simp [PD.segPoint]
      field_simp [sub_ne_zero.2 hlt.ne']
      ring

theorem lowerEnd_ne_zero {e : ℤˣ} {n : ℕ} (r : LowerRole n) (b : Bool) : lowerEnd e r b ≠ 0 := by
  intro h
  cases r with
  | cross => cases b <;> simp [lowerEnd, Complex.ext_iff] at h
  | gap => cases b <;> simp [lowerEnd, Complex.ext_iff] at h
  | leg i => cases b <;> simp [lowerEnd, Complex.I_ne_zero] at h
  | hit j side =>
    have h' := congrArg (along e) h
    simp only [lowerEnd, along_point] at h'
    simp [along] at h'
    linarith [le_level (j : ℕ)]

namespace StripLayout

variable {D : PD} {g : ℕ}

/-- The layout comes from the picture, with the scales `q` on the axes. -/
structure IsPictured (L : StripLayout g D.Crossing) (path : D.Dart → List (ℝ × ℝ))
    (q : D.Crossing → ℝ × ℝ) : Prop where
  /-- The picture. -/
  picture : D.IsPicture path []
  union_eq : (⋃ i, L.data.upper i) ∪ (⋃ i, L.data.lower i) =
    toPlane '' D.stateShadow path [] (fun _ => none)
  scale : ∀ c, PD.IsScale (q c)
  /-- Near the crossing the strip has the coordinates of the frame. -/
  place_eq : ∀ c z, along (L.turn c) z ≤ 20 →
    L.place c z = toPlane (D.frame path c (axesScale (q c) z))

namespace IsPictured

variable {L : StripLayout g D.Crossing} {path : D.Dart → List (ℝ × ℝ)} {q : D.Crossing → ℝ × ℝ}
  (h : L.IsPictured path q)

theorem toPlane_toPlane (p : ℝ × ℝ) : BridgeLink.toPlane (toPlane p) = p :=
  toPlane.symm_apply_apply p

include h

theorem plane_place {c : D.Crossing} {z : ℂ} (hz : z.re ∈ Icc (-2) 2 ∧ z.im ∈ Icc (-2) 2) :
    BridgeLink.toPlane (L.place c z) = D.frame path c (axesScale (q c) z) := by
  rw [h.place_eq c z, toPlane_toPlane]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  rcases across_along_cases (L.turn c) z with ⟨-, e⟩ | ⟨-, e⟩ <;> linarith

theorem plane_place_zero (c : D.Crossing) :
    BridgeLink.toPlane (L.place c 0) = D.centre path c := by
  rw [h.plane_place (by simp), ← PD.frame_zero]
  simp [axesScale]

/-- The two new arcs of a smoothing are the middle segments of its chains. -/
theorem image_chords (c : D.Crossing) (b : Bool) :
    BridgeLink.toPlane '' (L.place c '' (crossChord b ∪ gapChord b)) =
      D.frame path c '' (PD.segSet (axesScale (q c) (underEnd b))
          (axesScale (q c) ⟨-(1 / 2), 0⟩) ∪
        PD.segSet (axesScale (q c) ⟨-1, 0⟩) (axesScale (q c) (underEnd !b))) := by
  rw [← image_axesScale_segment, ← image_axesScale_segment, ← image_union, image_image, image_image]
  refine image_congr fun z hz => h.plane_place ?_
  have hs : z ∈ smoothArc (L.turn c) (-(1 / 5)) (some b) false (.cross : LowerRole (L.num c)) ∨
      z ∈ smoothArc (L.turn c) (-(1 / 5)) (some b) false (.gap : LowerRole (L.num c)) := hz
  rcases hs with hs | hs
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := smoothArc_small (by norm_num) (Or.inl rfl) hs
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := smoothArc_small (by norm_num) (Or.inr rfl) hs
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The piece of a smoothing: the outer pieces and the new arcs. -/
theorem statePiece_some (c : D.Crossing) (b : Bool) :
    D.statePiece path c (some (b, q c)) = D.frame path c '' outerPieces (q c) ∪
      BridgeLink.toPlane '' (L.place c '' (crossChord b ∪ gapChord b)) := by
  rw [h.image_chords, ← image_union]
  show {z | ∃ e ∈ PD.chainSegs (q c) b, z ∈ D.frame path c '' PD.segSet e.1 e.2} = _
  ext p
  cases b <;>
    simp only [PD.chainSegs, cond_false, cond_true, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, mem_ofPred_eq, image_union, mem_union, outerPieces,
      axesScale, underEnd, Bool.not_false, Bool.not_true, mul_zero, mul_neg, mul_one,
      mul_one_div, neg_div] <;>
    simp only [PD.segSet_comm] <;>
    tauto

/-- The piece of a crossing left: the outer pieces and the two lower arcs in the middle. -/
theorem statePiece_none_subset (c : D.Crossing) {p : ℝ × ℝ}
    (hp : p ∈ D.statePiece path c none) :
    p ∈ D.frame path c '' outerPieces (q c) ∨ ∃ z, (z ∈ lowerArc (L.turn c)
        (.cross : LowerRole (L.num c)) ∨ z ∈ lowerArc (L.turn c) (.gap : LowerRole (L.num c))) ∧
      BridgeLink.toPlane (L.place c z) = p := by
  obtain ⟨v, hv, rfl⟩ := hp
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := h.scale c
  simp only [mem_union, mem_segSet_fst (show (-1 : ℝ) ≤ 1 by norm_num),
    mem_segSet_snd (show (-1 : ℝ) ≤ 1 by norm_num)] at hv
  by_cases ho : v ∈ outerPieces (q c)
  · exact Or.inl (mem_image_of_mem _ ho)
  simp only [outerPieces, mem_union, mem_segSet_fst (show (-1 : ℝ) ≤ -(q c).1 by linarith),
    mem_segSet_snd (show (-1 : ℝ) ≤ -(q c).2 by linarith),
    mem_segSet_fst (show -(q c).1 / 2 ≤ (1 : ℝ) by linarith),
    mem_segSet_snd (show (q c).2 / 2 ≤ (1 : ℝ) by linarith), mem_Icc, not_or, not_and, not_le] at ho
  have hmem : (⟨v.1 / (q c).1, v.2 / (q c).2⟩ : ℂ) ∈
        lowerArc (L.turn c) (.cross : LowerRole (L.num c)) ∨
      (⟨v.1 / (q c).1, v.2 / (q c).2⟩ : ℂ) ∈ lowerArc (L.turn c) (.gap : LowerRole (L.num c)) := by
    rcases hv with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · right
      refine mem_lowerArc_gap.2 ⟨by simp [h0], ?_, ?_⟩
      · rw [le_div_iff₀ a0]
        by_contra hc
        linarith [ho.1.1.1 h0 h1]
      · rw [div_le_iff₀ a0]
        by_contra hc
        linarith [ho.1.2 h0 (by linarith)]
    · left
      refine mem_lowerArc_cross.2 ⟨by simp [h0], ?_, ?_⟩
      · rw [le_div_iff₀ b0]
        by_contra hc
        linarith [ho.1.1.2 h0 h1]
      · rw [div_le_iff₀ b0]
        by_contra hc
        linarith [ho.2 h0 (by linarith)]
  refine Or.inr ⟨_, hmem, ?_⟩
  rw [h.plane_place]
  · exact congrArg _ (Prod.ext (mul_div_cancel₀ _ a0.ne') (mul_div_cancel₀ _ b0.ne'))
  · rcases hmem with hm | hm
    · obtain ⟨h0, h1, h2⟩ := mem_lowerArc_cross.1 hm
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · obtain ⟨h0, h1, h2⟩ := mem_lowerArc_gap.1 hm
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The middle lower arcs are in the piece of the crossing, and meet its outer pieces only at
their ends. -/
theorem mem_statePiece_none {c : D.Crossing} {z : ℂ} {r : LowerRole (L.num c)}
    (hr : r = .cross ∨ r = .gap) (hz : z ∈ lowerArc (L.turn c) r) :
    (z.re ∈ Icc (-2) 2 ∧ z.im ∈ Icc (-2) 2) ∧
      (|(axesScale (q c) z).1| + |(axesScale (q c) z).2| < 1) ∧
      BridgeLink.toPlane (L.place c z) ∈ D.statePiece path c none := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := h.scale c
  have key : (z.re = 0 ∧ z.im ∈ Icc (-1) (1 / 2)) ∨ (z.im = 0 ∧ z.re ∈ Icc (-1) (-(1 / 2))) := by
    rcases hr with rfl | rfl
    exacts [Or.inl (mem_lowerArc_cross.1 hz), Or.inr (mem_lowerArc_gap.1 hz)]
  have hz' : z.re ∈ Icc (-2) 2 ∧ z.im ∈ Icc (-2) 2 := by
    rcases key with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ <;> rw [e] <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hlt : |(axesScale (q c) z).1| + |(axesScale (q c) z).2| < 1 := by
    rcases key with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · simp only [axesScale, e, mul_zero, abs_zero, zero_add, abs_mul, abs_of_pos b0]
      nlinarith [(abs_le.2 ⟨h1, by linarith⟩ : |z.im| ≤ 1), abs_nonneg z.im]
    · simp only [axesScale, e, mul_zero, abs_zero, add_zero, abs_mul, abs_of_pos a0]
      nlinarith [(abs_le.2 ⟨h1, by linarith⟩ : |z.re| ≤ 1), abs_nonneg z.re]
  refine ⟨hz', hlt, ?_⟩
  rw [h.plane_place hz']
  refine mem_image_of_mem _ ?_
  obtain ⟨h1, h2⟩ := abs_le.1 (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hlt.le)
  obtain ⟨h3, h4⟩ := abs_le.1 (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hlt.le)
  rcases key with ⟨e, -⟩ | ⟨e, -⟩
  · exact Or.inr ((mem_segSet_snd (by norm_num) _).2 ⟨by simp [axesScale, e], h3, h4⟩)
  · exact Or.inl ((mem_segSet_fst (by norm_num) _).2 ⟨by simp [axesScale, e], h1, h2⟩)

/-- An end, and the middle, are in the outer pieces. -/
theorem axesScale_mem_outerPieces (c : D.Crossing) {z : ℂ} {r : LowerRole (L.num c)}
    (hr : r = .cross ∨ r = .gap) (hz : z = 0 ∨ ∃ b, z = lowerEnd (L.turn c) r b) :
    axesScale (q c) z ∈ outerPieces (q c) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := h.scale c
  simp only [outerPieces, mem_union, mem_segSet_fst (show (-1 : ℝ) ≤ -(q c).1 by linarith),
    mem_segSet_snd (show (-1 : ℝ) ≤ -(q c).2 by linarith),
    mem_segSet_fst (show -(q c).1 / 2 ≤ (1 : ℝ) by linarith),
    mem_segSet_snd (show (q c).2 / 2 ≤ (1 : ℝ) by linarith), mem_Icc, axesScale]
  rcases hz with rfl | ⟨b, rfl⟩
  · simp only [Complex.zero_re, Complex.zero_im, mul_zero]
    exact Or.inl (Or.inr ⟨trivial, by linarith, zero_le_one⟩)
  · rcases hr with rfl | rfl <;> cases b <;> simp [lowerEnd]
    · exact Or.inl (Or.inl (Or.inr (by linarith)))
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl (Or.inl (Or.inl (by linarith)))
    · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)

variable {y : ℝ} (hy : y ∈ Ioo (-(2 / 5)) 0) (v : D.Crossing → Option Bool)

/-- What the straight smoothing draws. -/
theorem smoothedData_union :
    BridgeLink.toPlane '' ((⋃ i, (L.smoothedData hy v fun _ => false).upper i) ∪
        ⋃ i, (L.smoothedData hy v fun _ => false).lower i) =
      D.stateShadow path [] (fun c => (v c).map fun b => (b, q c)) := by
  have hold : ∀ p, p ∈ D.stateShadow path [] (fun _ => none) → ∃ w,
      (w ∈ ⋃ i, L.data.upper i) ∨ (w ∈ ⋃ i, L.data.lower i) := fun p hp =>
    ⟨toPlane p, h.union_eq.ge (mem_image_of_mem _ hp)⟩
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hmid : ∀ c (z : ℂ) (r : LowerRole (L.num c)), (r = .cross ∨ r = .gap) →
        z ∈ lowerArc (L.turn c) r → L.place c z = w → w ∈ ⋃ i, L.data.upper i →
        BridgeLink.toPlane w ∈ D.frame path c '' outerPieces (q c) := by
      intro c z r hr hz e hu
      subst e
      have hz' := (h.mem_statePiece_none hr hz).1
      rw [h.plane_place hz']
      refine mem_image_of_mem _ (h.axesScale_mem_outerPieces c hr ?_)
      have hs := smoothArc_inter_upperSet (e := L.turn c) hy none false (r := r)
        (by rwa [smoothArc_none]) ((L.mem_upper_iff_upperSet (lowerArc_subset_strip r hz)).1 hu)
      rcases hs with ⟨⟨r', b⟩, e⟩ | ⟨e, -⟩
      · refine Or.inr ⟨b, ?_⟩
        by_cases hrr : r' = r
        · rw [e, hrr]
        · exfalso
          have hd := L.data.disjoint_lower (fun h' => hrr (Sigma.mk.inj_iff.1
            (L.lowerIdx.injective h')).2.eq : L.lowerIdx ⟨c, r'⟩ ≠ L.lowerIdx ⟨c, r⟩)
          simp only [L.lower_eq] at hd
          refine disjoint_left.1 hd (mem_image_of_mem _ ?_) (mem_image_of_mem _ hz)
          rw [e]
          cases b
          exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      · exact Or.inl e
    have hshadow : ∀ w', (w' ∈ ⋃ i, L.data.upper i) ∨ (w' ∈ ⋃ i, L.data.lower i) →
        BridgeLink.toPlane w' ∈ D.stateShadow path [] fun _ => none := fun w' hw' => by
      obtain ⟨p, hp, rfl⟩ := h.union_eq.le hw'
      rwa [toPlane_toPlane]
    have other : (∀ c z (r : LowerRole (L.num c)), (r = .cross ∨ r = .gap) → v c ≠ none →
          z ∈ lowerArc (L.turn c) r → L.place c z = w → w ∈ ⋃ i, L.data.upper i) →
        (w ∈ ⋃ i, L.data.upper i) ∨ (w ∈ ⋃ i, L.data.lower i) →
        BridgeLink.toPlane w ∈ D.stateShadow path [] (fun c => (v c).map fun b => (b, q c)) := by
      intro hhit hw'
      rcases hshadow w hw' with hs | hs
      · exact Or.inl hs
      obtain ⟨c, hc⟩ := mem_iUnion.1 hs
      refine Or.inr (mem_iUnion.2 ⟨c, ?_⟩)
      dsimp only
      rcases hv : v c with _ | b
      · exact hc
      show _ ∈ D.statePiece path c (some (b, q c))
      rw [h.statePiece_some]
      left
      rcases h.statePiece_none_subset c hc with ho | ⟨z, hz, e⟩
      · exact ho
      obtain rfl := BridgeLink.toPlane_injective e
      rcases hz with hz | hz
      · exact hmid c z _ (Or.inl rfl) hz rfl
          (hhit c z _ (Or.inl rfl) (by simp [hv]) hz rfl)
      · exact hmid c z _ (Or.inr rfl) hz rfl
          (hhit c z _ (Or.inr rfl) (by simp [hv]) hz rfl)
    rcases hw with hu | hl
    · exact other (fun _ _ _ _ _ _ _ => hu) (Or.inl hu)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hl
      obtain ⟨⟨c, r⟩, rfl⟩ := L.lowerIdx.surjective i
      by_cases hr : v c = none ∨ r ≠ .cross ∧ r ≠ .gap
      · have hi' : w ∈ L.data.lower (L.lowerIdx ⟨c, r⟩) :=
          L.smoothedLower_none y v (fun _ => false) hr ▸ hi
        refine other (fun c' z r' hr' hv' hz e => ?_) (Or.inr (mem_iUnion.2 ⟨_, hi'⟩))
        exfalso
        have hne : L.lowerIdx ⟨c, r⟩ ≠ L.lowerIdx ⟨c', r'⟩ := fun e => by
          obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective e)
          obtain rfl := e'.eq
          rcases hr with h0 | ⟨h1, h2⟩
          exacts [hv' h0, hr'.elim h1 h2]
        exact disjoint_left.1 (L.data.disjoint_lower hne) hi'
          (L.lower_eq c' r' ▸ ⟨z, hz, e⟩)
      · rw [not_or, not_and_or, not_not, not_not] at hr
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hr.1
        refine Or.inr (mem_iUnion.2 ⟨c, ?_⟩)
        dsimp only
        rw [hb, Option.map_some, h.statePiece_some]
        refine Or.inr (mem_image_of_mem _ ?_)
        obtain ⟨z, hz, rfl⟩ := (L.smoothedLower_idx y v (fun _ => false) c r).le hi
        refine mem_image_of_mem _ ?_
        rw [hb] at hz
        rcases hr.2 with rfl | rfl
        exacts [Or.inl hz, Or.inr hz]
  · intro hp
    have main : p ∈ D.stateShadow path [] (fun _ => none) →
        (∀ c z (r : LowerRole (L.num c)), (r = .cross ∨ r = .gap) → v c ≠ none →
          z ∈ lowerArc (L.turn c) r → BridgeLink.toPlane (L.place c z) = p →
            L.place c z ∈ ⋃ i, L.data.upper i) →
        p ∈ BridgeLink.toPlane '' ((⋃ i, L.data.upper i) ∪
          ⋃ i, L.smoothedLower y v (fun _ => false) i) := by
      intro hp' hhit
      rcases h.union_eq.ge (mem_image_of_mem toPlane hp') with hu | hl
      · exact ⟨_, Or.inl hu, toPlane_toPlane p⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hl
        obtain ⟨⟨c, r⟩, rfl⟩ := L.lowerIdx.surjective i
        by_cases hr : v c = none ∨ r ≠ .cross ∧ r ≠ .gap
        · exact ⟨_, Or.inr (mem_iUnion.2 ⟨_, (L.smoothedLower_none y v _ hr).ge hi⟩),
            toPlane_toPlane p⟩
        · rw [not_or, not_and_or, not_not, not_not] at hr
          obtain ⟨z, hz, e⟩ := (L.lower_eq c r).le hi
          refine ⟨_, Or.inl (hhit c z r hr.2 hr.1 hz ?_), ?_⟩ <;>
            rw [e, toPlane_toPlane]
    rcases hp with hp | hp
    · refine main (Or.inl hp) fun c z r hr _ hz e => ?_
      exfalso
      obtain ⟨hsmall, hlt, -⟩ := h.mem_statePiece_none hr hz
      rw [h.plane_place hsmall] at e
      obtain ⟨P, Q, hPQ, t, ht, he⟩ := hp
      obtain ⟨-, j, hj⟩ := h.picture.clear_corner hPQ ht hlt.le (he.trans e.symm)
      rw [hj, PD.cornerCoord_norm] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨c, hc⟩ := mem_iUnion.1 hp
    dsimp only at hc
    have apart : ∀ {c'}, p ∈ D.box path c 1 → (∀ (z : ℂ) (r : LowerRole (L.num c')),
        (r = .cross ∨ r = .gap) → z ∈ lowerArc (L.turn c') r →
        BridgeLink.toPlane (L.place c' z) = p → c' = c) := fun {c'} hp' z r hr hz e => by
      by_contra hne
      have h1 : p ∈ D.box path c' 1 :=
        e ▸ PD.statePiece_subset_box c' none (fun _ e => nomatch e) (h.mem_statePiece_none hr hz).2.2
      exact disjoint_left.1 (h.picture.boxes c' c hne) (PD.box_mono (by norm_num) h1)
        (PD.box_mono (by norm_num) hp')
    rcases hv : v c with _ | b
    · rw [hv, Option.map_none] at hc
      refine main (Or.inr (mem_iUnion.2 ⟨c, hc⟩)) fun c' z r hr hv' hz e => ?_
      exact absurd (apart (PD.statePiece_subset_box c none (fun _ e => nomatch e) hc) z r hr hz e)
        fun h' => hv' (h' ▸ hv)
    · rw [hv, Option.map_some, h.statePiece_some] at hc
      rcases hc with ⟨w, hw, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      · obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := h.scale c
        have hd : w ∈ PD.segSet (-1, 0) (1, 0) ∪ PD.segSet (0, -1) (0, 1) := by
          simp only [outerPieces, mem_union, mem_segSet_fst (show (-1 : ℝ) ≤ -(q c).1 by linarith),
            mem_segSet_snd (show (-1 : ℝ) ≤ -(q c).2 by linarith),
            mem_segSet_fst (show -(q c).1 / 2 ≤ (1 : ℝ) by linarith),
            mem_segSet_snd (show (q c).2 / 2 ≤ (1 : ℝ) by linarith),
            mem_segSet_fst (show (-1 : ℝ) ≤ 1 by norm_num),
            mem_segSet_snd (show (-1 : ℝ) ≤ 1 by norm_num), mem_Icc] at hw ⊢
          rcases hw with ((⟨e, h1, h2⟩ | ⟨e, h1, h2⟩) | ⟨e, h1, h2⟩) | ⟨e, h1, h2⟩
          exacts [Or.inl ⟨e, h1, by linarith⟩, Or.inr ⟨e, h1, by linarith⟩,
            Or.inl ⟨e, by linarith, h2⟩, Or.inr ⟨e, by linarith, h2⟩]
        refine main (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hd⟩))
          fun c' z r hr _ hz e => ?_
        obtain rfl := apart (PD.statePiece_subset_box c none (fun _ e => nomatch e)
          (mem_image_of_mem _ hd)) z r hr hz e
        rw [h.plane_place (h.mem_statePiece_none hr hz).1] at e
        obtain rfl := h.picture.frame_injective _ e
        refine (L.mem_upper_iff_upperSet (lowerArc_subset_strip r hz)).2 ?_
        simp only [outerPieces, mem_union, mem_segSet_fst (show (-1 : ℝ) ≤ -(q c').1 by linarith),
          mem_segSet_snd (show (-1 : ℝ) ≤ -(q c').2 by linarith),
          mem_segSet_fst (show -(q c').1 / 2 ≤ (1 : ℝ) by linarith),
          mem_segSet_snd (show (q c').2 / 2 ≤ (1 : ℝ) by linarith), mem_Icc, axesScale] at hw
        have hend : ∀ b, lowerEnd (L.turn c') r b ∈ upperSet (L.turn c') (L.num c') :=
          fun b => lowerEnd_mem_upperSet r b
        rcases hr with rfl | rfl
        · obtain ⟨e0, e1, e2⟩ := mem_lowerArc_cross.1 hz
          rw [e0, mul_zero] at hw
          rcases hw with ((⟨-, -, h2⟩ | ⟨-, -, h2⟩) | ⟨h0, -⟩) | ⟨-, h1, -⟩
          · linarith
          · convert hend false using 1
            exact Complex.ext (by simp [lowerEnd, e0]) (by simp [lowerEnd]; nlinarith)
          · rw [mul_eq_zero, or_iff_right b0.ne'] at h0
            refine mem_upperSet.2 (Or.inl ⟨.east, ?_⟩)
            rw [mem_upperArc_east, e0]
            exact ⟨h0, by norm_num⟩
          · convert hend true using 1
            exact Complex.ext (by simp [lowerEnd, e0]) (by simp [lowerEnd]; nlinarith)
        · obtain ⟨e0, e1, e2⟩ := mem_lowerArc_gap.1 hz
          rw [e0, mul_zero] at hw
          rcases hw with ((⟨-, -, h2⟩ | ⟨-, -, h2⟩) | ⟨-, h1, -⟩) | ⟨-, h1, -⟩
          · convert hend false using 1
            exact Complex.ext (by simp [lowerEnd]; nlinarith) (by simp [lowerEnd, e0])
          · linarith
          · convert hend true using 1
            exact Complex.ext (by simp [lowerEnd]; nlinarith) (by simp [lowerEnd, e0])
          · linarith
      · rcases hz with hz | hz
        · exact ⟨_, Or.inr (mem_iUnion.2 ⟨L.lowerIdx ⟨c, .cross⟩,
            (L.smoothedLower_idx y v (fun _ => false) c _).ge ⟨z, by rw [hv]; exact hz, rfl⟩⟩), rfl⟩
        · exact ⟨_, Or.inr (mem_iUnion.2 ⟨L.lowerIdx ⟨c, .gap⟩,
            (L.smoothedLower_idx y v (fun _ => false) c _).ge ⟨z, by rw [hv]; exact hz, rfl⟩⟩), rfl⟩

/-- The straight smoothing fits the picture. -/
theorem fits : BridgeLink.Fits D path [] (fun c => (v c).map fun b => (b, q c))
    (L.smoothedData hy v fun _ => false) where
  union_eq := h.smoothedData_union hy v
  inter_subset := by
    rintro _ ⟨w, hw, rfl⟩
    rcases L.smoothedData_inter_subset hy v _ hw with hw' | ⟨c, hc, rfl⟩
    · exact Or.inl (mem_image_of_mem _ hw')
    · refine Or.inr ⟨c, ?_, h.plane_place_zero c⟩
      rcases hc with hc | hc
      · simp [hc]
      · exact absurd hc (by simp)
  centre_not_end := fun c _ => by
    rintro ⟨w, hw, e⟩
    change w ∈ range (fun p : Fin (g + 1) × Bool => L.data.upperEnd p.1 p.2) at hw
    rw [← L.range_place_lowerEnd] at hw
    obtain ⟨⟨⟨x, r⟩, b⟩, rfl⟩ := hw
    rw [← h.plane_place_zero c] at e
    have hmem : lowerEnd (L.turn x) r b ∈ strip (L.turn x) (L.num x) := lowerArc_subset_strip r <| by
      cases b
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    obtain ⟨rfl, e'⟩ := L.place_inj hmem (mem_strip_of_small (by simp))
      (BridgeLink.toPlane_injective e)
    exact lowerEnd_ne_zero r b e'
  near := fun c hc => by
    simp only [Option.map_eq_none_iff] at hc
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := h.scale c
    refine ⟨min ((q c).1 / 4) ((q c).2 / 4), lt_min (by linarith) (by linarith), fun t ht => ?_⟩
    obtain ⟨t1, t2⟩ := abs_le.1 (ht.trans (min_le_left _ _))
    obtain ⟨t3, t4⟩ := abs_le.1 (ht.trans (min_le_right _ _))
    have i1 : t / (q c).1 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) :=
      ⟨by rw [le_div_iff₀ a0]; linarith, by rw [div_le_iff₀ a0]; linarith⟩
    have i2 : t / (q c).2 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) :=
      ⟨by rw [le_div_iff₀ b0]; linarith, by rw [div_le_iff₀ b0]; linarith⟩
    constructor
    · refine ⟨L.place c ⟨t / (q c).1, 0⟩, ?_, ?_⟩
      · refine (L.mem_upper_iff_upperSet (mem_strip_of_small ?_)).2 (mem_upperSet.2 (Or.inl
          ⟨.east, mem_upperArc_east.2 ⟨rfl, ⟨by linarith [i1.1], by linarith [i1.2]⟩⟩⟩))
        show |t / (q c).1| + |(0 : ℝ)| ≤ 10
        rw [abs_zero]
        linarith [abs_le.2 (⟨i1.1, i1.2⟩ : -(1 / 4) ≤ t / (q c).1 ∧ t / (q c).1 ≤ 1 / 4)]
      · rw [h.plane_place ⟨⟨by linarith [i1.1], by linarith [i1.2]⟩, by norm_num⟩]
        congr 1
        exact Prod.ext (mul_div_cancel₀ _ a0.ne') (mul_zero _)
    · refine ⟨L.place c ⟨0, t / (q c).2⟩, mem_iUnion.2 ⟨L.lowerIdx ⟨c, .cross⟩, ?_⟩, ?_⟩
      · refine (L.smoothedLower_none y v (fun _ => false) (Or.inl hc)).ge ?_
        rw [L.lower_eq]
        exact mem_image_of_mem _ (mem_lowerArc_cross.2 ⟨rfl, by linarith [i2.1], by linarith [i2.2]⟩)
      · rw [h.plane_place ⟨by norm_num, ⟨by linarith [i2.1], by linarith [i2.2]⟩⟩]
        congr 1
        exact Prod.ext (mul_zero _) (mul_div_cancel₀ _ b0.ne')

/-- **The link of a smoothed layout.**  Data with bent chords has every link with a code to which
the smoothings lead. -/
theorem coarseEquivalent {R : PD} (hR : D.IsResolution v R) {k : ℕ} {o : R.Orientation}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hK : R.IsDiagramOfSphere o K) :
    Knot.CoarseEquivalent K.carrier (L.smoothedData hy v fun _ => true).carrier := by
  have hv : (fun c => ((v c).map fun b => (b, q c)).map Prod.fst) = v := funext fun c => by
    cases v c <;> rfl
  obtain ⟨f, hf⟩ := (h.fits hy v).coarseEquivalent h.picture (fun c x hx => by
    obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact h.scale c) (hv.symm ▸ hR) hK
  obtain ⟨f', hf'⟩ := L.coarseEquivalent_smoothedData hy v
  exact ⟨f.trans f', by rw [← hf', ← hf, image_image]; rfl⟩

end IsPictured

end StripLayout

/-- Every picture of a code with a crossing has such a layout. -/
theorem exists_isPictured {D : PD} {path : D.Dart → List (ℝ × ℝ)} (h : D.IsPicture path [])
    [Nonempty D.Crossing] :
    ∃ (g : ℕ) (L : StripLayout g D.Crossing) (q : D.Crossing → ℝ × ℝ), L.IsPictured path q := by
  obtain ⟨g, L, hu, -, hq⟩ := exists_picture_layout h
  choose q hq hplace using hq
  exact ⟨g, L, q, h, hu, fun c => ⟨⟨(hq c).1, by linarith [(hq c).1, (hq c).2.2.1]⟩,
    (hq c).2.1, by linarith [(hq c).2.1, (hq c).2.2.2]⟩, hplace⟩

end FloerAnalysis.BDC
