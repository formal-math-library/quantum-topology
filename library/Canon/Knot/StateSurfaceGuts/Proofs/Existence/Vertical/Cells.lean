/-
The cells of the frontier chords on a disc that lie in the submanifold.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Normal
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Cutting
import Canon.Lemmas.SkeinStructure.Guts.ChordCells

/-!
# The cells of a section

Let a closed set, equal to the closure of its interior, be a product in the slabs of height two
and let its frontier be among straightened chords.  On each disc the chords of the frontier cut
cells, of which finitely many fill the section of the set, and these are disjoint, as a chord of
the frontier has the set on one side only.

## Main definitions

* `SkeinStructure.Guts.Chords.frontierChords`: the chords of the frontier on a disc.
* `SkeinStructure.Guts.Chords.cell`: the cell of a point, in the disc.

## Main results

* `SkeinStructure.Guts.Chords.finite_cells`, `SkeinStructure.Guts.Chords.exists_mem_cell`,
  `SkeinStructure.Guts.Chords.cell_eq_of_mem`: the cells of the section.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.Chords

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m} {C R : Set X}
  (K : Chords D (frontier C ∪ R))

/-- The chords of the frontier on the disc `i`. -/
def frontierChords (i : Fin m) : Set {k // K.disc k = i} :=
  {k | D.slab i (K.chord k.1 0, 0) ∈ frontier C}

/-- The first ends of the chords on a disc. -/
def endA (i : Fin m) (k : {k // K.disc k = i}) : ℂ :=
  (K.chord k.1 0 : ℂ)

/-- The last ends of the chords on a disc. -/
def endB (i : Fin m) (k : {k // K.disc k = i}) : ℂ :=
  (K.chord k.1 1 : ℂ)

/-- The cell of the straightened point `x` cut out by the frontier chords. -/
def cell (i : Fin m) (x : ℂ) : Set (closedBall (0 : ℂ) 1) :=
  {v | (K.straight i v : ℂ) ∈ chordCell (fun k : K.frontierChords i => K.endA i k.1)
    (fun k : K.frontierChords i => K.endB i k.1) x}

/-- The ends of a chord are two points of the rim. -/
theorem norm_end {i : Fin m} (k : {k // K.disc k = i}) :
    ‖K.endA i k‖ = 1 ∧ ‖K.endB i k‖ = 1 ∧ K.endA i k ≠ K.endB i k :=
  ⟨(K.norm_chord _ 0).2 (Or.inl rfl), (K.norm_chord _ 1).2 (Or.inr rfl), fun h =>
    zero_ne_one (α := I) ((K.isEmbedding_chord k.1).injective (Subtype.ext h))⟩

/-- A straightened chord is its segment. -/
theorem mem_chord_iff {i : Fin m} (k : {k // K.disc k = i}) (v : closedBall (0 : ℂ) 1) :
    v ∈ range (K.chord k.1) ↔ chordMap (K.endA i k) (K.endB i k) (K.straight i v) = 0 := by
  obtain ⟨hA, hB, hne⟩ := K.norm_end k
  obtain ⟨k, rfl⟩ := k
  constructor
  · rintro ⟨u, rfl⟩
    rw [K.straight_chord, chordMap_lineMap]
    have e0 : ∀ a b : ℂ, chordMap a b b = 0 := fun a b => by
      rw [chordMap_apply, Complex.mul_conj]
      exact Complex.ofReal_im _
    simp only [endA, endB, e0, mul_zero, add_zero]
    simp [chordMap_apply]
  · intro h
    have hs := (setOf_chordMap_eq_zero hA hB hne).subset ⟨(K.straight (K.disc k) v).2, h⟩
    rw [segment_eq_image_lineMap] at hs
    obtain ⟨u, hu, e⟩ := hs
    refine ⟨⟨u, hu⟩, (K.straight (K.disc k)).injective (Subtype.ext ?_)⟩
    rw [K.straight_chord]
    exact e

variable (hR : IsClosed R) (hCR : Disjoint (frontier C) R)

include hR hCR in
/-- A chord of the frontier is one all along its length and up to height two. -/
theorem slab_chord_mem_frontier_iff {i : Fin m} (k : {k // K.disc k = i}) (u : I) {t : ℝ}
    (ht : |t| ≤ 2) : D.slab i (K.chord k.1 u, t) ∈ frontier C ↔ k ∈ K.frontierChords i := by
  obtain ⟨k, rfl⟩ := k
  set L := (fun p : I × ℝ => D.slab (K.disc k) (K.chord k p.1, p.2)) '' (univ ×ˢ Icc (-2 : ℝ) 2)
  have hL : IsPreconnected L := (isPreconnected_univ.prod isPreconnected_Icc).image _
    ((D.isOpenEmbedding_slab _).continuous.comp (by fun_prop)).continuousOn
  have hsub : L ⊆ frontier C ∪ R := by
    rintro _ ⟨⟨v, s⟩, ⟨-, hs⟩, rfl⟩
    exact K.slab_chord_mem k v (abs_le.2 hs)
  have hone : ∀ y ∈ L, y ∈ frontier C → L ⊆ frontier C := fun y hy hyF =>
    (isPreconnected_iff_subset_of_disjoint_closed.1 hL (frontier C) R isClosed_frontier hR hsub
      (by rw [hCR.inter_eq, inter_empty])).resolve_right fun h => disjoint_left.1 hCR hyF (h hy)
  have h0 : D.slab (K.disc k) (K.chord k 0, 0) ∈ L :=
    ⟨(0, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
  have hu : D.slab (K.disc k) (K.chord k u, t) ∈ L := ⟨(u, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩
  exact ⟨fun h => hone _ hu h h0, fun h => hone _ h0 h hu⟩

include hR hCR in
/-- The frontier in the slabs of height two lies over its chords. -/
theorem slab_mem_frontier_iff {i : Fin m} {v : closedBall (0 : ℂ) 1} {t : ℝ} (ht : |t| ≤ 2) :
    D.slab i (v, t) ∈ frontier C ↔ ∃ k ∈ K.frontierChords i,
      chordMap (K.endA i k) (K.endB i k) (K.straight i v) = 0 := by
  simp only [← K.mem_chord_iff]
  constructor
  · intro h
    obtain ⟨k, rfl, u, rfl⟩ := (K.slab_mem_iff i v t ht).1 (Or.inl h)
    exact ⟨⟨k, rfl⟩, (K.slab_chord_mem_frontier_iff hR hCR ⟨k, rfl⟩ u ht).1 h, u, rfl⟩
  · rintro ⟨k, hk, u, rfl⟩
    exact (K.slab_chord_mem_frontier_iff hR hCR k u ht).2 hk

variable (hcl : closure (interior C) = C)
  (hprod : ∀ i z (t : ℝ), |t| ≤ 2 → (D.slab i (z, t) ∈ C ↔ D.slab i (z, 0) ∈ C))

include hprod in
omit K in
/-- Over an inner point of the section the slab is inside the set. -/
theorem slab_mem_interior {i : Fin m} {v : closedBall (0 : ℂ) 1}
    (hv : v ∈ interior (D.middleTrace C i)) {t : ℝ} (ht : |t| < 2) :
    D.slab i (v, t) ∈ interior C := by
  refine interior_maximal ?_ ((D.isOpenEmbedding_slab i).isOpenMap _
    (isOpen_interior.prod isOpen_Ioo)) ⟨(v, t), ⟨hv, abs_lt.1 ht⟩, rfl⟩
  rintro _ ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩
  exact (hprod i w s (abs_le.2 ⟨hs.1.le, hs.2.le⟩)).2
    (interior_subset (s := D.middleTrace C i) hw :)

include hcl hprod in
omit K in
/-- The section is the closure of its interior. -/
theorem subset_closure_interior_middleTrace (i : Fin m) :
    D.middleTrace C i ⊆ closure (interior (D.middleTrace C i)) := by
  intro v hv
  rw [_root_.mem_closure_iff]
  intro U hU hvU
  have hmem : D.slab i (v, 0) ∈ closure (interior C) := hcl.symm ▸ hv
  obtain ⟨_, ⟨⟨w, t⟩, ⟨hwU, ht⟩, rfl⟩, hwC⟩ := _root_.mem_closure_iff.1 hmem _
    ((D.isOpenEmbedding_slab i).isOpenMap _ (hU.prod (isOpen_Ioo (a := (-2 : ℝ)) (b := 2))))
    ⟨(v, 0), ⟨hvU, by norm_num⟩, rfl⟩
  refine ⟨w, hwU, interior_maximal ?_ (isOpenMap_fst _ ((isOpen_interior.preimage
    (D.isOpenEmbedding_slab i).continuous).inter (isOpen_univ.prod (isOpen_Ioo (a := (-2 : ℝ))
      (b := 2))))) ⟨(w, t), ⟨hwC, mem_univ _, ht⟩, rfl⟩⟩
  rintro _ ⟨⟨w', t'⟩, ⟨hC', -, ht'⟩, rfl⟩
  exact (hprod i w' t' (abs_le.2 ⟨ht'.1.le, ht'.2.le⟩)).1 (interior_subset (s := C) hC' :)

include hcl in
omit K in
/-- The set is closed. -/
theorem isClosed_middleTrace (i : Fin m) : IsClosed (D.middleTrace C i) :=
  (hcl ▸ isClosed_closure (s := interior C)).preimage
    ((D.isOpenEmbedding_slab i).continuous.comp (continuous_id.prodMk continuous_const))

include hR hCR hcl in
/-- A cell of a point in the section lies in it. -/
theorem cell_subset {i : Fin m} {v : closedBall (0 : ℂ) 1} (hv : v ∈ D.middleTrace C i)
    (hv0 : ∀ k ∈ K.frontierChords i,
      chordMap (K.endA i k) (K.endB i k) (K.straight i v) ≠ 0) :
    K.cell i (K.straight i v) ⊆ D.middleTrace C i := by
  classical
  set x : ℂ := (K.straight i v : ℂ) with hx
  set p := fun k : K.frontierChords i => K.endA i k.1
  set q := fun k : K.frontierChords i => K.endB i k.1
  have hxn : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 (K.straight i v).2
  have hx0 : ∀ k, chordMap (p k) (q k) x ≠ 0 := fun k => hv0 k.1 k.2
  set O := closedBall (0 : ℂ) 1 ∩ {z | ∀ k, 0 < chordMap (p k) (q k) x * chordMap (p k) (q k) z}
    with hO
  have hOc : IsPreconnected O := by
    rw [hO, ← connectedComponentIn_chords hxn hx0]
    exact isPreconnected_connectedComponentIn
  let O' : Set (closedBall (0 : ℂ) 1) := (K.straight i).symm '' (Subtype.val ⁻¹' O)
  have hO'c : IsPreconnected O' := by
    refine (IsInducing.subtypeVal.isPreconnected_image.1 ?_).image _
      (K.straight i).symm.continuous.continuousOn
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 inter_subset_left]
  have hT := isClosed_middleTrace (D := D) hcl i
  have hoff : O' ⊆ interior (D.middleTrace C i) ∪ (D.middleTrace C i)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hn
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
    have hfr : D.slab i ((K.straight i).symm z, 0) ∈ frontier C := by
      refine ⟨subset_closure hn.2, fun h => hn.1 ?_⟩
      exact interior_maximal (s := D.middleTrace C i)
        (t := (fun w => D.slab i (w, 0)) ⁻¹' interior C) (fun w hw => (interior_subset hw :))
        (isOpen_interior.preimage ((D.isOpenEmbedding_slab i).continuous.comp
          (continuous_id.prodMk continuous_const))) h
    obtain ⟨k, hk, h0⟩ := (K.slab_mem_frontier_iff hR hCR (by norm_num)).1 hfr
    rw [Homeomorph.apply_symm_apply] at h0
    exact absurd (hz.2 ⟨k, hk⟩) (by simp only [p, q, h0, mul_zero, lt_irrefl, not_false_eq_true])
  have hvO : v ∈ O' := ⟨K.straight i v, ⟨(K.straight i v).2, fun k => mul_self_pos.2 (hx0 k)⟩,
    (K.straight i).symm_apply_apply v⟩
  have hsub : O' ⊆ D.middleTrace C i :=
    ((isPreconnected_iff_subset_of_disjoint.1 hO'c _ _ isOpen_interior hT.isOpen_compl hoff
      (by rw [(disjoint_compl_right.mono_left interior_subset).inter_eq, inter_empty])
      ).resolve_right fun h => h hvO hv).trans interior_subset
  intro w hw
  refine hT.closure_subset (closure_mono hsub ?_)
  show w ∈ closure ((K.straight i).symm '' (Subtype.val ⁻¹' O))
  rw [← (K.straight i).symm.image_closure]
  refine ⟨K.straight i w, ?_, (K.straight i).symm_apply_apply w⟩
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage,
    Subtype.image_preimage_coe, inter_eq_right.2 inter_subset_left, closure_chords hxn hx0]
  exact hw

/-- There are finitely many cells. -/
theorem finite_cells (i : Fin m) :
    (K.cell i '' {x | ∀ k ∈ K.frontierChords i,
      chordMap (K.endA i k) (K.endB i k) x ≠ 0}).Finite := by
  classical
  let sgn : ℂ → K.frontierChords i → Bool := fun x k =>
    decide (0 < chordMap (K.endA i k.1) (K.endB i k.1) x)
  let back : (K.frontierChords i → Bool) → Set (closedBall (0 : ℂ) 1) := fun s =>
    {v | (K.straight i v : ℂ) ∈ closedBall (0 : ℂ) 1 ∩ {z | ∀ k : K.frontierChords i,
      if s k then 0 ≤ chordMap (K.endA i k.1) (K.endB i k.1) z
      else chordMap (K.endA i k.1) (K.endB i k.1) z ≤ 0}}
  refine (finite_range back).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨sgn x, ?_⟩
  ext v
  simp only [back, cell, chordCell, mem_ofPred_eq, mem_inter_iff, sgn]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  rcases (hx k.1 k.2).lt_or_gt with h | h
  · rw [if_neg (by simpa using h.le)]
    exact ⟨fun h' => mul_nonneg_of_nonpos_of_nonpos h.le h', fun h' => by nlinarith⟩
  · rw [if_pos (by simpa using h)]
    exact ⟨fun h' => mul_nonneg h.le h', fun h' => by nlinarith⟩

include hR hCR hcl hprod in
/-- **The cells inside fill the section**: each point lies on the cell of an inner point of the
disc inside the section. -/
theorem exists_mem_cell {i : Fin m} {v : closedBall (0 : ℂ) 1} (hv : v ∈ D.middleTrace C i) :
    ∃ w ∈ interior (D.middleTrace C i), ‖(K.straight i w : ℂ)‖ < 1 ∧
      v ∈ K.cell i (K.straight i w) := by
  classical
  let W : Set (closedBall (0 : ℂ) 1) :=
    {w | w ∈ interior (D.middleTrace C i) ∧ ‖(K.straight i w : ℂ)‖ < 1}
  have hW0 : ∀ w ∈ W, ∀ k ∈ K.frontierChords i,
      chordMap (K.endA i k) (K.endB i k) (K.straight i w) ≠ 0 := fun w hw k hk h =>
    ((K.slab_mem_frontier_iff hR hCR (by norm_num : |(0 : ℝ)| ≤ 2)).2 ⟨k, hk, h⟩).2
      (slab_mem_interior hprod hw.1 (by norm_num))
  have hfin : ((fun w => K.cell i (K.straight i w)) '' W).Finite :=
    (K.finite_cells i).subset (by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hW0 w hw, rfl⟩)
  have hcl' : IsClosed (⋃ Q ∈ (fun w => K.cell i (K.straight i w)) '' W, Q) := by
    refine hfin.isClosed_biUnion ?_
    rintro _ ⟨w, -, rfl⟩
    exact (isCompact_chordCell _ _ _).isClosed.preimage
      (continuous_subtype_val.comp (K.straight i).continuous)
  have hWcl : v ∈ closure W := by
    have hdense : Dense {w : closedBall (0 : ℂ) 1 | ‖(K.straight i w : ℂ)‖ < 1} := by
      have hd : Dense {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < 1} :=
          Subtype.dense_iff.2 fun z hz => by
        have : Subtype.val '' {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < 1} = ball (0 : ℂ) 1 := by
          ext z
          exact ⟨fun ⟨w, hw, e⟩ => e ▸ mem_ball_zero_iff.2 hw,
            fun hz => ⟨⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, rfl⟩⟩
        rw [this, closure_ball _ one_ne_zero]
        exact hz
      exact hd.preimage (K.straight i).isOpenMap
    have := subset_closure_interior_middleTrace hcl hprod i hv
    refine closure_minimal ?_ isClosed_closure this
    intro w hw
    exact closure_mono (show interior (D.middleTrace C i) ∩
      {w | ‖(K.straight i w : ℂ)‖ < 1} ⊆ W from fun _ h => h)
      (hdense.open_subset_closure_inter isOpen_interior hw)
  obtain ⟨_, ⟨w, hw, rfl⟩, hvw⟩ := mem_iUnion₂.1 (closure_minimal (fun w hw => mem_iUnion₂.2
    ⟨_, mem_image_of_mem _ hw, mem_chordCell_self (mem_closedBall_zero_iff.1 (K.straight i w).2)⟩)
    hcl' hWcl)
  exact ⟨w, hw.1, hw.2, hvw⟩

include hR hCR hcl hprod in
/-- **Cells inside meet only if they are one.** -/
theorem cell_eq_of_mem {i : Fin m} {w w' v : closedBall (0 : ℂ) 1}
    (hw : w ∈ interior (D.middleTrace C i)) (hw' : w' ∈ interior (D.middleTrace C i))
    (hv : v ∈ K.cell i (K.straight i w)) (hv' : v ∈ K.cell i (K.straight i w')) :
    K.cell i (K.straight i w) = K.cell i (K.straight i w') := by
  classical
  set x : ℂ := (K.straight i w : ℂ)
  set x' : ℂ := (K.straight i w' : ℂ)
  set z : ℂ := (K.straight i v : ℂ) with hz
  let f : K.frontierChords i → ℂ → ℝ := fun k y => chordMap (K.endA i k.1) (K.endB i k.1) y
  have hne : ∀ w ∈ interior (D.middleTrace C i), ∀ k, f k (K.straight i w) ≠ 0 := fun w hw k h =>
    ((K.slab_mem_frontier_iff hR hCR (by norm_num : |(0 : ℝ)| ≤ 2)).2 ⟨k.1, k.2, h⟩).2
      (slab_mem_interior hprod hw (by norm_num))
  by_cases hsame : ∀ k, 0 < f k x * f k x'
  · ext u
    simp only [cell, chordCell, mem_ofPred_eq, mem_inter_iff]
    refine and_congr_right fun _ => forall_congr' fun k => ?_
    have h := hsame k
    simp only [f] at h
    constructor <;> intro hu
    · rcases (mul_pos_iff.1 h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_nonneg h2.le (nonneg_of_mul_nonneg_right (by linarith [hu]) h1)
      · exact mul_nonneg_of_nonpos_of_nonpos h2.le (by nlinarith [hu])
    · rcases (mul_pos_iff.1 h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_nonneg h1.le (nonneg_of_mul_nonneg_right (by linarith [hu]) h2)
      · exact mul_nonneg_of_nonpos_of_nonpos h1.le (by nlinarith [hu])
  exfalso
  push Not at hsame
  obtain ⟨k, hk⟩ := hsame
  have hkneg : f k x * f k x' < 0 := lt_of_le_of_ne hk (mul_ne_zero (hne w hw k) (hne w' hw' k))
  have hz0 : f k z = 0 := by
    rcases mul_neg_iff.1 hkneg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      nlinarith [hv.2 k, hv'.2 k]
  have hzl : ∀ l, l ≠ k → f l z ≠ 0 := fun l hl h => by
    have hk' := (K.mem_chord_iff k.1 v).2 hz0
    have hl' := (K.mem_chord_iff l.1 v).2 h
    exact disjoint_left.1 (K.disjoint_chord (fun e => hl (Subtype.ext (Subtype.ext e)))
      (l.1.2.trans k.1.2.symm)) hl' hk'
  -- near the point everything is on one of the two cells
  have hsub : {u : closedBall (0 : ℂ) 1 | ∀ l, l ≠ k → 0 < f l z * f l (K.straight i u)} ⊆
      D.middleTrace C i := by
    intro u hu
    have hkey : ∀ {y y'} (hy : y ∈ interior (D.middleTrace C i)),
        v ∈ K.cell i (K.straight i y) → y' = (K.straight i y : ℂ) →
        0 ≤ f k y' * f k (K.straight i u) → u ∈ D.middleTrace C i := by
      intro y y' hy hvy e h
      subst e
      refine K.cell_subset hR hCR hcl (interior_subset hy) (fun l hl => hne y hy ⟨l, hl⟩)
        ⟨(K.straight i u).2, fun l => ?_⟩
      by_cases hl : l = k
      · subst hl
        exact h
      · have h1 := hu l hl
        have h2 := hvy.2 l
        have h3 := hne y hy l
        simp only [f] at h1 h2 h3 hzl ⊢
        rcases h3.lt_or_gt with h3 | h3
        · have : chordMap (K.endA i l.1) (K.endB i l.1) z < 0 :=
            lt_of_le_of_ne (by nlinarith) (hzl l hl)
          exact mul_nonneg_of_nonpos_of_nonpos h3.le (by nlinarith)
        · have : 0 < chordMap (K.endA i l.1) (K.endB i l.1) z :=
            lt_of_le_of_ne (by nlinarith) (hzl l hl).symm
          exact mul_nonneg h3.le (by nlinarith)
    rcases le_or_gt 0 (f k x * f k (K.straight i u)) with h | h
    · exact hkey hw hv rfl h
    · refine hkey hw' hv' rfl ?_
      rcases mul_neg_iff.1 hkneg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have hvint : v ∈ interior (D.middleTrace C i) := by
    refine interior_maximal hsub ?_ fun l hl => mul_self_pos.2 (hzl l hl)
    rw [show {u : closedBall (0 : ℂ) 1 | ∀ l, l ≠ k → 0 < f l z * f l (K.straight i u)} =
      ⋂ l ∈ {l | l ≠ k}, {u | 0 < f l z * f l (K.straight i u)} by ext; simp]
    exact (toFinite _).isOpen_biInter fun l _ => isOpen_lt continuous_const
      (continuous_const.mul ((continuous_chordMap _ _).comp
        (continuous_subtype_val.comp (K.straight i).continuous)))
  exact hne v hvint k hz0

end SkeinStructure.Guts.Chords

end
