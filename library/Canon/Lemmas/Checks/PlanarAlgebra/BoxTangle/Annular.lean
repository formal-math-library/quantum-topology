import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Holed
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Operations

/-!
# Annular tangles and vertical strings

A tangle in the standard box whose strings are vertical in a strip that contains the rescaled hole
of an annulus gives an annular tangle: the hole is filled with vertical strings.

## Main definitions

* `Checks.BoxTangle.HasStrip`: the strings of a tangle are vertical in a strip.

## Main results

* `Checks.BoxTangle.IsCoherent.mem_iff_of_lines`: crossing vertical strings changes the sign of the
  region each time.
* `Checks.BoxTangle.HasStrip.isAnnularTangle`: the part outside the hole is an annular tangle.
* `Checks.BoxTangle.HasStrip.exists_annulusTangle`: the tangles that it surrounds.
-/

open Set Metric Filter Topology PlanarAlgebra LabelledBoxTangle LabelledAnnulusTangle

noncomputable section

namespace Checks.BoxTangle

universe u

/-! ### Crossing vertical strings -/

section Coherent

variable {C : CurveSystem} {B P : Set ℂ}

/-- Where the curves are vertical, so is their velocity. -/
theorem deriv_re_eq_zero {s : Fin C.m ⊕ Fin C.l} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ∀ᶠ z in 𝓝 (C.curve s t), z ∈ C.support → z.re = (C.curve s t).re) :
    (deriv (C.curve s) t).re = 0 := by
  have h1 : HasDerivAt (C.curve s) (deriv (C.curve s) t) t :=
    ((C.smooth s).differentiable (by simp) t).hasDerivAt
  have h2 : HasDerivWithinAt (fun t => (C.curve s t).re) (deriv (C.curve s) t).re (Icc 0 1) t :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1).hasDerivWithinAt
  have h3 : HasDerivWithinAt (fun t => (C.curve s t).re) 0 (Icc 0 1) t := by
    refine (hasDerivWithinAt_const t (Icc 0 1) (C.curve s t).re).congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h1.continuousAt.eventually h)]
      with a ha h4 using h4 (mem_iUnion.2 ⟨s, a, ha, rfl⟩)
  exact (uniqueDiffOn_Icc_zero_one t ht).eq_deriv _ h2 h3

/-- On the two sides of a vertical curve there are regions of different signs. -/
theorem IsCoherent.eventually_mem_iff (hP : C.IsCoherent B P) {p : ℂ} (hp : p ∈ C.support)
    (hpE : p ∉ range C.endpoint) (hv : ∀ᶠ z in 𝓝 p, z ∈ C.support → z.re = p.re) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, p - r ∈ P ↔ p + r ∉ P := by
  obtain ⟨s, t, ht, rfl⟩ := mem_iUnion.1 hp
  have h1 := deriv_re_eq_zero ht hv
  set d := deriv (C.curve s) t with hd
  have h2 : Complex.I * d = (-d.im : ℝ) := by
    apply Complex.ext <;> simp [h1]
  have h3 : d.im ≠ 0 := fun h => C.regular s t (Complex.ext h1 h)
  have h4 := hP.2.2 s t ht hpE
  rw [← hd] at h4
  filter_upwards [eventually_nhdsGT_zero_mul_left (inv_pos.2 (abs_pos.2 h3)) h4] with r hr
  rcases h3.lt_or_gt with h5 | h5
  · have h6 : ((|d.im|⁻¹ * r : ℝ) : ℂ) * Complex.I * d = r := by
      rw [mul_assoc, h2, ← Complex.ofReal_mul, abs_of_neg h5]
      congr 1
      field_simp
    rw [h6] at hr
    exact iff_of_false hr.2.2 (not_not.2 hr.1)
  · have h6 : ((|d.im|⁻¹ * r : ℝ) : ℂ) * Complex.I * d = -r := by
      rw [mul_assoc, h2, ← Complex.ofReal_mul, ← Complex.ofReal_neg, abs_of_pos h5]
      congr 1
      field_simp
    rw [h6, ← sub_eq_add_neg, sub_neg_eq_add] at hr
    exact iff_of_true hr.1 hr.2.2

/-- A horizontal segment that meets no curve and no box lies in one region. -/
theorem IsCoherent.mem_iff_of_segment (hP : C.IsCoherent B P) {y a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, (⟨x, y⟩ : ℂ) ∉ C.support ∪ B) :
    (⟨b, y⟩ : ℂ) ∈ P ↔ (⟨a, y⟩ : ℂ) ∈ P := by
  have h1 : Continuous fun x : ℝ => (⟨x, y⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous fun x : ℝ => (⟨-x, y⟩ : ℂ) := h1.comp continuous_neg
  refine ⟨fun hb => ?_, mem_of_path hP h1 hab h⟩
  have h3 := mem_of_path hP h2 (neg_le_neg hab) (fun t ht => h (-t) ⟨le_neg_of_le_neg ht.2,
    neg_le_of_neg_le ht.1⟩) (by simpa using hb)
  simpa using h3

/-- **Crossing vertical strings changes the sign of the region each time.** -/
theorem IsCoherent.mem_iff_of_lines (hP : C.IsCoherent B P) {V : Finset ℝ} {y a b : ℝ}
    (hab : a ≤ b) (hV : ∀ v ∈ V, a < v ∧ v < b)
    (hS : ∀ x ∈ Icc a b, x ∉ V → (⟨x, y⟩ : ℂ) ∉ C.support ∪ B)
    (hv : ∀ v ∈ V, (⟨v, y⟩ : ℂ) ∈ C.support ∧ (⟨v, y⟩ : ℂ) ∉ range C.endpoint ∧
      ∀ᶠ z in 𝓝 (⟨v, y⟩ : ℂ), z ∈ C.support → z.re = v) :
    (⟨b, y⟩ : ℂ) ∈ P ↔ ((⟨a, y⟩ : ℂ) ∈ P ↔ Even V.card) := by
  induction V using Finset.induction_on_max generalizing b with
  | empty => simpa using IsCoherent.mem_iff_of_segment hP hab (by simpa using hS)
  | insert v V hvV ih =>
    have h0 : v ∉ V := fun h => lt_irrefl v (hvV v h)
    obtain ⟨h1, h2, h3⟩ := hv v (Finset.mem_insert_self v V)
    obtain ⟨h4, h5⟩ := hV v (Finset.mem_insert_self v V)
    have h6 : ∀ᶠ r : ℝ in 𝓝 0, v + r < b ∧ a < v - r ∧ ∀ u ∈ V, u < v - r := by
      refine .and ?_ (.and ?_ ((Filter.eventually_all_finset V).2 fun u hu => ?_))
      · exact (by fun_prop : Continuous fun r : ℝ => v + r).continuousAt.eventually_lt
          continuousAt_const (by simpa using h5)
      · exact continuousAt_const.eventually_lt
          (by fun_prop : Continuous fun r : ℝ => v - r).continuousAt (by simpa using h4)
      · exact continuousAt_const.eventually_lt
          (by fun_prop : Continuous fun r : ℝ => v - r).continuousAt (by simpa using hvV u hu)
    obtain ⟨r, ⟨h7, h8, h9, h10⟩, h11⟩ := ((((IsCoherent.eventually_mem_iff hP h1 h2 h3).and
      (h6.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin)).exists
    have h11 : 0 < r := h11
    have h12 : (⟨v, y⟩ : ℂ) - r = ⟨v - r, y⟩ := by apply Complex.ext <;> simp
    have h13 : (⟨v, y⟩ : ℂ) + r = ⟨v + r, y⟩ := by apply Complex.ext <;> simp
    rw [h12, h13] at h7
    have h14 := ih h9.le (fun u hu => ⟨(hV u (Finset.mem_insert_of_mem hu)).1, h10 u hu⟩)
      (fun x hx hxV => hS x ⟨hx.1, by linarith [hx.2]⟩ fun h => by
        rcases Finset.mem_insert.1 h with rfl | h
        · linarith [hx.2]
        · exact hxV h) fun u hu => hv u (Finset.mem_insert_of_mem hu)
    have h15 := IsCoherent.mem_iff_of_segment hP h8.le (y := y) fun x hx =>
      hS x ⟨by linarith [hx.1], hx.2⟩ fun h => by
        rcases Finset.mem_insert.1 h with rfl | h
        · linarith [hx.1]
        · linarith [hvV x h, hx.1]
    rw [h15, Finset.card_insert_of_notMem h0, Nat.even_add_one]
    tauto

end Coherent

/-! ### Annular tangles -/

variable {L : ℕ → Type u} {j k : ℕ}

/-- The boundary of the annulus, seen from the standard box. -/
theorem mem_frontier_annulus_iff {z : ℂ} : z ∈ frontier (annulus j k) ↔
    rescale j z ∈ frontier (standardBox k) ∨ z ∈ frontier (standardBox j) := by
  obtain ⟨h1, h2⟩ := eq_rescale_re j z
  have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hle : ∀ x y : ℝ, ((j : ℝ) + 2) * x - 1 / 2 ≤ (j + 2) * y - 1 / 2 ↔ x ≤ y := fun x y => by
    rw [sub_le_sub_iff_right, mul_le_mul_iff_right₀ hj]
  have heq : ∀ x y : ℝ, ((j : ℝ) + 2) * x - 1 / 2 = (j + 2) * y - 1 / 2 ↔ x = y := fun x y => by
    rw [sub_left_inj, mul_right_inj' hj.ne']
  rw [mem_frontier_annulus, mem_frontier_standardBox' rfl, mem_frontier_standardBox' rfl, and_assoc,
    and_assoc]
  refine or_congr_left ?_
  rw [h1, h2, show -(1 / 2 : ℝ) = (j + 2) * 0 - 1 / 2 by ring,
    show (j : ℝ) + 3 / 2 = (j + 2) * 1 - 1 / 2 by ring]
  simp only [mem_Icc, hle, heq]

/-- The marked points of the annulus, seen from the standard box. -/
theorem mem_annulusMarks_iff {z : ℂ} : z ∈ annulusMarks j k ↔
    rescale j z ∈ range (standardBoxMark k) ∨ z ∈ range (standardBoxMark j) := by
  have hj : (j : ℝ) + 2 ≠ 0 := by positivity
  rw [annulusMarks, mem_union, or_comm]
  refine or_congr_left (exists_congr fun i => ?_)
  rw [annulusOuterMark, rescale, sub_eq_iff_eq_add, eq_inv_smul_iff₀ hj]

/-- In a strip that contains the rescaled hole of the annulus `A_{j,k}` the tangle `T` has no boxes,
and its strings are vertical lines over the points of `V`. Some of them pass through the marked
points of the hole, the others pass beside the hole, an even number on the left. -/
structure HasStrip (T : LabelledBoxTangle L k) (j : ℕ) (V : Set ℝ) (s t : ℝ) : Prop where
  finite : V.Finite
  pos : ∀ x ∈ V, 0 < x
  height : ∀ z ∈ standardBox j, (rescale j z).im ∈ Ioo s t
  mem_iff : ∀ z ∈ standardBox k, z.im ∈ Ioo s t →
    (z ∈ T.curves.support ↔ z.re ∈ V) ∧ z ∉ boxUnion T.size T.chart
  hole : ∀ z ∈ standardBox j, (rescale j z).re ∈ V ↔ z.re ∈ abscissas j
  even : Even {x ∈ V | x < (rescale j 0).re}.ncard

namespace HasStrip

variable {T : LabelledBoxTangle L k} {V : Set ℝ} {s t : ℝ} (h : HasStrip T j V s t)
include h

/-- Near a vertical string the curves are vertical. -/
theorem eventually_re_eq {z : ℂ} (hz : z ∈ interior (standardBox k)) (hz' : z.im ∈ Ioo s t) :
    ∀ᶠ w in 𝓝 z, w ∈ T.curves.support → w.re = z.re := by
  have h1 : ∀ᶠ x in 𝓝 z.re, x ∉ V \ {z.re} :=
    (h.finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [isOpen_interior.mem_nhds hz, Complex.continuous_re.continuousAt.eventually h1,
    Complex.continuous_im.continuousAt.eventually (isOpen_Ioo.mem_nhds hz')] with w h2 h3 h4 h5
  by_contra h6
  exact h3 ⟨(h.mem_iff w (interior_subset h2) h4).1.1 h5, h6⟩

/-- **A tangle with a strip of vertical strings gives an annular tangle.** -/
theorem isAnnularTangle {a : ℝ} {v : ℂ} {ha : (a : ℂ) ≠ 0}
    (hv : ∀ z, rescale j (similarity a v ha z) = z) :
    (T.toPlanarNetwork.similar a v ha).IsAnnularTangle j k
      ((T.toPlanarNetwork.similar a v ha).carrier ∩ annulus j k) := by
  have hmem : ∀ (X : Set ℂ) z, z ∈ similarity a v ha '' X ↔ rescale j z ∈ X := fun X z => by
    obtain ⟨z, rfl⟩ := (similarity a v ha).surjective z
    rw [hv, (similarity a v ha).injective.mem_set_image]
  have h0 : (0 : ℂ) ∈ standardBox j := ⟨⟨le_rfl, by positivity⟩, le_rfl, zero_le_one⟩
  obtain ⟨-, h1, h2, h3, P, hP, hP0⟩ := T.isPlanarTangle
  -- the marked points of the hole
  have hj : ∀ z ∈ frontier (standardBox j), rescale j z ∈ T.carrier ↔
      z ∈ range (standardBoxMark j) := fun z hz => by
    have hz' := frontier_standardBox_subset j hz
    obtain ⟨h4, h5⟩ := h.mem_iff _ (interior_subset (rescale_mem_interior hz')) (h.height z hz')
    rw [PlanarNetwork.carrier, mem_union, or_iff_left h5, h4, h.hole z hz',
      mem_range_standardBoxMark]
    refine (and_iff_left_of_imp ?_).symm
    rintro ⟨i, hi, h6⟩
    have hi' : (i : ℝ) + 1 ≤ j := mod_cast hi
    rcases ((mem_frontier_standardBox' rfl).1 hz).2 with h | h | h
    · linarith [i.cast_nonneg (α := ℝ)]
    · linarith
    · exact h
  have hj' : ∀ z ∈ range (standardBoxMark j), rescale j z ∈ T.curves.support ∧
      rescale j z ∉ boxUnion T.size T.chart ∧
        ∀ᶠ w in 𝓝 (rescale j z), w ∈ T.curves.support → w.re = (rescale j z).re := fun z hz => by
    obtain ⟨i, rfl⟩ := hz
    have hz := standardBoxMark_mem_frontier j i
    have hz' := frontier_standardBox_subset j hz
    have h4 := rescale_mem_interior (k := k) hz'
    have h5 := (h.mem_iff _ (interior_subset h4) (h.height _ hz')).2
    exact ⟨((hj _ hz).2 ⟨i, rfl⟩).resolve_right h5, h5, h.eventually_re_eq h4 (h.height _ hz')⟩
  refine ⟨rfl, ?_, fun z hz => ?_, fun i t ht hz h4 => ?_, similarity a v ha '' P, ?_, ?_, ?_⟩
  · ext z
    rw [mem_inter_iff, mem_frontier_annulus_iff, PlanarNetwork.carrier_similar, hmem,
      mem_annulusMarks_iff, ← h1]
    constructor
    · rintro ⟨h | h, hc⟩
      exacts [.inl ⟨h, hc⟩, .inr ((hj z h).1 hc)]
    · rintro (h | ⟨i, rfl⟩)
      · exact ⟨.inl h.1, h.2⟩
      · exact ⟨.inr (standardBoxMark_mem_frontier j i),
          (hj _ (standardBoxMark_mem_frontier j i)).2 ⟨i, rfl⟩⟩
  · change z ∈ (T.curves.similar a v ha).support \ range (T.curves.similar a v ha).endpoint
    rw [T.curves.support_similar, T.curves.range_endpoint_similar, Set.mem_sdiff, hmem, hmem]
    rcases mem_annulusMarks_iff.1 hz with h | h
    · exact h2 h
    · refine ⟨(hj' z h).1, fun ⟨x, hx⟩ => (hj' z h).2.1 ?_⟩
      exact hx ▸ T.endpoint_mem_boxUnion x
  · have h5 : (a * deriv (T.curves.curve i) t).im = 0 :=
      (congrArg Complex.im (T.curves.deriv_similar (ha := ha) i t)).symm.trans h4
    have h6 : (deriv (T.curves.curve i) t).im = 0 := by
      rw [Complex.im_ofReal_mul] at h5
      exact (mul_eq_zero.1 h5).resolve_left (Complex.ofReal_ne_zero.1 ha)
    have h7 : rescale j ((T.toPlanarNetwork.similar a v ha).curves.curve i t) =
      T.curves.curve i t := hv _
    rcases mem_annulusMarks_iff.1 hz with h | h
    · exact h3 i t ht (h7 ▸ h) h6
    · have h8 := (hj' _ h).2.2
      rw [h7] at h8
      exact T.curves.regular i t (Complex.ext (deriv_re_eq_zero ht h8) h6)
  · exact (boxUnion_trans_similarity T.size T.chart).symm ▸ hP.similar
  · exact (hmem P _).2 ((rescale_corner j).symm ▸ hP0)
  · refine (hmem P 0).2 ?_
    obtain ⟨⟨h4, h5⟩, h6, h7⟩ := mem_interior_standardBox.1 (rescale_mem_interior (k := k) h0)
    have h8 : ∀ x ∈ Icc 0 (rescale j 0).re, (⟨x, (rescale j 0).im⟩ : ℂ) ∈ standardBox k :=
      fun x hx => ⟨⟨hx.1, hx.2.trans h5.le⟩, h6.le, h7.le⟩
    -- the left edge of the box meets no string
    have h9 : (⟨0, (rescale j 0).im⟩ : ℂ) ∈ P := by
      have h9 : Continuous fun y : ℝ => (⟨0, y⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
      refine mem_of_path hP h9 h6.le (fun y hy h => ?_) hP0
      have h10 : (⟨0, y⟩ : ℂ) ∈ frontier (standardBox k) := (mem_frontier_standardBox' rfl).2
        ⟨⟨⟨le_rfl, by positivity⟩, hy.1, hy.2.trans h7.le⟩, .inl rfl⟩
      obtain ⟨⟨i, -, h11⟩, -⟩ := mem_range_standardBoxMark.1 (h1.subset ⟨h10, h⟩)
      simp only at h11
      linarith [i.cast_nonneg (α := ℝ)]
    obtain ⟨W, hW⟩ := (h.finite.subset (sep_subset V (· < (rescale j 0).re))).exists_finset_coe
    have hW' : ∀ x, x ∈ W ↔ x ∈ V ∧ x < (rescale j 0).re := fun x => Finset.mem_coe.symm.trans
      (hW ▸ Iff.rfl)
    have h10 := h.even
    rw [← hW, ncard_coe_finset] at h10
    refine (IsCoherent.mem_iff_of_lines hP h4.le (V := W) (fun v hv => ?_) (fun x hx hxW => ?_)
      fun v hv => ?_).2 (iff_of_true h9 h10)
    · exact ⟨h.pos v ((hW' v).1 hv).1, ((hW' v).1 hv).2⟩
    · obtain ⟨h11, h12⟩ := h.mem_iff _ (h8 x hx) (h.height 0 h0)
      refine not_or.2 ⟨fun h' => ?_, h12⟩
      have h13 : x ∈ V := h11.1 h'
      obtain rfl : x = (rescale j 0).re := hx.2.eq_of_not_lt fun h => hxW ((hW' x).2 ⟨h13, h⟩)
      obtain ⟨i, -, h14⟩ := (h.hole 0 h0).1 h13
      simp only [Complex.zero_re] at h14
      linarith [i.cast_nonneg (α := ℝ)]
    · obtain ⟨hvV, hv'⟩ := (hW' v).1 hv
      have h11 := h.pos v hvV
      obtain ⟨h12, h13⟩ := h.mem_iff _ (h8 v ⟨h11.le, hv'.le⟩) (h.height 0 h0)
      refine ⟨h12.2 hvV, fun ⟨x, hx⟩ => h13 ?_, h.eventually_re_eq
        (mem_interior_standardBox.2 ⟨⟨h11, hv'.trans h5⟩, h6, h7⟩) (h.height 0 h0)⟩
      exact hx ▸ T.endpoint_mem_boxUnion x

/-- **The annular tangle outside the hole, and the tangles that it surrounds.** -/
theorem exists_annulusTangle {q : ℂ ≃ₜ ℂ} (hq : ⇑q = rescale j) {κ : Type} {g : κ → Sigma L}
    {d : κ → ℂ ≃ₜ ℂ} {B : Set ℂ} (hT : ConsistsOf T g d B) :
    ∃ A : LabelledAnnulusTangle L j k, ∀ {ι : Type} {f : ι → Sigma L} {c : ι → ℂ ≃ₜ ℂ} {S : Set ℂ}
      {T₁ : LabelledBoxTangle L j} {T' : LabelledBoxTangle L k}, ConsistsOf T₁ f c S →
      ConsistsOf T' (Sum.elim g f) (Sum.elim d fun i => (c i).trans q)
        (B \ q '' interior (standardBox j) ∪ q '' S) → A.IsSurrounded T₁ T' := by
  obtain ⟨a, v, ha, hv⟩ : ∃ (a : ℝ) (v : ℂ) (ha : (a : ℂ) ≠ 0),
      ∀ z, rescale j (similarity a v ha z) = z := by
    refine ⟨(j : ℝ) + 2, -⟨1 / 2, 1 / 2⟩, Complex.ofReal_ne_zero.2 (by positivity), fun z => ?_⟩
    rw [rescale, similarity_apply, neg_add_cancel_right, ← Complex.real_smul, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]
  have hbox : ∀ i, (T.chart i).trans (similarity a v ha) '' standardBox (T.size i) ⊆ annulus j k ↔
      T.chart i '' standardBox (T.size i) ⊆ standardBox k := fun i => by
    rw [image_subset_iff, image_subset_iff]
    refine forall₂_congr fun z hz => mem_annulus_iff.trans ?_
    have h1 : rescale j ((T.chart i).trans (similarity a v ha) z) = T.chart i z := hv _
    rw [h1]
    refine and_iff_left_of_imp fun h2 h3 => ?_
    have h4 := interior_subset h3
    exact (h.mem_iff _ (h1 ▸ h2) (h.height _ h4)).2
      (h1 ▸ mem_iUnion_of_mem i (mem_image_of_mem _ hz))
  have hA := h.isAnnularTangle hv
  let A : LabelledAnnulusTangle L j k :=
    ⟨⟨T.toPlanarNetwork.similar a v ha, T.label⟩, hA, fun i hi => T.nonempty i ((hbox i).1 hi)⟩
  refine ⟨A, fun {ι f c S T₁ T'} h₁ h' => ?_⟩
  obtain ⟨rfl, τ, hτ⟩ := hT
  obtain ⟨rfl, τ₁, hτ₁⟩ := h₁
  obtain ⟨h1, τ', hτ'⟩ := h'
  let e : A.Boxes ≃ T.Boxes := Equiv.subtypeEquivRight hbox
  refine ⟨?_, ((e.trans τ.symm).sumCongr τ₁.symm).trans τ', fun i => ?_, fun i => ?_⟩
  · rw [h1, image_union, ← hq]
    refine congrArg (· ∪ _) (ext fun z => ?_)
    have h2 : A.strings = similarity a v ha '' T.curves.support ∩ annulus j k :=
      congrArg (· ∩ _) T.curves.support_similar
    rw [← hv z, ← hq, Set.mem_sdiff, q.injective.mem_set_image, q.injective.mem_set_image, h2,
      mem_inter_iff, (similarity a v ha).injective.mem_set_image, mem_annulus_iff, hq, hv,
      ← and_assoc]
    rfl
  · obtain ⟨i₀, hi₀⟩ := τ.surjective (e i)
    have h2 := (IsBoxOf.isImageBox_iff (a := .refl ℂ) (hτ i₀)).2 (hτ' (.inl i₀))
    have h3 : ((e.trans τ.symm).sumCongr τ₁.symm).trans τ' (.inl i) = τ' (.inl i₀) :=
      congrArg (fun i => τ' (.inl i)) (τ.symm_apply_eq.2 hi₀.symm)
    rw [hi₀] at h2
    rw [h3]
    refine ⟨h2.1, h2.2.1.trans ?_, fun m m' hm => (h2.2.2 m m' hm).trans (hv _).symm⟩
    rw [image_image]
    exact (image_id _).trans (image_congr fun z _ => (hv _).symm)
  · obtain ⟨i, rfl⟩ := τ₁.surjective i
    have h2 := (IsBoxOf.isImageBox_iff (hτ₁ i)).2 (hτ' (.inr i))
    have h3 : ((e.trans τ.symm).sumCongr τ₁.symm).trans τ' (.inr (τ₁ i)) = τ' (.inr i) :=
      congrArg (fun i => τ' (.inr i)) (τ₁.symm_apply_apply i)
    rw [h3, ← hq]
    exact h2

end HasStrip

end Checks.BoxTangle

end
