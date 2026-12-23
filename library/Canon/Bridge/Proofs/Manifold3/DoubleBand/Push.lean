/-
Pushing the sides of a cut space down an attached strip.
-/
import Canon.Bridge.Proofs.Manifold3.DoubleBand.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Collar.Push

/-!
# Pushing the sides of a cut space down a strip

To a space cut along a subset a strip is attached along the two sides.  In each half band the
strip continues the band, and a slide along the common coordinate, damped by a part of unity,
moves the sides a little way down the strip.  After all parts of unity the sides have come half
way down, which is Connelly's proof that locally collared sets are collared.

## Main definitions

* `Canon.BandAtlas.wide`: the cut space with the strip;
* `Canon.BandAtlas.IsPush`: maps of the wide space that lower the sides by given parts of unity.

## Main results

* `Canon.BandAtlas.exists_isPush_step`: the elementary step, with its formula in a band;
* `Canon.BandAtlas.IsPush.exists_isPush_univ`: the sides can be lowered by all parts of unity.
-/

open Set Filter Topology
open Canon.OpenCollarExtension (slide slide_slide slide_of_notMem slide_self slide_le_of_le
  le_slide_of_ge continuous_slide slide_of_le)

noncomputable section

namespace Canon.BandAtlas

universe u

variable {M : Type u} [TopologicalSpace M] {S : Set M} {ι : Type} [Fintype ι] (B : BandAtlas S ι)

/-- The cut space with a closed strip attached along its sides. -/
def wide : Set ((M × (ι → ℝ)) × ℝ) :=
  {p | p.1 ∈ B.cut ∧ p.2 ∈ Icc (-1 : ℝ) 0 ∧ (p.2 = 0 ∨ p.1.1 ∈ S)}

theorem mk_mem_wide {e : M × (ι → ℝ)} (he : e ∈ B.sides) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 0) :
    (e, s) ∈ B.wide :=
  ⟨he.1, hs, Or.inr he.2⟩

/-- A half band continued by the strip. -/
def stripChart (i : ι) (ε : ℝ) (q : S × ℝ) : (M × (ι → ℝ)) × ℝ :=
  (B.halfBand i ε (q.1, max q.2 0), min q.2 0)

/-- The coordinate along a half band and the strip. -/
def stripCoord (i : ι) (p : (M × (ι → ℝ)) × ℝ) : S × ℝ :=
  (((B.band i).symm p.1.1).1, |B.height i p.1.1| + p.2)

variable {B} {i : ι} {ε : ℝ}

theorem max_mem {q : S × ℝ} (hq : q ∈ B.dom i ×ˢ Ico (-1 : ℝ) 1) :
    (q.1, max q.2 0) ∈ B.dom i ×ˢ Ico (0 : ℝ) 1 :=
  ⟨hq.1, le_max_right _ _, max_lt hq.2.2 one_pos⟩

theorem stripCoord_stripChart (hε : |ε| = 1) {q : S × ℝ}
    (hq : q ∈ B.dom i ×ˢ Ico (-1 : ℝ) 1) : B.stripCoord i (B.stripChart i ε q) = q := by
  have hs := side_source hε (max_mem hq)
  simp only [stripCoord, stripChart, halfBand, height, side, (B.band i).left_inv hs, abs_mul, hε,
    one_mul, abs_of_nonneg (le_max_right q.2 0), max_add_min, add_zero]

theorem continuousAt_stripCoord {p : (M × (ι → ℝ)) × ℝ} (hp : p.1.1 ∈ (B.band i).target) :
    ContinuousAt (B.stripCoord i) p := by
  have h : ContinuousAt (fun p : (M × (ι → ℝ)) × ℝ => (B.band i).symm p.1.1) p :=
    ((B.band i).continuousAt_symm hp).comp (f := fun p : (M × (ι → ℝ)) × ℝ => p.1.1) (by fun_prop)
  exact (continuous_fst.continuousAt.comp h).prodMk
    ((continuous_snd.continuousAt.comp h).abs.add continuous_snd.continuousAt)

theorem stripCoord_coe {u : S} {g : ι → ℝ} (hu : (u : M) ∈ (B.band i).target) (s : ℝ) :
    B.stripCoord i (((u : M), g), s) = (u, s) := by
  simp [stripCoord, height, (B.symm_coe hu).2]

variable [T2Space M]

theorem continuousOn_stripChart (hε : |ε| = 1) :
    ContinuousOn (B.stripChart i ε) (B.dom i ×ˢ Ico (-1 : ℝ) 1) :=
  ((continuousOn_halfBand hε).comp (by fun_prop) fun _ hq => max_mem hq).prodMk
    (by fun_prop)

theorem stripChart_apply_self (hε : |ε| = 1) {q : S × ℝ}
    (hq : q ∈ B.dom i ×ˢ Ico (-1 : ℝ) 1) :
    ε * (B.stripChart i ε q).1.2 i = B.weight i (B.side i ε (q.1, max q.2 0)) := by
  simp only [stripChart]
  rw [halfBand_apply_self hε (max_mem hq), ← mul_assoc, ← sq, ← sq_abs, hε]
  ring

theorem stripChart_mem_wide (hε : |ε| = 1) {q : S × ℝ}
    (hq : q ∈ B.dom i ×ˢ Ico (-1 : ℝ) 1) : B.stripChart i ε q ∈ B.wide := by
  refine ⟨halfBand_mem_cut hε (max_mem hq), ⟨le_min hq.2.1 (by norm_num), min_le_right _ _⟩, ?_⟩
  rcases le_total 0 q.2 with h | h
  · exact Or.inl (min_eq_right h)
  · refine Or.inr ?_
    show B.side i ε (q.1, max q.2 0) ∈ S
    rw [max_eq_right h, side_zero hq.1]
    exact q.1.2

theorem stripChart_stripCoord (hε : |ε| = 1) {p : (M × (ι → ℝ)) × ℝ} (hp : p ∈ B.wide)
    (hi : 0 < ε * p.1.2 i) :
    B.stripCoord i p ∈ B.dom i ×ˢ Ico (-1 : ℝ) 1 ∧
      B.stripChart i ε (B.stripCoord i p) = p := by
  obtain ⟨⟨x, g⟩, s⟩ := p
  obtain ⟨hc, hs, hor⟩ := hp
  dsimp only at hc hs hor hi
  have hT : x ∈ (B.band i).target :=
    B.mem_target_of_ne_zero (p := (x, g)) hc (right_ne_zero_of_mul hi.ne')
  obtain ⟨ε', hε', ⟨u, t⟩, hq, he⟩ := exists_halfBand_eq hc hT
  obtain rfl : ε = ε' := by
    have h1 := congrArg (fun p : M × (ι → ℝ) => ε * p.2 i) he
    simp only [halfBand_apply_self hε' hq] at h1
    rw [← h1] at hi
    have := B.weight_nonneg i (B.side i ε' (u, t))
    rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;>
      rcases eq_or_eq_neg_of_abs_eq hε' with rfl | rfl <;> first | rfl | linarith
  have hcoord : B.stripCoord i ((x, g), s) = (u, t + s) := by
    have hx : B.side i ε (u, t) = x := congrArg Prod.fst he
    subst hx
    simp only [stripCoord, height, side, (B.band i).left_inv (side_source hε hq), abs_mul, hε,
      one_mul, abs_of_nonneg hq.2.1]
  rw [hcoord]
  have hts : t = 0 ∨ s = 0 := by
    rcases hor with h | h
    · exact Or.inr h
    · refine hq.2.1.eq_or_lt.imp Eq.symm fun ht => absurd ?_ (side_notMem hε ⟨hq.1, ht, hq.2.2⟩)
      rw [show B.side i ε (u, t) = x from congrArg Prod.fst he]
      exact h
  have hmem : (u, t + s) ∈ B.dom i ×ˢ Ico (-1 : ℝ) 1 :=
    ⟨hq.1, by linarith [hq.2.1, hs.1], by linarith [hq.2.2, hs.2]⟩
  refine ⟨hmem, ?_⟩
  have hmax : max (t + s) 0 = t ∧ min (t + s) 0 = s := by
    rcases hts with rfl | rfl
    · exact ⟨by simpa using hs.2, by simpa using hs.2⟩
    · exact ⟨by simpa using hq.2.1, by simpa using hq.2.1⟩
  show (B.halfBand i ε (u, max (t + s) 0), min (t + s) 0) = _
  rw [hmax.1, hmax.2, he]

variable (B)

/-- The data of a slide in the band `i`. -/
structure SlideData (i : ι) where
  /-- The pieces over which the slide moves. -/
  carrier : Set S
  /-- The width of the slide above the subset. -/
  width : ℝ
  isCompact_carrier : IsCompact carrier
  width_pos : 0 < width
  width_lt_one : width < 1
  subset_dom : carrier ⊆ B.dom i
  weight_pos : ∀ u ∈ carrier, ∀ t : ℝ, |t| ≤ width → 0 < B.weight i (B.band i (u, t))
  part_eq_zero : ∀ u : S, u ∉ carrier → B.part i u = 0

omit [T2Space M] in
theorem exists_slideData [CompactSpace M] (hS : IsClosed S) (i : ι) :
    Nonempty (B.SlideData i) := by
  let C : Set S := Subtype.val ⁻¹' tsupport (B.part i)
  have hC : IsCompact C :=
    hS.isClosedEmbedding_subtypeVal.isCompact_preimage (isClosed_tsupport _).isCompact
  have hpos : ∀ u ∈ C, 0 < B.weight i u := fun u hu => B.tsupport_part i hu
  have hdom : C ⊆ B.dom i := fun u hu => (B.symm_coe (B.mem_target (hpos u hu))).1
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ u ∈ C, 0 < B.weight i (B.band i (u, t)) := by
    refine hC.eventually_forall_of_forall_eventually fun u hu => ?_
    have hc : ContinuousAt (fun z : ℝ × S => B.weight i (B.band i (z.2, z.1))) (0, u) :=
      (B.weight i).continuous.continuousAt.comp
        (((B.band i).continuousAt (B.mk_zero_mem_source (hdom hu))).comp
          (f := fun z : ℝ × S => (z.2, z.1)) (x := (0, u)) (by fun_prop))
    exact hc.eventually (lt_mem_nhds (by simpa [B.band_zero i u (hdom hu)] using hpos u hu))
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨⟨C, min (δ / 2) (1 / 2), hC, lt_min (half_pos hδ) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), hdom, fun u hu t ht => hsub (by
      rw [Real.dist_eq, sub_zero]
      exact (ht.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)) u hu,
    fun u hu => image_eq_zero_of_notMem_tsupport hu⟩⟩

/-- The new coordinate under the slide from the level of `a` to that of `b`. -/
def slideCoord (δ : ℝ) (a b : C(M, ℝ)) (q : S × ℝ) : S × ℝ :=
  (q.1, slide (-(3 / 4)) δ (-(a q.1) / 2) (-(b q.1) / 2) q.2)

/-- The slide in the band `i`, on both sides, the identity elsewhere. -/
def move (i : ι) (δ : ℝ) (a b : C(M, ℝ)) (p : (M × (ι → ℝ)) × ℝ) : (M × (ι → ℝ)) × ℝ :=
  if 0 < p.1.2 i then B.stripChart i 1 (slideCoord δ a b (B.stripCoord i p))
  else if p.1.2 i < 0 then B.stripChart i (-1) (slideCoord δ a b (B.stripCoord i p))
  else p

variable {B} {a b : C(M, ℝ)}

omit [T2Space M] in
theorem move_eq (δ : ℝ) (a b : C(M, ℝ)) (hε : |ε| = 1) {p : (M × (ι → ℝ)) × ℝ}
    (hp : 0 < ε * p.1.2 i) :
    B.move i δ a b p = B.stripChart i ε (slideCoord δ a b (B.stripCoord i p)) := by
  rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
  · simp only [one_mul] at hp
    simp [move, hp]
  · have : p.1.2 i < 0 := by linarith
    simp [move, this, this.le.not_gt]

/-- The levels between which a slide moves: they agree off the carrier. -/
structure IsLevelPair (D : B.SlideData i) (a b : C(M, ℝ)) : Prop where
  fst_mem : ∀ u : S, a u ∈ Icc (0 : ℝ) 1
  snd_mem : ∀ u : S, b u ∈ Icc (0 : ℝ) 1
  eq_off : ∀ u : S, u ∉ D.carrier → a u = b u

namespace IsLevelPair

variable {D : B.SlideData i}

omit [T2Space M] in
theorem symm (h : IsLevelPair D a b) : IsLevelPair D b a :=
  ⟨h.snd_mem, h.fst_mem, fun u hu => (h.eq_off u hu).symm⟩

omit [T2Space M] in
theorem level_mem (h : IsLevelPair D a b) (u : S) :
    -(a u) / 2 ∈ Ioo (-(3 / 4)) D.width ∧ -(b u) / 2 ∈ Ioo (-(3 / 4)) D.width := by
  have := D.width_pos
  have := h.fst_mem u
  have := h.snd_mem u
  simp only [mem_Icc, mem_Ioo] at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

omit [T2Space M] in
theorem slideCoord_symm (h : IsLevelPair D a b) (q : S × ℝ) :
    slideCoord D.width b a (slideCoord D.width a b q) = q :=
  Prod.ext rfl (slide_slide (h.level_mem q.1).1 (h.level_mem q.1).2)

omit [T2Space M] in
theorem moved (h : IsLevelPair D a b) {q : S × ℝ} (hne : slideCoord D.width a b q ≠ q) :
    q.1 ∈ D.carrier ∧ q.2 ∈ Ioo (-(3 / 4)) D.width ∧
      (slideCoord D.width a b q).2 ∈ Ioo (-(3 / 4)) D.width := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hu
    exact hne (Prod.ext rfl (by simp [slideCoord, h.eq_off q.1 hu, slide_self]))
  · by_contra ht
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    exact hne (Prod.ext rfl (slide_of_notMem (h.level_mem q.1).1 ht))
  · by_contra ht
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    have h1 := slide_of_notMem (q := -(a q.1) / 2) (h.level_mem q.1).2 ht
    have h2 : slide (-(3 / 4)) D.width (-(b q.1) / 2) (-(a q.1) / 2)
        (slideCoord D.width a b q).2 = q.2 :=
      slide_slide (h.level_mem q.1).1 (h.level_mem q.1).2
    exact hne (Prod.ext rfl (h1.symm.trans h2))

/-- What the slide does over a point of one half band. -/
theorem spec (h : IsLevelPair D a b) (hε : |ε| = 1) {p : (M × (ι → ℝ)) × ℝ} (hp : p ∈ B.wide)
    (hi : 0 < ε * p.1.2 i) :
    B.move i D.width a b p ∈ B.wide ∧
      slideCoord D.width a b (B.stripCoord i p) ∈ B.dom i ×ˢ Ico (-1 : ℝ) 1 ∧
      0 < ε * (B.move i D.width a b p).1.2 i ∧
      B.stripCoord i (B.move i D.width a b p) = slideCoord D.width a b (B.stripCoord i p) := by
  obtain ⟨hmem, heq⟩ := stripChart_stripCoord hε hp hi
  rw [move_eq _ a b hε hi]
  set q := B.stripCoord i p
  by_cases hne : slideCoord D.width a b q = q
  · rw [hne, heq]
    exact ⟨hp, hmem, hi, rfl⟩
  obtain ⟨hu, -, ht⟩ := h.moved hne
  have hmem' : slideCoord D.width a b q ∈ B.dom i ×ˢ Ico (-1 : ℝ) 1 :=
    ⟨hmem.1, by linarith [ht.1], ht.2.trans D.width_lt_one⟩
  refine ⟨stripChart_mem_wide hε hmem', hmem', ?_, stripCoord_stripChart hε hmem'⟩
  rw [stripChart_apply_self hε hmem']
  refine D.weight_pos _ hu _ ?_
  rw [abs_mul, hε, one_mul, abs_of_nonneg (le_max_right _ _)]
  exact max_le ht.2.le D.width_pos.le

omit [T2Space M] in
theorem exists_abs_eq_one {g : ℝ} (h : g ≠ 0) : ∃ ε : ℝ, |ε| = 1 ∧ 0 < ε * g := by
  rcases h.lt_or_gt with h | h
  · exact ⟨-1, by simp, by linarith⟩
  · exact ⟨1, by simp, by linarith⟩

omit [T2Space M] in
theorem move_of_eq_zero {δ : ℝ} {p : (M × (ι → ℝ)) × ℝ} (h : p.1.2 i = 0) :
    B.move i δ a b p = p := by simp [move, h]

theorem mapsTo (h : IsLevelPair D a b) : MapsTo (B.move i D.width a b) B.wide B.wide := by
  intro p hp
  by_cases h0 : p.1.2 i = 0
  · rwa [move_of_eq_zero h0]
  · obtain ⟨ε, hε, hi⟩ := exists_abs_eq_one h0
    exact (h.spec hε hp hi).1

theorem leftInvOn (h : IsLevelPair D a b) :
    LeftInvOn (B.move i D.width b a) (B.move i D.width a b) B.wide := by
  intro p hp
  by_cases h0 : p.1.2 i = 0
  · simp [move_of_eq_zero h0]
  · obtain ⟨ε, hε, hi⟩ := exists_abs_eq_one h0
    obtain ⟨-, -, hi', hc⟩ := h.spec hε hp hi
    rw [move_eq _ b a hε hi', hc, h.slideCoord_symm]
    exact (stripChart_stripCoord hε hp hi).2

theorem continuousOn (h : IsLevelPair D a b) : ContinuousOn (B.move i D.width a b) B.wide := by
  classical
  let K : ℝ → Set ((M × (ι → ℝ)) × ℝ) := fun ε =>
    B.stripChart i ε '' (D.carrier ×ˢ Icc (-(3 / 4) : ℝ) D.width)
  have hsub : D.carrier ×ˢ Icc (-(3 / 4) : ℝ) D.width ⊆ B.dom i ×ˢ Ico (-1 : ℝ) 1 := fun q hq =>
    ⟨D.subset_dom hq.1, by linarith [hq.2.1], hq.2.2.trans_lt D.width_lt_one⟩
  have hK : ∀ ε, |ε| = 1 → IsClosed (K ε) := fun ε hε =>
    ((D.isCompact_carrier.prod isCompact_Icc).image_of_continuousOn
      ((continuousOn_stripChart hε).mono hsub)).isClosed
  have hKi : ∀ ε, |ε| = 1 → ∀ p ∈ K ε, 0 < ε * p.1.2 i := by
    rintro ε hε _ ⟨q, hq, rfl⟩
    rw [stripChart_apply_self hε (hsub hq)]
    refine D.weight_pos _ hq.1 _ ?_
    rw [abs_mul, hε, one_mul, abs_of_nonneg (le_max_right _ _)]
    exact max_le hq.2.2 D.width_pos.le
  have hid : ∀ p ∈ B.wide, p ∉ K 1 ∪ K (-1) → B.move i D.width a b p = p := by
    intro p hp hpK
    by_cases h0 : p.1.2 i = 0
    · exact move_of_eq_zero h0
    obtain ⟨ε, hε, hi⟩ := exists_abs_eq_one h0
    obtain ⟨-, heq⟩ := stripChart_stripCoord hε hp hi
    rw [move_eq _ a b hε hi]
    by_cases hne : slideCoord D.width a b (B.stripCoord i p) = B.stripCoord i p
    · rw [hne, heq]
    · obtain ⟨hu, ht, -⟩ := h.moved hne
      refine absurd ?_ hpK
      have : p ∈ K ε := ⟨_, ⟨hu, Ioo_subset_Icc_self ht⟩, heq⟩
      rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
      · exact Or.inl this
      · exact Or.inr this
  intro p hp
  by_cases h0 : p.1.2 i = 0
  · have hpK : p ∉ K 1 ∪ K (-1) := by
      rintro (hpK | hpK)
      · simpa [h0] using hKi 1 (by simp) p hpK
      · simpa [h0] using hKi (-1) (by simp) p hpK
    refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (move_of_eq_zero h0)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (((hK 1 (by simp)).union (hK (-1) (by simp))).isOpen_compl.mem_nhds hpK)] with p' h1 h2
    exact hid p' h1 h2
  obtain ⟨ε, hε, hi⟩ := exists_abs_eq_one h0
  have hopen : ∀ᶠ p' in 𝓝[B.wide] p, 0 < ε * p'.1.2 i :=
    nhdsWithin_le_nhds ((show Continuous fun p' : (M × (ι → ℝ)) × ℝ => ε * p'.1.2 i by fun_prop)
      |>.continuousAt.eventually (lt_mem_nhds hi))
  have hT : p.1.1 ∈ (B.band i).target := B.mem_target_of_ne_zero hp.1 h0
  have hc : ContinuousAt (fun p' => slideCoord D.width a b (B.stripCoord i p')) p := by
    have hs : Continuous (slideCoord (S := S) D.width a b) :=
      continuous_fst.prodMk (continuous_slide (by fun_prop) (by fun_prop) continuous_snd
        fun q => (h.level_mem q.1).1)
    exact hs.continuousAt.comp (continuousAt_stripCoord hT)
  refine (ContinuousWithinAt.congr_of_eventuallyEq ?_ (hopen.mono fun p' hp' =>
    move_eq _ a b hε hp') (move_eq _ a b hε hi))
  refine Tendsto.comp (continuousOn_stripChart hε _ (h.spec hε hp hi).2.1)
    (tendsto_nhdsWithin_iff.2 ⟨hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩)
  filter_upwards [hopen, self_mem_nhdsWithin] with p' h1 h2
  exact (h.spec hε h2 h1).2.1

omit [T2Space M] in
theorem slide_level (h : IsLevelPair D a b) (u : S) :
    slideCoord D.width a b (u, -(a u) / 2) = (u, -(b u) / 2) :=
  Prod.ext rfl <| le_antisymm (slide_le_of_le (h.level_mem u).1 (h.level_mem u).2 le_rfl)
    (le_slide_of_ge (h.level_mem u).1 (h.level_mem u).2 le_rfl)

omit [T2Space M] in
/-- Over a point at which the two levels agree nothing moves. -/
theorem slideCoord_of_eq {δ : ℝ} {q : S × ℝ} (h : a q.1 = b q.1) : slideCoord δ a b q = q :=
  Prod.ext rfl (by simp [slideCoord, h, slide_self])

theorem move_fixed {δ : ℝ} {e : M × (ι → ℝ)} (he : e ∈ B.sides)
    (hab : a e.1 = b e.1) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 0) :
    B.move i δ a b (e, s) = (e, s) := by
  by_cases h0 : e.2 i = 0
  · exact move_of_eq_zero h0
  · obtain ⟨ε, hε, hi⟩ := exists_abs_eq_one h0
    have hc : B.stripCoord i (e, s) = (⟨e.1, he.2⟩, s) :=
      stripCoord_coe (u := ⟨e.1, he.2⟩) (g := e.2) (B.mem_target_of_ne_zero he.1 h0) s
    rw [move_eq (p := (e, s)) _ a b hε hi, slideCoord_of_eq (by rw [hc]; exact hab)]
    exact (stripChart_stripCoord hε (B.mk_mem_wide he hs) hi).2

theorem eq_of_apply_eq_zero (h : IsLevelPair D a b) {e : M × (ι → ℝ)} (he : e ∈ B.sides)
    (h0 : e.2 i = 0) : a e.1 = b e.1 := by
  by_contra hne
  have hu : (⟨e.1, he.2⟩ : S) ∈ D.carrier := by
    by_contra hu
    exact hne (h.eq_off _ hu)
  have hw : 0 < B.weight i e.1 := by
    simpa [B.band_zero i _ (D.subset_dom hu)] using
      D.weight_pos _ hu 0 (by simpa using D.width_pos.le)
  obtain ⟨ε, hε, heq⟩ := exists_halfBand_zero he (B.mem_target hw)
  have := halfBand_apply_self hε (q := (⟨e.1, he.2⟩, (0 : ℝ)))
    ⟨D.subset_dom hu, left_mem_Ico.2 one_pos⟩
  rw [heq, h0, side_zero (D.subset_dom hu)] at this
  rcases mul_eq_zero.1 this.symm with h' | h'
  · simp [h'] at hε
  · exact hw.ne' h'

theorem move_level (h : IsLevelPair D a b) {e : M × (ι → ℝ)} (he : e ∈ B.sides) :
    B.move i D.width a b (e, -(a e.1) / 2) = (e, -(b e.1) / 2) := by
  have ha := h.fst_mem ⟨e.1, he.2⟩
  have hb := h.snd_mem ⟨e.1, he.2⟩
  by_cases h0 : e.2 i = 0
  · rw [move_of_eq_zero h0, h.eq_of_apply_eq_zero he h0]
  · obtain ⟨ε, hε, hi⟩ := exists_abs_eq_one h0
    have hT := B.mem_target_of_ne_zero he.1 h0
    have hc : ∀ s, B.stripCoord i (e, s) = (⟨e.1, he.2⟩, s) := fun s =>
      stripCoord_coe (u := ⟨e.1, he.2⟩) (g := e.2) hT s
    rw [move_eq (p := (e, -(a e.1) / 2)) _ a b hε hi, hc, h.slide_level, ← hc]
    exact (stripChart_stripCoord hε (B.mk_mem_wide he ⟨by linarith [hb.2], by linarith [hb.1]⟩)
      hi).2

theorem move_low (h : IsLevelPair D a b) {p : (M × (ι → ℝ)) × ℝ} (hp : p ∈ B.wide)
    (hS : p.1.1 ∈ S) (hlow : p.2 ≤ -(a p.1.1) / 2) :
    (B.move i D.width a b p).1.1 ∈ S ∧
      (B.move i D.width a b p).2 ≤ -(b (B.move i D.width a b p).1.1) / 2 := by
  obtain ⟨e, s⟩ := p
  by_cases h0 : e.2 i = 0
  · rw [move_of_eq_zero h0]
    exact ⟨hS, hlow.trans_eq (by rw [h.eq_of_apply_eq_zero ⟨hp.1, hS⟩ h0])⟩
  · obtain ⟨ε, hε, hi⟩ := exists_abs_eq_one h0
    have hc : B.stripCoord i (e, s) = (⟨e.1, hS⟩, s) :=
      stripCoord_coe (u := ⟨e.1, hS⟩) (g := e.2) (B.mem_target_of_ne_zero hp.1 h0) s
    have hmem := (h.spec hε hp hi).2.1
    rw [move_eq (p := (e, s)) _ a b hε hi, hc] at *
    have hle : (slideCoord D.width a b (⟨e.1, hS⟩, s)).2 ≤ -(b e.1) / 2 :=
      slide_le_of_le (h.level_mem ⟨e.1, hS⟩).1 (h.level_mem ⟨e.1, hS⟩).2 hlow
    have h0' : (slideCoord D.width a b (⟨e.1, hS⟩, s)).2 ≤ 0 :=
      hle.trans (by linarith [(h.snd_mem ⟨e.1, hS⟩).1])
    have h1 : (B.stripChart i ε (slideCoord D.width a b (⟨e.1, hS⟩, s))).1.1 = e.1 := by
      show B.side i ε (_, max _ 0) = e.1
      rw [max_eq_right h0', side_zero hmem.1]
      rfl
    rw [h1]
    exact ⟨hS, (min_le_left _ _).trans hle⟩

theorem move_mem_iff (h : IsLevelPair D a b) {T : Set M}
    (hT : ∀ q ∈ (B.band i).source, B.band i q ∈ T ↔ (q.1 : M) ∈ T) {p : (M × (ι → ℝ)) × ℝ}
    (hp : p ∈ B.wide) : (B.move i D.width a b p).1.1 ∈ T ↔ p.1.1 ∈ T := by
  by_cases h0 : p.1.2 i = 0
  · rw [move_of_eq_zero h0]
  · obtain ⟨ε, hε, hi⟩ := exists_abs_eq_one h0
    have hmem := (h.spec hε hp hi).2.1
    have hx := B.mem_target_of_ne_zero hp.1 h0
    rw [move_eq _ a b hε hi]
    refine (hT _ (side_source hε (max_mem hmem))).trans ?_
    rw [← iff_comm]
    conv_lhs => rw [← (B.band i).right_inv hx, hT _ ((B.band i).map_target hx)]
    rfl

end IsLevelPair

/-- The part of unity summed over some of the bands. -/
def level (B : BandAtlas S ι) (F : Finset ι) : C(M, ℝ) := ∑ i ∈ F, B.part i

omit [T2Space M] in
theorem level_apply (F : Finset ι) (x : M) : B.level F x = ∑ i ∈ F, B.part i x := by
  simp [level, ContinuousMap.sum_apply]

omit [T2Space M] in
theorem level_mem (F : Finset ι) (u : S) : B.level F u ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩ <;> rw [level_apply]
  · exact Finset.sum_nonneg fun i _ => B.part_nonneg i u
  · rw [← B.sum_part u u.2]
    exact Finset.sum_le_univ_sum_of_nonneg fun i => B.part_nonneg i u

variable (B) in
/-- Mutually inverse maps of the wide space that lower the sides by the parts of unity of some of
the bands. -/
structure IsPush (F : Finset ι) (down up : (M × (ι → ℝ)) × ℝ → (M × (ι → ℝ)) × ℝ) : Prop where
  continuousOn_down : ContinuousOn down B.wide
  continuousOn_up : ContinuousOn up B.wide
  mapsTo_down : MapsTo down B.wide B.wide
  mapsTo_up : MapsTo up B.wide B.wide
  up_down : LeftInvOn up down B.wide
  down_up : LeftInvOn down up B.wide
  down_zero : ∀ e ∈ B.sides, down (e, 0) = (e, -(B.level F e.1) / 2)
  down_low : ∀ p ∈ B.wide, p.1.1 ∈ S → (down p).1.1 ∈ S ∧ (down p).2 ≤ -(B.level F (down p).1.1) / 2
  up_low : ∀ p ∈ B.wide, p.1.1 ∈ S → p.2 ≤ -(B.level F p.1.1) / 2 → (up p).1.1 ∈ S
  up_mem_iff : ∀ T : Set M, (∀ i, ∀ q ∈ (B.band i).source, B.band i q ∈ T ↔ (q.1 : M) ∈ T) →
    ∀ p ∈ B.wide, (up p).1.1 ∈ T ↔ p.1.1 ∈ T

omit [T2Space M] in
theorem isPush_empty : B.IsPush ∅ id id where
  continuousOn_down := continuousOn_id
  continuousOn_up := continuousOn_id
  mapsTo_down := mapsTo_id _
  mapsTo_up := mapsTo_id _
  up_down _ _ := rfl
  down_up _ _ := rfl
  down_zero e _ := by simp [level]
  down_low p hp h := ⟨h, by simpa [level] using hp.2.1.2⟩
  up_low _ _ h _ := h
  up_mem_iff _ _ _ _ := Iff.rfl

/-- One more part of unity, by one slide. -/
theorem IsPush.exists_insert [DecidableEq ι] {F : Finset ι} {down up}
    (h : B.IsPush F down up) (hi : i ∉ F) (D : B.SlideData i) :
    B.IsPush (insert i F) (B.move i D.width (B.level F) (B.level (insert i F)) ∘ down)
      (up ∘ B.move i D.width (B.level (insert i F)) (B.level F)) := by
  have hl : IsLevelPair D (B.level F) (B.level (insert i F)) :=
    ⟨level_mem F, level_mem _, fun u hu => by
      simp [level_apply, Finset.sum_insert hi, D.part_eq_zero u hu]⟩
  exact
    { continuousOn_down := hl.continuousOn.comp h.continuousOn_down h.mapsTo_down
      continuousOn_up := h.continuousOn_up.comp hl.symm.continuousOn hl.symm.mapsTo
      mapsTo_down := hl.mapsTo.comp h.mapsTo_down
      mapsTo_up := h.mapsTo_up.comp hl.symm.mapsTo
      up_down := fun p hp => by
        simp only [Function.comp_apply]
        rw [hl.leftInvOn (h.mapsTo_down hp), h.up_down hp]
      down_up := fun p hp => by
        simp only [Function.comp_apply]
        rw [h.down_up (hl.symm.mapsTo hp), hl.symm.leftInvOn hp]
      down_zero := fun e he => by
        rw [Function.comp_apply, h.down_zero e he, hl.move_level he]
      down_low := fun p hp hpS =>
        hl.move_low (h.mapsTo_down hp) (h.down_low p hp hpS).1 (h.down_low p hp hpS).2
      up_low := fun p hp hpS hle =>
        h.up_low _ (hl.symm.mapsTo hp) (hl.symm.move_low hp hpS hle).1
          (hl.symm.move_low hp hpS hle).2
      up_mem_iff := fun T hT p hp =>
        (h.up_mem_iff T hT _ (hl.symm.mapsTo hp)).trans (hl.symm.move_mem_iff (hT i) hp) }

/-- All remaining parts of unity can be added, without change over the points at which they
vanish. -/
theorem IsPush.exists_isPush_univ [CompactSpace M] (hS : IsClosed S) {F : Finset ι} {down up}
    (h : B.IsPush F down up) :
    ∃ down' up', B.IsPush Finset.univ down' up' ∧ ∀ e ∈ B.sides,
      (∀ j ∉ F, B.part j e.1 = 0) → ∀ s ∈ Icc (-1 : ℝ) 0, up' (e, s) = up (e, s) := by
  classical
  suffices key : ∀ G : Finset ι, Disjoint F G → ∃ down' up', B.IsPush (F ∪ G) down' up' ∧
      ∀ e ∈ B.sides, (∀ j ∈ G, B.part j e.1 = 0) →
        ∀ s ∈ Icc (-1 : ℝ) 0, up' (e, s) = up (e, s) by
    obtain ⟨d, u, hp, hfix⟩ := key Fᶜ disjoint_compl_right
    rw [Finset.union_compl] at hp
    exact ⟨d, u, hp, fun e he hz => hfix e he fun j hj => hz j (Finset.mem_compl.1 hj)⟩
  intro G
  induction G using Finset.induction with
  | empty => exact fun _ => ⟨down, up, by simpa using h, fun e _ _ s _ => rfl⟩
  | @insert j G hj ih =>
    intro hd
    rw [Finset.disjoint_insert_right] at hd
    obtain ⟨d, u, hp, hfix⟩ := ih hd.2
    have hjn : j ∉ F ∪ G := by simp [hd.1, hj]
    obtain ⟨D⟩ := B.exists_slideData hS j
    rw [Finset.union_insert]
    refine ⟨_, _, hp.exists_insert hjn D, fun e he hz s hs => ?_⟩
    rw [Function.comp_apply, IsLevelPair.move_fixed he (by
      simp [level_apply, Finset.sum_insert hjn, hz j (Finset.mem_insert_self _ _)]) hs]
    exact hfix e he (fun l hl => hz l (Finset.mem_insert_of_mem hl)) s hs

/-- The elementary step, with its formula over the subset: where the part of unity is one the
upper half of the strip is carried linearly into the band. -/
theorem exists_isPush_step [CompactSpace M] (hS : IsClosed S) (i : ι) :
    ∃ down up, B.IsPush {i} down up ∧ ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ e ∈ B.sides, B.part i e.1 = 1 → ∃ ε : ℝ, |ε| = 1 ∧ 0 < ε * e.2 i ∧
        ∀ s ∈ Icc (-(1 / 2) : ℝ) 0,
          (up (e, s)).1.1 =
            B.band i (((B.band i).symm e.1).1, ε * (c * (2 * s + 1))) := by
  classical
  obtain ⟨D⟩ := B.exists_slideData hS i
  have h0 : IsLevelPair D (B.level ∅) (B.level {i}) :=
    ⟨level_mem _, level_mem _, fun u hu => by simp [level_apply, D.part_eq_zero u hu]⟩
  have hp := isPush_empty.exists_insert (Finset.notMem_empty i) D
  rw [insert_empty_eq] at hp
  have hd := D.width_pos
  refine ⟨_, _, hp,
    D.width / (2 * D.width + 1), by positivity,
    (div_lt_one (by positivity)).2 (by linarith), fun e he hpart => ?_⟩
  have hw : 0 < B.weight i e.1 :=
    B.tsupport_part i (subset_tsupport _ (by simp [hpart]))
  have hT := B.mem_target hw
  have hne : e.2 i ≠ 0 := fun h => by
    have := h0.eq_of_apply_eq_zero he h
    simp [level_apply, hpart] at this
  obtain ⟨ε, hε, hi⟩ := IsLevelPair.exists_abs_eq_one hne
  refine ⟨ε, hε, hi, fun s hs => ?_⟩
  have hc : B.stripCoord i (e, s) = (⟨e.1, he.2⟩, s) :=
    stripCoord_coe (u := ⟨e.1, he.2⟩) (g := e.2) hT s
  have hsl : slideCoord D.width (B.level {i}) (B.level ∅) (⟨e.1, he.2⟩, s) =
      (⟨e.1, he.2⟩, D.width / (2 * D.width + 1) * (2 * s + 1)) := by
    refine Prod.ext rfl ?_
    simp only [slideCoord, level_apply, Finset.sum_empty, Finset.sum_singleton,
      hpart]
    rw [OpenCollarExtension.slide_of_ge ⟨by norm_num, by linarith⟩ (by linarith [hs.1])
      (by linarith [hs.2])]
    have : 2 * D.width + 1 ≠ 0 := by positivity
    rw [show D.width - -1 / 2 = (2 * D.width + 1) / 2 by ring, div_div_eq_mul_div]
    field_simp
    ring
  simp only [Function.comp_apply, id_eq, move_eq (p := (e, s)) _ _ _ hε hi, hc, hsl, stripChart,
    halfBand, side, (B.symm_coe (u := ⟨e.1, he.2⟩) hT).2]
  rw [max_eq_left (mul_nonneg (by positivity) (by linarith [hs.1]))]

end Canon.BandAtlas
