import Canon.Knot.StateSurface.Proofs.Injective.Regions

/-!
# Labels of the regions of a drawing agree up to constants

The points seen from above, the points below the plane off the bands, and the points between the
arcs of the boxes cover space less the link.  Where two of these regions meet, their labels differ
on the points seen from above by a factor that is constant nearby.

## Main results

* `SkeinStructure.StateSurface.Drawing.mem_cover`
* `SkeinStructure.StateSurface.Drawing.eventually_belowLabel_of_upper`
* `SkeinStructure.StateSurface.Drawing.eventually_belowLabel_of_between`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)
open Canon.LinkDiagram.Visits (quarterSlot)

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  {d : Drawing L F V} {c : Fin C.numCrossings} {G : Type} [Group G]
  {R : Fin C.numCrossings × Fin 4 → G} {φ : ℝ × ℝ → G} {p : EuclideanSpace ℝ (Fin 3)}

/-- The label of a point between the arcs of a box: it depends on the side of the upper arc. -/
def bridgeLabel (d : Drawing L F V) (c : Fin C.numCrossings) (R : Fin C.numCrossings × Fin 4 → G)
    (r : EuclideanSpace ℝ (Fin 3)) : G :=
  if 0 < (d.coord c r).2 then R (c, 2) * (R (c, 1))⁻¹ else 1

/-- A sign is kept nearby. -/
theorem eventually_sign {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContinuousAt g p) (h : g p ≠ 0) :
    ∀ᶠ r in 𝓝 p, g r ≠ 0 ∧ decide (0 < g r) = decide (0 < g p) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [hg.eventually (eventually_lt_nhds h)] with r hr
    exact ⟨hr.ne, by simp [hr.not_gt, h.not_gt]⟩
  · filter_upwards [hg.eventually (eventually_gt_nhds h)] with r hr
    exact ⟨hr.ne', by simp [hr, h]⟩

/-- The first coordinate is continuous above the box. -/
theorem continuousAt_coord_fst (hp : p ∈ d.aboveBox c) :
    ContinuousAt (fun r => (d.coord c r).1) p :=
  continuous_fst.continuousAt.comp (continuousAt_coord hp)

/-- The second coordinate is continuous above the box. -/
theorem continuousAt_coord_snd (hp : p ∈ d.aboveBox c) :
    ContinuousAt (fun r => (d.coord c r).2) p :=
  continuous_snd.continuousAt.comp (continuousAt_coord hp)

/-- A strand over or under a point has the height `0`, or is an arc of a box there. -/
theorem shadow_cases (d : Drawing L F V) {i : Fin L.toPeriodOne.numComponents} {t : ℝ}
    (h : L.toPeriodOne.shadow i t = groundPoint p) :
    L.toPeriodOne.curve i t 2 = 0 ∨ ∃ c, p ∈ d.aboveBox c ∧
      ((d.coord c p).2 = 0 ∧ L.toPeriodOne.curve i t 2 = d.hi c (d.coord c p).1 ∨
        (d.coord c p).1 = 0 ∧ L.toPeriodOne.curve i t 2 = d.lo c (d.coord c p).2) := by
  by_cases hin : ∃ c, groundPoint p ∈ d.box c '' square
  · obtain ⟨c, u, hu, e⟩ := hin
    have hend : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → s ∉ Ioo (-1 : ℝ) 1 → s = -1 ∨ s = 1 :=
      fun {s} h1 h2 => (h1.1.eq_or_lt).imp Eq.symm fun h => h1.2.eq_or_lt.resolve_right
        fun h' => h2 ⟨h, h'⟩
    have key : u ∈ openSquare → p ∈ d.aboveBox c ∧ d.coord c p = u := fun ho =>
      ⟨⟨u, ho, e⟩, coord_eq hu e.symm⟩
    rcases height_cases hu (h.trans e.symm) with ⟨h2, hz⟩ | ⟨h1, hz⟩
    · by_cases hi' : u.1 ∈ Ioo (-1 : ℝ) 1
      · obtain ⟨hp, hc⟩ := key ⟨hi', by simp [h2]⟩
        exact Or.inr ⟨c, hp, Or.inl ⟨by rw [hc, h2], by rw [hc, hz]⟩⟩
      · exact Or.inl (hz.trans (d.hi_end c _ (hend hu.1 hi')))
    · by_cases hi' : u.2 ∈ Ioo (-1 : ℝ) 1
      · obtain ⟨hp, hc⟩ := key ⟨by simp [h1], hi'⟩
        exact Or.inr ⟨c, hp, Or.inr ⟨by rw [hc, h1], by rw [hc, hz]⟩⟩
      · exact Or.inl (hz.trans (d.lo_end c _ (hend hu.2 hi')))
  · refine Or.inl (d.height_eq_zero _ (mem_carrier_curve i t) fun c hc => hin ⟨c, ?_⟩)
    rwa [L.toPeriodOne.groundPoint_curve, h] at hc

/-- The regions cover space less the link. -/
theorem mem_cover (d : Drawing L F V) (hp : p ∉ L.carrier) :
    p ∈ upper (L := L) ∨ p ∈ d.below ∨ ∃ c, p ∈ d.between c := by
  by_cases hu : p ∈ upper (L := L)
  · exact Or.inl hu
  obtain ⟨i, t, hsh, hle⟩ : ∃ i t, L.toPeriodOne.Overlies i t p := by
    simpa [upper] using hu
  have hlt : p 2 < L.toPeriodOne.curve i t 2 := hle.lt_of_ne fun he => hp <| by
    have hm := mem_carrier_curve (L := L) i t
    rwa [show L.toPeriodOne.curve i t = p from ?_] at hm
    rw [← planeHeightHomeomorph.apply_symm_apply (L.toPeriodOne.curve i t),
      ← planeHeightHomeomorph.apply_symm_apply p]
    exact congrArg _ (Prod.ext hsh he.symm)
  refine Or.inr ?_
  by_cases hb : p 2 < 0 ∧ ∀ c, p ∉ d.band c
  · exact Or.inl hb
  refine Or.inr ?_
  rcases lt_or_ge (p 2) 0 with hneg | hpos
  · obtain ⟨c, hc⟩ : ∃ c, p ∈ d.band c := by simpa [hneg] using hb
    obtain ⟨⟨s, u⟩, ⟨hs, huI⟩, rfl⟩ := hc
    rw [bandPoint_height] at hneg hlt
    simp only at hneg hlt
    have hs' : s ∈ Ioo (-1 : ℝ) 1 := by
      refine ⟨hs.1.lt_of_ne fun e => ?_, hs.2.lt_of_ne fun e => ?_⟩ <;> subst e <;>
        simp [d.hi_end, d.lo_end] at hneg
    have hsq : bandBase s u ∈ openSquare := by
      obtain ⟨u0, u1⟩ := huI
      obtain ⟨s0, s1⟩ := hs'
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [bandBase] <;> nlinarith
    have hco : d.coord c (d.bandPoint c (s, u)) = bandBase s u :=
      coord_eq (openSquare_subset hsq) (groundPoint_bandPoint (d := d) (c := c) (s, u))
    have hab : d.bandPoint c (s, u) ∈ d.aboveBox c :=
      ⟨_, hsq, (groundPoint_bandPoint (d := d) (c := c) (s, u)).symm⟩
    have hpos := d.hi_pos c s hs'
    have hlo := d.lo_neg c (-s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    rcases shadow_cases d hsh with h | ⟨c', hc', h⟩
    · -- the strand in the plane is not over a box
      have := height_cases (openSquare_subset hsq)
        (hsh.trans (groundPoint_bandPoint (d := d) (c := c) (s, u)))
      simp only [bandBase] at this
      rcases this with ⟨-, hz⟩ | ⟨-, hz⟩
      · exact absurd (hz.symm.trans h) (d.hi_pos c _ hsq.1).ne'
      · exact absurd (hz.symm.trans h) (d.lo_neg c _ hsq.2).ne
    obtain rfl := eq_of_mem_aboveBox hab hc'
    -- on the shadow the band is at the crossing, or else on the link
    have hz : s = 0 := by
      by_contra hne
      rw [hco] at h
      rcases h with ⟨h0, hz⟩ | ⟨h0, hz⟩ <;> simp only [bandBase] at h0 hz <;> rw [hz] at hlt
      · have hu0 : u = 0 := by simpa [hne] using h0
        simp [hu0] at hlt
      · have hu1 : u = 1 := by linarith [(mul_eq_zero.1 h0).resolve_right hne]
        simp [hu1] at hlt
    subst hz
    have hends : ∀ w, (w = 0 ∨ w = (1 : ℝ)) → d.bandPoint c (0, w) ∈ L.carrier := fun w hw => by
      rw [bandPoint]
      refine (d.mem_carrier_iff c _ (bandBase_mem_square (by norm_num)
        (by rcases hw with rfl | rfl <;> norm_num)) _).2 ?_
      rcases hw with rfl | rfl <;> simp [bandBase]
    have hu0 : 0 < u := huI.1.lt_of_ne fun e => hp (hends u (Or.inl e.symm))
    have hu1 : u < 1 := huI.2.lt_of_ne fun e => hp (hends u (Or.inr e))
    refine ⟨c, hab, ?_⟩
    rw [hco, bandPoint_height]
    simp only [bandBase, mul_zero, neg_zero] at hpos hlo ⊢
    constructor <;> nlinarith
  · rcases shadow_cases d hsh with h | ⟨c, hc, ⟨h2, hz⟩ | ⟨-, hz⟩⟩
    · linarith
    · refine ⟨c, hc, ?_, hz ▸ hlt⟩
      rw [h2]
      linarith [d.lo_neg c 0 (by norm_num)]
    · linarith [d.lo_neg c _ (coord_spec hc).1.2]

omit [Group G] in
/-- Near a point of the second axis over the lower arc, all labels below the plane are that of
the B-quadrant beside it. -/
theorem eventually_belowLabel_axis (hφ : V.IsFaceLabel R φ) (hp : p ∈ d.aboveBox c)
    (hx : (d.coord c p).1 = 0) (hy : (d.coord c p).2 ≠ 0)
    (hlo : d.lo c (d.coord c p).2 < p 2) :
    ∀ᶠ r in 𝓝 p, d.belowLabel R φ r = R (c, quarterSlot (decide (0 < (d.coord c p).2))
      (decide (0 < (d.coord c p).2))) := by
  have hne : (d.coord c p).1 - (d.coord c p).2 ≠ 0 := by simpa [hx] using hy
  have hh : d.bandHeight c (d.coord c p) = d.lo c (d.coord c p).2 := by
    rw [bandHeight, hx]
    simp [hy]
  have hs : |(d.coord c p).1 - (d.coord c p).2| < 1 := by
    rw [hx, zero_sub, abs_neg]
    exact abs_lt.2 (coord_spec hp).1.2
  filter_upwards [isOpen_aboveBox.mem_nhds hp,
    ((continuous_abs.comp (continuous_fst.sub continuous_snd)).continuousAt.comp
      (continuousAt_coord hp)).eventually (eventually_lt_nhds hs),
    (continuousAt_height hp hne).eventually
      (eventually_gt_nhds (show 0 < p 2 - d.bandHeight c (d.coord c p) by
        rw [hh]; exact sub_pos.2 hlo)),
    eventually_sign (continuousAt_coord_snd hp) hy] with r h1 h2 h3 hsign
  rw [← hsign.2]
  by_cases hb : d.IsBeside c r
  · exact belowLabel_of_isBeside hb
  -- off the second axis and outside the pocket the point is over the B-quadrant
  have hrx : (d.coord c r).1 ≠ 0 := fun h => hb (Or.inr ⟨h1, h⟩)
  have hpos : 0 < (d.coord c r).1 * (d.coord c r).2 :=
    (mul_ne_zero hrx hsign.1).lt_or_gt.resolve_left fun h =>
      hb (Or.inl ⟨h1, h, h2, sub_pos.1 h3⟩)
  rw [belowLabel_of_not fun c' hc' => hb (eq_of_mem_aboveBox hc'.mem_aboveBox h1 ▸ hc'),
    ← (coord_spec h1).2, d.quarter R φ hφ c _ (coord_spec h1).1 hrx hsign.1]
  refine congrArg R (Prod.ext rfl (congrArg₂ quarterSlot (decide_eq_decide.2 ?_) rfl))
  exact ⟨fun h => pos_of_mul_pos_right hpos h.le, fun h => pos_of_mul_pos_left hpos h.le⟩

omit [Group G] in
/-- Near a pocket, all labels below the plane are that of the B-quadrant beside it. -/
theorem eventually_belowLabel_pocket (hp : d.IsPocket c p) :
    ∀ᶠ r in 𝓝 p, d.belowLabel R φ r = R (c, quarterSlot (decide (0 < (d.coord c p).2))
      (decide (0 < (d.coord c p).2))) := by
  filter_upwards [eventually_isPocket hp, eventually_sign (continuousAt_coord_snd hp.1)
    fun h => by simp [IsPocket, h] at hp] with r hr hsign
  rw [belowLabel_of_isBeside (Or.inl hr), hsign.2]

omit [Group G] in
/-- Below the plane, the label is constant near the points seen from above. -/
theorem eventually_belowLabel_of_upper (hφ : V.IsFaceLabel R φ) (hp : p ∈ d.below)
    (hu : p ∈ upper (L := L)) :
    ∀ᶠ r in 𝓝 p, d.belowLabel R φ r = d.belowLabel R φ p := by
  by_cases hb : ∃ c, d.IsBeside c p
  · obtain ⟨c, hc⟩ := hb
    rw [belowLabel_of_isBeside hc]
    rcases hc with hc | ⟨hc, hx⟩
    · exact eventually_belowLabel_pocket hc
    · obtain ⟨h1, h2⟩ := (mem_upper_iff hc).1 hu
      refine eventually_belowLabel_axis hφ hc hx (fun hy => ?_) (h2 hx)
      have := h1 hy
      rw [hx] at this
      linarith [d.hi_pos c 0 (by norm_num), hp.1]
  push Not at hb
  -- no strand is above or below the point
  have hoff : ∀ i t, L.toPeriodOne.shadow i t ≠ groundPoint p := fun i t h => by
    have hlt : L.toPeriodOne.curve i t 2 < p 2 := not_le.1 fun hle => hu i t ⟨h, hle⟩
    rcases shadow_cases d h with h0 | ⟨c, hc, ⟨-, hz⟩ | ⟨hx, -⟩⟩
    · linarith [hp.1]
    · linarith [hp.1, d.hi_pos c _ (coord_spec hc).1.1]
    · exact hb c (Or.inr ⟨hc, hx⟩)
  rw [belowLabel_of_not hb]
  have haxis : ∀ c, ∀ᶠ r in 𝓝 p, r ∈ d.aboveBox c → (d.coord c r).1 ≠ 0 := fun c => by
    have hK : IsClosed (groundPoint ⁻¹' (d.box c '' ({0} ×ˢ Icc (-1 : ℝ) 1))) :=
      ((isCompact_singleton.prod isCompact_Icc).image (d.continuous_box c)).isClosed.preimage
        Canon.continuous_groundPoint
    have hpK : p ∉ groundPoint ⁻¹' (d.box c '' ({0} ×ˢ Icc (-1 : ℝ) 1)) := by
      rintro ⟨u, ⟨h1, h2⟩, e⟩
      have h1' : u.1 = 0 := h1
      obtain ⟨i, t, e1, -⟩ := exists_strand (d := d) (c := c) (u := u) (z := d.lo c u.2)
        ((d.mem_carrier_iff c u ⟨by simp [h1'], h2⟩ _).2 (Or.inr ⟨h1', rfl⟩))
      exact hoff i t (e1.trans e)
    filter_upwards [hK.isOpen_compl.mem_nhds hpK] with r hr hrc h0
    exact hr ⟨_, ⟨h0, openSquare_subset (coord_spec hrc).1 |>.2⟩, (coord_spec hrc).2⟩
  filter_upwards [eventually_all.2 fun c => eventually_not_isPocket hp (fun h => hb c (Or.inl h))
      fun h h0 => hb c (Or.inr ⟨h, h0⟩), eventually_all.2 haxis,
    Canon.continuous_groundPoint.continuousAt.eventually (hφ.eventually_eq _ hoff)]
    with r h1 h2 h3
  rw [belowLabel_of_not fun c => not_or.2 ⟨h1 c, fun h => h2 c h.1 h.2⟩, h3]

/-- Between the arcs, the label is constant near the points seen from above. -/
theorem eventually_bridgeLabel (hb : p ∈ d.between c) (hu : p ∈ upper (L := L)) :
    ∀ᶠ r in 𝓝 p, d.bridgeLabel c R r = d.bridgeLabel c R p := by
  filter_upwards [eventually_sign (continuousAt_coord_snd hb.1) (snd_ne_zero_of_mem hb hu)]
    with r hr
  simp only [bridgeLabel, decide_eq_decide.1 hr.2]

/-- Where a point is between the arcs, the labels below the plane are those between the arcs up
to a constant factor. -/
theorem eventually_belowLabel_of_between (hφ : V.IsFaceLabel R φ)
    (hdehn : ∀ c, R (c, 2) * (R (c, 1))⁻¹ = R (c, 3) * (R (c, 0))⁻¹)
    (hp : p ∈ d.below) (hb : p ∈ d.between c) :
    ∃ k, ∀ᶠ r in 𝓝 p, r ∈ upper (L := L) → d.belowLabel R φ r = d.bridgeLabel c R r * k := by
  have hside : ∀ {r}, decide (0 < (d.coord c r).2) = decide (0 < (d.coord c p).2) →
      R (c, quarterSlot (decide (0 < (d.coord c p).2)) (decide (0 < (d.coord c p).2))) =
        d.bridgeLabel c R r * R (c, quarterSlot (decide (0 < (d.coord c p).2)) false) := by
    intro r hr
    rw [decide_eq_decide] at hr
    by_cases h : 0 < (d.coord c p).2 <;> simp [bridgeLabel, quarterSlot, hr, h]
  by_cases hnear : d.IsBeside c p
  · refine ⟨R (c, quarterSlot (decide (0 < (d.coord c p).2)) false), ?_⟩
    have hy : (d.coord c p).2 ≠ 0 := by
      rcases hnear with h | ⟨-, hx⟩
      · exact fun h0 => by simp [IsPocket, h0] at h
      intro hy
      -- the band passes the crossing between the arcs
      have h1 : d.lo c 0 < p 2 := by simpa [hy] using hb.2.1
      have h2 : p 2 < d.hi c 0 := by simpa [hx] using hb.2.2
      refine hp.2 c ⟨(0, (d.hi c 0 - p 2) / (d.hi c 0 - d.lo c 0)),
        ⟨⟨by norm_num, by norm_num⟩, div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
      · rw [div_le_one (by linarith)]
        linarith
      · rw [eq_lift_coord hb.1, bandPoint, show d.coord c p = (0, 0) from Prod.ext hx hy]
        refine congrArg planeHeightHomeomorph (Prod.ext (by simp [bandBase]) ?_)
        have : d.hi c 0 - d.lo c 0 ≠ 0 := by linarith
        simp only [(groundPoint_planeHeightHomeomorph _).2, neg_zero]
        field_simp
        ring
    have hlabel : ∀ᶠ r in 𝓝 p, d.belowLabel R φ r = R (c, quarterSlot
        (decide (0 < (d.coord c p).2)) (decide (0 < (d.coord c p).2))) :=
      hnear.elim eventually_belowLabel_pocket
        fun h => eventually_belowLabel_axis hφ h.1 h.2 hy hb.2.1
    filter_upwards [hlabel, eventually_sign (continuousAt_coord_snd hb.1) hy] with r hr hsign hru
    rw [hr, hside hsign.2]
  have hx : (d.coord c p).1 ≠ 0 := fun h => hnear (Or.inr ⟨hb.1, h⟩)
  refine ⟨R (c, quarterSlot (decide (0 < (d.coord c p).1)) false), ?_⟩
  filter_upwards [isOpen_between.mem_nhds hb,
    eventually_not_isPocket hp (fun h => hnear (Or.inl h)) fun _ => hx,
    eventually_sign (continuousAt_coord_fst hb.1) hx] with r hr hnot hsign hru
  rw [belowLabel_of_not fun c' hc' => ?_, ← (coord_spec hr.1).2,
    d.quarter R φ hφ c _ (coord_spec hr.1).1 hsign.1 (snd_ne_zero_of_mem hr hru), hsign.2,
    bridgeLabel]
  · have h0 : R (c, 3) = R (c, 2) * (R (c, 1))⁻¹ * R (c, 0) := by
      rw [hdehn c, inv_mul_cancel_right]
    by_cases h : 0 < (d.coord c r).2 <;> by_cases h' : 0 < (d.coord c p).1 <;>
      simp [quarterSlot, h, h', h0]
  · obtain rfl := eq_of_mem_aboveBox hc'.mem_aboveBox hr.1
    exact hc'.elim hnot fun h => hsign.1 h.2

end SkeinStructure.StateSurface.Drawing
