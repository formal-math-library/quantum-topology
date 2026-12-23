import Canon.Knot.StateSurface.Proofs.Injective.Value

/-!
# Loops that read quotients of two faces

A small loop round the middle of a band, over the diagonal of its box, misses the surface and
reads the quotient of the labels of the two B-quadrants. A path deep below the plane from one
quadrant to another, closed up by a path seen from above, reads the quotient of their labels.

## Main results

* `SkeinStructure.StateSurface.Drawing.exists_bandLoop`
* `SkeinStructure.StateSurface.Drawing.exists_quotientLoop`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold unitInterval
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)
open Canon.LinkDiagram.Visits (quarterSlot)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  {d : Drawing L F V} {c : Fin C.numCrossings}

/-- The point over a box with given coordinates and height. -/
def boxPoint (d : Drawing L F V) (c : Fin C.numCrossings) (w : (ℝ × ℝ) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  planeHeightHomeomorph (d.box c w.1, w.2)

/-- The point over a box depends continuously on coordinates and height. -/
theorem continuous_boxPoint : Continuous (d.boxPoint c) :=
  planeHeightHomeomorph.continuous.comp
    (((d.continuous_box c).comp continuous_fst).prodMk continuous_snd)

/-- The height of a point over a box. -/
theorem boxPoint_height (w : (ℝ × ℝ) × ℝ) : d.boxPoint c w 2 = w.2 :=
  (groundPoint_planeHeightHomeomorph _).2

/-- A point with coordinates in the open square is over the open box. -/
theorem boxPoint_mem_aboveBox {w : (ℝ × ℝ) × ℝ} (h : w.1 ∈ openSquare) :
    d.boxPoint c w ∈ d.aboveBox c :=
  ⟨w.1, h, ((groundPoint_planeHeightHomeomorph (d.box c w.1, w.2)).1).symm⟩

/-- The coordinates of a point over a box. -/
theorem coord_boxPoint {w : (ℝ × ℝ) × ℝ} (h : w.1 ∈ openSquare) :
    d.coord c (d.boxPoint c w) = w.1 :=
  coord_eq (openSquare_subset h) (groundPoint_planeHeightHomeomorph _).1

/-- Off the shadow every point over a box is seen from above. -/
theorem boxPoint_mem_upper {w : (ℝ × ℝ) × ℝ} (h : w.1 ∈ openSquare) (h1 : w.1.1 ≠ 0)
    (h2 : w.1.2 ≠ 0) : d.boxPoint c w ∈ upper (L := L) := by
  rw [mem_upper_iff (boxPoint_mem_aboveBox h), coord_boxPoint h]
  exact ⟨fun e => absurd e h2, fun e => absurd e h1⟩

/-- Off the band of its box, a point over an open quadrant has the label of the quadrant. -/
theorem belowLabel_boxPoint {G : Type} {R : Fin C.numCrossings × Fin 4 → G} {φ : ℝ × ℝ → G}
    (hφ : V.IsFaceLabel R φ) {w : (ℝ × ℝ) × ℝ} (h : w.1 ∈ openSquare) (h1 : w.1.1 ≠ 0)
    (h2 : w.1.2 ≠ 0) (hA : 0 ≤ w.1.1 * w.1.2 ∨ 1 ≤ |w.1.1 - w.1.2|) :
    d.belowLabel R φ (d.boxPoint c w) =
      R (c, quarterSlot (decide (0 < w.1.1)) (decide (0 < w.1.2))) := by
  rw [belowLabel_of_not fun c' hc' => ?_, boxPoint, (groundPoint_planeHeightHomeomorph _).1,
    d.quarter R φ hφ c _ h h1 h2]
  obtain rfl := eq_of_mem_aboveBox hc'.mem_aboveBox (boxPoint_mem_aboveBox h)
  rw [IsBeside, IsPocket, coord_boxPoint h] at hc'
  rcases hc' with ⟨-, hB, hs, -⟩ | ⟨-, e⟩
  · exact hA.elim (fun e => e.not_gt hB) fun e => e.not_gt hs
  · exact h1 e

/-- Over the diagonal of a box the bands are the segment between the arcs at the crossing. -/
theorem eq_zero_of_boxPoint_mem_band {t z : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) {c' : Fin C.numCrossings}
    (h : d.boxPoint c ((t, t), z) ∈ d.band c') :
    c' = c ∧ t = 0 ∧ z ∈ Icc (d.lo c 0) (d.hi c 0) := by
  obtain ⟨⟨s, u⟩, ⟨hs, hu⟩, e⟩ := h
  have hg : d.box c' (bandBase s u) = d.box c (t, t) := by
    have := congrArg groundPoint e
    rwa [groundPoint_bandPoint, boxPoint, (groundPoint_planeHeightHomeomorph _).1] at this
  obtain rfl : c' = c := by
    by_contra hne
    exact disjoint_left.1 (d.disjoint_box hne) ⟨_, bandBase_mem_square hs hu, hg⟩
      ⟨_, ⟨ht, ht⟩, rfl⟩
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (d.injOn_box c' (bandBase_mem_square hs hu) ⟨ht, ht⟩ hg)
  simp only [bandBase] at e1 e2
  obtain rfl : s = 0 := by linarith
  have hz := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
  simp only [bandPoint_height, boxPoint_height, neg_zero] at hz
  have h0 := d.hi_pos c' 0 (by norm_num)
  have h0' := d.lo_neg c' 0 (by norm_num)
  refine ⟨rfl, by linarith, ?_, ?_⟩ <;> rw [← hz] <;> nlinarith [hu.1, hu.2]

/-- Over the diagonal of a box the link is the two points at the crossing. -/
theorem eq_zero_of_boxPoint_mem_carrier {t z : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (h : d.boxPoint c ((t, t), z) ∈ L.carrier) :
    t = 0 ∧ (z = d.hi c 0 ∨ z = d.lo c 0) := by
  rcases (d.mem_carrier_iff c (t, t) ⟨ht, ht⟩ z).1 h with ⟨e, hz⟩ | ⟨e, hz⟩ <;>
    · simp only at e hz
      subst e
      first | exact ⟨rfl, Or.inl hz⟩ | exact ⟨rfl, Or.inr hz⟩

/-- Near the middle of a band, over the diagonal of its box, there are no points of the discs. -/
theorem exists_thick_middle (d : Drawing L F V) (c : Fin C.numCrossings) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ t z, |t| ≤ ε → d.lo c 0 - ε ≤ z → z ≤ d.hi c 0 + ε → ∀ j,
      d.boxPoint c ((t, t), z) ∉ range (d.disc j) := by
  let g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => d.boxPoint c ((p.1, p.1), p.2)
  have hg : Continuous g := continuous_boxPoint.comp (by fun_prop)
  have hclosed : IsClosed (⋃ j, range (d.disc j)) :=
    isClosed_iUnion_of_finite fun j => (isCompact_range (d.isEmbedding_disc j).continuous).isClosed
  have hlo := d.lo_neg c 0 (by norm_num)
  have hhi := d.hi_pos c 0 (by norm_num)
  obtain ⟨δ, hδ, hsub⟩ := ((isCompact_singleton (x := (0 : ℝ))).prod
    (isCompact_Icc (a := d.lo c 0) (b := d.hi c 0))).exists_cthickening_subset_open
      (hclosed.preimage hg).isOpen_compl (by
        rintro ⟨t, z⟩ ⟨rfl : t = 0, hz⟩ hmem
        obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
        have hd : d.hi c 0 - d.lo c 0 ≠ 0 := by linarith
        have hmid : planeHeightHomeomorph (d.box c (bandBase 0 ((d.hi c 0 - z) /
              (d.hi c 0 - d.lo c 0))), (1 - (d.hi c 0 - z) / (d.hi c 0 - d.lo c 0)) * d.hi c 0 +
              (d.hi c 0 - z) / (d.hi c 0 - d.lo c 0) * d.lo c (-0)) ∈ range (d.disc j) := by
          refine (congrArg (· ∈ range (d.disc j)) ?_).mp hj
          refine congrArg planeHeightHomeomorph (Prod.ext (by simp [bandBase]) ?_)
          simp only [neg_zero]
          field_simp
          ring
        rcases d.disc_inter_band j c 0 (by norm_num) _
          ⟨div_nonneg (by linarith [hz.2]) (by linarith), by
            rw [div_le_one (by linarith)]; linarith [hz.1]⟩ hmid with e | e <;> norm_num at e)
  refine ⟨min δ (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
    fun t z ht h1 h2 j hj => ?_⟩
  have hδ' := min_le_left δ (1 / 2)
  let z₀ := max (d.lo c 0) (min z (d.hi c 0))
  have hz₀ : z₀ ∈ Icc (d.lo c 0) (d.hi c 0) :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  refine hsub (Metric.mem_cthickening_of_dist_le (t, z) (0, z₀) δ _ ⟨rfl, hz₀⟩ ?_)
    (mem_iUnion.2 ⟨j, hj⟩)
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_le, abs_le]
  refine ⟨abs_le.1 (ht.trans hδ'), ?_, ?_⟩ <;>
    rcases max_cases (d.lo c 0) (min z (d.hi c 0)) with ⟨e, e₁⟩ | ⟨e, e₁⟩ <;>
    simp only [z₀, e] <;>
    rcases min_cases z (d.hi c 0) with ⟨e', e₂⟩ | ⟨e', e₂⟩ <;> linarith

/-- There is a level below all the bands and the link. -/
theorem exists_deep (d : Drawing L F V) :
    ∃ m < (0 : ℝ), (∀ c, ∀ p ∈ d.band c, m < p 2) ∧ ∀ p ∈ L.carrier, m < p 2 := by
  have hc : IsCompact ((⋃ c, d.band c) ∪ L.carrier) := by
    refine (isCompact_iUnion fun c => ?_).union
      (Knot.Link.image_toPeriodOne L ▸ L.toPeriodOne.isCompact_image)
    refine (isCompact_Icc.prod isCompact_Icc).image ?_
    have := d.continuous_box c
    have := d.continuous_hi c
    have := d.continuous_lo c
    unfold bandPoint bandBase
    fun_prop
  obtain ⟨b, hb⟩ := (hc.image (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2)
    (by fun_prop)).bddBelow
  refine ⟨min b 0 - 1, by linarith [min_le_right b 0], fun c p hp => ?_, fun p hp => ?_⟩
  · linarith [min_le_left b 0, hb ⟨p, Or.inl (mem_iUnion.2 ⟨c, hp⟩), rfl⟩]
  · linarith [min_le_left b 0, hb ⟨p, Or.inr hp, rfl⟩]

variable {G : Type} [Group G] {R : Fin C.numCrossings × Fin 4 → G} {φ : ℝ × ℝ → G}
  {Φ : ∀ {a b : L.toPeriodOne.complement}, Quotient a b → G}

/-- Off the link a point of space is a point of the complement of the link. -/
theorem mem_complement {p : EuclideanSpace ℝ (Fin 3)} (h : p ∉ L.carrier) :
    p ∈ L.toPeriodOne.complement := fun hp => h (Knot.Link.image_toPeriodOne L ▸ hp)

/-- **A loop round the middle of a band** misses the surface and reads the quotient of the
labels of the two B-quadrants. -/
theorem exists_bandLoop (d : Drawing L F V) (hφ : V.IsFaceLabel R φ)
    (hΦ : d.IsPathValue R φ Φ) (c : Fin C.numCrossings) :
    ∃ y : L.toPeriodOne.complement, y ∈ L.toPeriodOne.upperRegion ∧ ∃ γ : Path y y,
      (∀ s, (γ s : EuclideanSpace ℝ (Fin 3)) ∉ F) ∧ Φ (cls γ) = R (c, 0) * (R (c, 2))⁻¹ := by
  obtain ⟨ε, hε, hε1, hdisc⟩ := d.exists_thick_middle c
  have hlo := d.lo_neg c 0 (by norm_num)
  have hhi := d.hi_pos c 0 (by norm_num)
  let m := d.lo c 0 - ε
  let top := d.hi c 0 + ε
  let g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => d.boxPoint c ((p.1, p.1), p.2)
  have hg : Continuous g := continuous_boxPoint.comp (by fun_prop)
  have hI : ∀ t : ℝ, |t| ≤ ε → t ∈ Icc (-1 : ℝ) 1 ∧ ((t, t) : ℝ × ℝ) ∈ openSquare :=
    fun t ht => by
      obtain ⟨a1, a2⟩ := abs_le.1 ht
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  -- a point over the diagonal near the middle, away from the segment between the arcs
  have key : ∀ t z, |t| ≤ ε → m ≤ z → z ≤ top → (t = 0 → z < d.lo c 0 ∨ d.hi c 0 < z) →
      g (t, z) ∉ F ∧ g (t, z) ∉ L.carrier ∧ ∀ c', g (t, z) ∉ d.band c' := by
    intro t z ht h1 h2 h0
    have hband : ∀ c', g (t, z) ∉ d.band c' := fun c' h => by
      obtain ⟨-, e, hz⟩ := eq_zero_of_boxPoint_mem_band (hI t ht).1 h
      rcases h0 e with h | h
      · linarith [hz.1]
      · linarith [hz.2]
    refine ⟨fun h => ?_, fun h => ?_, hband⟩
    · rw [d.surface_eq] at h
      rcases h with h | h <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
      · exact hdisc t z ht h1 h2 k hk
      · exact hband k hk
    · obtain ⟨e, hz⟩ := eq_zero_of_boxPoint_mem_carrier (hI t ht).1 h
      rcases h0 e with h | h <;> rcases hz with hz | hz <;> linarith
  -- along the bottom from one side to the other, and back over the top
  let lowT : I → ℝ := fun s => ε - 2 * ε * s
  let highT : I → ℝ := fun s => -ε + 2 * ε * s
  let highZ : I → ℝ := fun s => top - (top - m) * |2 * (s : ℝ) - 1|
  have hlowT : ∀ s : I, |lowT s| ≤ ε := fun s => by
    simp only [lowT, abs_le]
    constructor <;> nlinarith [s.2.1, s.2.2]
  have hhighT : ∀ s : I, |highT s| ≤ ε := fun s => by
    simp only [highT, abs_le]
    constructor <;> nlinarith [s.2.1, s.2.2]
  have hhighZ : ∀ s : I, m ≤ highZ s ∧ highZ s ≤ top ∧ (highT s = 0 → d.hi c 0 < highZ s) :=
    fun s => by
      have hw : |2 * (s : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
      have hmt : 0 ≤ top - m := by simp only [top, m]; linarith
      refine ⟨?_, ?_, fun h => ?_⟩
      · simp only [highZ]; nlinarith
      · simp only [highZ]; nlinarith [abs_nonneg (2 * (s : ℝ) - 1)]
      · have : (2 * (s : ℝ) - 1) = 0 := by
          simp only [highT] at h
          rcases mul_eq_zero.1 (show ε * (2 * (s : ℝ) - 1) = 0 by linarith) with h | h
          exacts [absurd h hε.ne', h]
        simp only [highZ, this, abs_zero, mul_zero, sub_zero, top]
        linarith
  have htopm : m ≤ top := by simp only [top, m]; linarith
  have klow : ∀ s, _ := fun s : I => key (lowT s) m (hlowT s) le_rfl htopm
    fun _ => Or.inl (by simp only [m]; linarith)
  have khigh : ∀ s, _ := fun s : I => key (highT s) (highZ s) (hhighT s) (hhighZ s).1
    (hhighZ s).2.1 fun h => Or.inr ((hhighZ s).2.2 h)
  let A : L.toPeriodOne.complement :=
    ⟨g (ε, m), mem_complement (key ε m (by rw [abs_of_pos hε]) le_rfl htopm
      fun h => absurd h hε.ne').2.1⟩
  let B : L.toPeriodOne.complement :=
    ⟨g (-ε, m), mem_complement (key (-ε) m (by rw [abs_neg, abs_of_pos hε]) le_rfl htopm
      fun h => absurd h (neg_ne_zero.2 hε.ne')).2.1⟩
  have hclow : Continuous lowT := by simp only [lowT]; fun_prop
  have hchigh : Continuous fun s => (highT s, highZ s) := by simp only [highT, highZ]; fun_prop
  let γ : Path A B :=
    { toFun := fun s => ⟨g (lowT s, m), mem_complement (klow s).2.1⟩
      continuous_toFun := (hg.comp (hclow.prodMk continuous_const)).subtype_mk _
      source' := Subtype.ext (by simp [lowT, A])
      target' := Subtype.ext (show g (lowT 1, m) = g (-ε, m) by
        congr 2; simp [lowT]; ring) }
  let δ : Path B A :=
    { toFun := fun s => ⟨g (highT s, highZ s), mem_complement (khigh s).2.1⟩
      continuous_toFun := (hg.comp hchigh).subtype_mk _
      source' := Subtype.ext (show g (highT 0, highZ 0) = g (-ε, m) by
        simp [highT, highZ])
      target' := Subtype.ext (show g (highT 1, highZ 1) = g (ε, m) by
        congr 2
        · simp [highT]; ring
        · norm_num [highZ]) }
  have hεI : ∀ t : ℝ, |t| = ε → ((t, t) : ℝ × ℝ) ∈ openSquare ∧ t ≠ 0 := fun t ht =>
    ⟨(hI t ht.le).2, fun h => hε.ne' (by rw [← ht, h, abs_zero])⟩
  obtain ⟨hA, hAne⟩ := hεI ε (abs_of_pos hε)
  obtain ⟨hB, hBne⟩ := hεI (-ε) (by rw [abs_neg, abs_of_pos hε])
  have hAu : A ∈ L.toPeriodOne.upperRegion := boxPoint_mem_upper hA hAne hAne
  have hBu : B ∈ L.toPeriodOne.upperRegion := boxPoint_mem_upper hB hBne hBne
  refine ⟨A, hAu, γ.trans δ, fun s => ?_, ?_⟩
  · have hs : (γ.trans δ) s ∈ range γ ∪ range δ := Path.trans_range γ δ ▸ mem_range_self s
    rcases hs with ⟨r, e⟩ | ⟨r, e⟩ <;> rw [← e]
    exacts [(klow r).1, (khigh r).1]
  rw [Path.Homotopic.Quotient.mk_trans, hΦ.mul,
    hΦ.upper_eq δ ?_, one_mul, hΦ.below_eq γ hAu hBu fun s => ⟨?_, (klow s).2.2⟩]
  · simp only [A, B, g]
    rw [belowLabel_boxPoint (w := ((ε, ε), m)) hφ hA hAne hAne (Or.inl (mul_self_nonneg _)),
      belowLabel_boxPoint (w := ((-ε, -ε), m)) hφ hB hBne hBne (Or.inl (mul_self_nonneg _))]
    simp [quarterSlot, hε, hε.not_gt]
  · show d.boxPoint c _ 2 < 0
    rw [boxPoint_height]
    simp only [m]
    linarith
  · rintro _ ⟨s, rfl⟩
    show d.boxPoint c _ ∈ upper (L := L)
    have h := hI _ (hhighT s)
    rw [mem_upper_iff (boxPoint_mem_aboveBox h.2), coord_boxPoint h.2, boxPoint_height]
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> simp only at e ⊢ <;>
      (have := (hhighZ s).2.2 e; rw [e]; linarith)

/-- **A loop with the quotient of two labels.** At any point seen from above some loop reads the
quotient of the labels at any two slots. -/
theorem exists_quotientLoop (d : Drawing L F V) (hφ : V.IsFaceLabel R φ)
    (hΦ : d.IsPathValue R φ Φ) (x y : Fin C.numCrossings × Fin 4) {b : L.toPeriodOne.complement}
    (hb : b ∈ L.toPeriodOne.upperRegion) : ∃ q : Quotient b b, Φ q = R y * (R x)⁻¹ := by
  obtain ⟨m, hm, hband, hlink⟩ := d.exists_deep
  -- a point deep below the quadrant at a slot
  have hcol : ∀ x : Fin C.numCrossings × Fin 4, ∃ A : L.toPeriodOne.complement,
      A ∈ L.toPeriodOne.upperRegion ∧ (A : EuclideanSpace ℝ (Fin 3)) 2 = m ∧
      d.belowLabel R φ A = R x := by
    rintro ⟨c, k⟩
    obtain ⟨u, v, rfl⟩ : ∃ u v, quarterSlot u v = k := by revert k; decide
    let sg : Bool → ℝ := fun e => if e then 3 / 4 else -(3 / 4)
    have hsg : ∀ e, sg e ∈ Ioo (-1 : ℝ) 1 ∧ sg e ≠ 0 ∧ decide (0 < sg e) = e := fun e => by
      cases e <;> norm_num [sg]
    have hsq : ((sg u, sg v) : ℝ × ℝ) ∈ openSquare := ⟨(hsg u).1, (hsg v).1⟩
    have hL : d.boxPoint c ((sg u, sg v), m) ∉ L.carrier := fun h =>
      (hlink _ h).ne' (boxPoint_height _)
    refine ⟨⟨_, mem_complement hL⟩, boxPoint_mem_upper hsq (hsg u).2.1 (hsg v).2.1,
      boxPoint_height _, ?_⟩
    rw [belowLabel_boxPoint hφ hsq (hsg u).2.1 (hsg v).2.1, (hsg u).2.2, (hsg v).2.2]
    cases u <;> cases v <;> norm_num [sg]
  obtain ⟨A, hA, hAm, hAl⟩ := hcol x
  obtain ⟨B, hB, hBm, hBl⟩ := hcol y
  -- the segment between them is deep below
  let f : I → EuclideanSpace ℝ (Fin 3) := fun s =>
    (1 - (s : ℝ)) • (A : EuclideanSpace ℝ (Fin 3)) + (s : ℝ) • (B : EuclideanSpace ℝ (Fin 3))
  have hf2 : ∀ s, f s 2 = m := fun s => by
    simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hAm, hBm]
    ring
  let γ : Path A B :=
    { toFun := fun s => ⟨f s, mem_complement fun h => (hlink _ h).ne' (hf2 s)⟩
      continuous_toFun := (by simp only [f]; fun_prop : Continuous f).subtype_mk _
      source' := Subtype.ext (by simp [f])
      target' := Subtype.ext (by simp [f]) }
  have hU := L.toPeriodOne.isSimplyConnected_upperRegion.isPathConnected
  let δ := hU.joinedIn b hb A hA
  let δ' := hU.joinedIn B hB b hb
  refine ⟨(cls δ.somePath).trans ((cls γ).trans (cls δ'.somePath)), ?_⟩
  rw [hΦ.mul, hΦ.mul, hΦ.upper_eq _ (range_subset_iff.2 δ.somePath_mem),
    hΦ.upper_eq _ (range_subset_iff.2 δ'.somePath_mem),
    hΦ.below_eq γ hA hB fun s => ⟨(hf2 s).trans_lt hm, fun c h => (hband c _ h).ne' (hf2 s)⟩,
    hAl, hBl, one_mul, mul_one]

end SkeinStructure.StateSurface.Drawing

end
