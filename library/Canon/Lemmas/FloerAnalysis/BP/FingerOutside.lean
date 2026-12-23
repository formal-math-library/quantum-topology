/-
The regions of the diagram of a sided finger outside the finger.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerCells

/-!
# Regions outside a sided finger

In the diagram of a sided finger a cell between two verticals is cut into the part above the
finger, which is one region, the band of the finger, and the part below, which is one region
inside the chart.  The last cell without basepoint keeps one region beyond the finger.

## Main definitions

* `FloerAnalysis.BP.belowCell`: the part below the finger between two abscissae.

## Main results

* `FloerAnalysis.BP.IsSidedFinger.component_above`,
  `FloerAnalysis.BP.IsSidedFinger.component_below`,
  `FloerAnalysis.BP.IsSidedFinger.component_beyond`: the three regions.
* `FloerAnalysis.BP.IsSidedFinger.region_cases_middle`: nothing else is left of a middle cell.
-/

open Set Metric Manifold3 Topology

noncomputable section

namespace FloerAnalysis.BP

/-- An open preconnected part of `U` that is closed in `U` is the component of each of its
points. -/
theorem connectedComponentIn_eq_of_clopen {X : Type*} [TopologicalSpace X] {S U : Set X}
    (hS : IsPreconnected S) (ho : IsOpen S) (hsub : S ⊆ U) (hcl : closure S ∩ U ⊆ S) {y : X}
    (hy : y ∈ S) : connectedComponentIn U y = S := by
  refine subset_antisymm ?_ (hS.subset_connectedComponentIn hy hsub)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union ho
    isClosed_closure.isOpen_compl (disjoint_left.2 fun x hx hx' => hx' (subset_closure hx))
    (fun x hx => ?_) ⟨y, mem_connectedComponentIn (hsub hy), hy⟩
  by_cases h : x ∈ closure S
  · exact Or.inl (hcl ⟨h, connectedComponentIn_subset _ _ hx⟩)
  · exact Or.inr h

/-- The part of the strip between `c` and `c'` above the line and below the finger. -/
def belowCell (c c' : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo c c' ∧ z.im ∈ Ioo (-4) (-arcHeight z.re)}

/-- The part below the finger is open, preconnected and not empty. -/
theorem belowCell_spec {c c' : ℝ} (h : c < c') :
    IsOpen (belowCell c c') ∧ IsPreconnected (belowCell c c') ∧ (belowCell c c').Nonempty := by
  have hcont := continuous_arcHeight
  have heq : belowCell c c' =
      (fun p : ℝ × ℝ => (⟨p.1, -4 + p.2 * (4 - arcHeight p.1)⟩ : ℂ)) '' (Ioo c c' ×ˢ Ioo 0 1) := by
    ext z
    constructor
    · rintro ⟨hre, him⟩
      have hpos : 0 < 4 - arcHeight z.re := by linarith [arcHeight_le_one z.re]
      refine ⟨(z.re, (z.im + 4) / (4 - arcHeight z.re)), ⟨hre, ?_, ?_⟩, Complex.ext rfl ?_⟩
      · exact div_pos (by linarith [him.1]) hpos
      · exact (div_lt_one hpos).2 (by linarith [him.2])
      · show -4 + (z.im + 4) / (4 - arcHeight z.re) * (4 - arcHeight z.re) = z.im
        rw [div_mul_cancel₀ _ hpos.ne']
        ring
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      refine ⟨hx, ?_, ?_⟩
      · show -4 < -4 + t * (4 - arcHeight x)
        nlinarith [ht.1, arcHeight_le_one x]
      · show -4 + t * (4 - arcHeight x) < -arcHeight x
        nlinarith [ht.2, arcHeight_le_one x]
  refine ⟨?_, ?_, ?_⟩
  · exact (isOpen_Ioo.preimage Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im (hcont.comp Complex.continuous_re).neg))
  · rw [heq]
    have hmap : Continuous fun p : ℝ × ℝ => (p.1, -4 + p.2 * (4 - arcHeight p.1)) := by fun_prop
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
      (Complex.equivRealProdCLM.symm.continuous.comp hmap).continuousOn
  · rw [heq]
    exact ((nonempty_Ioo.2 h).prod (nonempty_Ioo.2 zero_lt_one)).image _

/-- A point of the plane lies on the right circle of a finger exactly if its height is the height
of the circle over its abscissa, provided that this height is positive. -/
theorem mem_sphere_half_iff_arcHeight {z : ℂ} (hz : z.re ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) :
    z ∈ sphere (1 / 2 : ℂ) 1 ↔ |z.im| = arcHeight z.re := by
  have h : 0 < 1 - (z.re - 1 / 2) ^ 2 := by nlinarith [hz.1, hz.2]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, mem_balls_real.2.2, arcHeight,
    eq_comm (a := |z.im|), Real.sqrt_eq_iff_eq_sq h.le (abs_nonneg _), sq_abs]
  constructor <;> intro e <;> linarith

variable {D : PointedDiagram} {R : Set D.Surface} {φ : ℂ → D.Surface} {C : Finset ℝ} {j : Fin D.k}

namespace IsSidedFinger

variable (h : IsSidedFinger D R φ C j)

/-- The points off the circles of the diagram of a sided finger. -/
def offFinger : Set D.Surface :=
  univ \ (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower ∪
    circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper)

/-- The diagram of the finger has the two new circles and the old ones. -/
theorem mem_offFinger_iff {x : D.Surface} :
    x ∈ offFinger h ↔ x ∉ circleSet D.lower ∪ circleSet D.upper ∧
      x ∉ φ '' (sphere (-(1 / 2) : ℂ) 1 ∪ sphere (1 / 2) 1) := by
  set P := h.isStraightFinger.isFingerDisc.pairData
  have ha : range P.a = φ '' sphere (-(1 / 2)) 1 := range_discCircle φ _
  have hb : range P.b = φ '' sphere (1 / 2) 1 := range_discCircle φ _
  rw [offFinger, P.circleSet_lower, P.circleSet_upper, ha, hb, image_union]
  simp only [Set.mem_sdiff, mem_univ, true_and, mem_union, not_or]
  tauto

include h in
/-- The cell over an abscissa off the verticals lies in its region. -/
theorem mem_cellRegion_self {z : ℂ} (hre : z.re ∈ Ioo (-(11 / 5) : ℝ) 3)
    (him : z.im ∈ Ioo (-4 : ℝ) 3) (hC : z.re ∉ C) : φ z ∈ cellRegion D φ z.re :=
  h.slab_subset (convex_singleton z.re) (singleton_subset_iff.2 hre)
    (fun _ hc e => hC (mem_singleton_iff.1 e ▸ hc)) rfl ⟨z, ⟨rfl, him⟩, rfl⟩

include h in
/-- A point of the finger chart in the region of an unmarked cell lies over no abscissa beyond
the verticals next to the cell. -/
theorem re_mem_of_mem_cellRegion {c x : ℝ} (hc : c ∈ C) (hxbox : x ∈ Ioo (-(11 / 5) : ℝ) 3)
    (hx : x ∉ C) (hd : Disjoint (cellRegion D φ x) (range D.w)) {z : ℂ}
    (hre : z.re ∈ Ioo (-(11 / 5) : ℝ) 3) (him : z.im ∈ Ioo (-4 : ℝ) 3)
    (hz : φ z ∈ cellRegion D φ x) : (c < x → c < z.re) ∧ (x < c → z.re < c) := by
  have hC : z.re ∉ C := fun e => connectedComponentIn_subset _ _ hz
    (Or.inl ((h.mem_lower z ⟨hre, by linarith [him.1], him.2⟩).2 e))
  have heq : cellRegion D φ z.re = cellRegion D φ x :=
    (connectedComponentIn_eq (h.mem_cellRegion_self hre him hC)).trans
      (connectedComponentIn_eq hz).symm
  refine ⟨fun hcx => ?_, fun hxc => ?_⟩ <;> by_contra hcon <;> rw [not_lt] at hcon
  · exact h.separated z.re hre x hxbox hC hx ⟨c, hc, hcon.lt_of_ne fun e => hC (e ▸ hc), hcx⟩
      (heq ▸ hd) heq
  · exact h.separated x hxbox z.re hre hx hC
      ⟨c, hc, hxc, hcon.lt_of_ne fun e => hC (e.symm ▸ hc)⟩ hd heq.symm

include h in
/-- The part of a region outside a compact piece of the chart is a component once it is
preconnected, misses the new circles, and no point of the piece off them is a limit of it. -/
theorem component_outside {x : ℝ} {K K₀ : Set ℂ} (hK : IsCompact K) (hKbox : K ⊆ sidedBox)
    (hK₀ : IsOpen K₀) (hK₀K : K₀ ⊆ K)
    (hcirc : ∀ z ∈ K, φ z ∈ cellRegion D φ x →
      z ∈ K₀ ∨ z ∈ sphere (-(1 / 2) : ℂ) 1 ∪ sphere (1 / 2) 1)
    (hnew : ∀ z ∈ sphere (-(1 / 2) : ℂ) 1 ∪ sphere (1 / 2) 1, φ z ∈ cellRegion D φ x → z ∈ K)
    (hconn : IsPreconnected (cellRegion D φ x \ φ '' K)) :
    (cellRegion D φ x \ φ '' K) ⊆ offFinger h ∧
      ∀ y ∈ cellRegion D φ x \ φ '' K,
        connectedComponentIn (offFinger h) y = cellRegion D φ x \ φ '' K := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hU₀ : IsOpen (circleSet D.lower ∪ circleSet D.upper)ᶜ :=
    ((isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1).union
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2)).isOpen_compl
  have hsub : cellRegion D φ x \ φ '' K ⊆ offFinger h := fun y ⟨hy, hyK⟩ => by
    refine h.mem_offFinger_iff.2 ⟨connectedComponentIn_subset _ _ hy, ?_⟩
    rintro ⟨z, hz, rfl⟩
    exact hyK (mem_image_of_mem φ (hnew z hz hy))
  refine ⟨hsub, fun y hy => connectedComponentIn_eq_of_clopen hconn ?_ hsub ?_ hy⟩
  · exact hU₀.connectedComponentIn.sdiff
      ((hK.image_of_continuousOn (h.isDisc.contMDiffOn.continuousOn.mono hKbox)).isClosed)
  · rintro y' ⟨hy', hoff⟩
    obtain ⟨hoff₀, hoff₁⟩ := h.mem_offFinger_iff.1 hoff
    have hR : y' ∈ cellRegion D φ x := by
      obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 hy' _ hU₀.connectedComponentIn
        (mem_connectedComponentIn hoff₀)
      show y' ∈ connectedComponentIn _ (φ x)
      rw [connectedComponentIn_eq hv'.1, ← connectedComponentIn_eq hv]
      exact mem_connectedComponentIn hoff₀
    refine ⟨hR, ?_⟩
    rintro ⟨z, hz, rfl⟩
    rcases hcirc z hz hR with h' | h'
    · obtain ⟨v, ⟨u, hu, rfl⟩, hv⟩ := mem_closure_iff.1 hy' _
        (h.isDisc.isOpen_image hK₀ (hK₀K.trans hKbox)) (mem_image_of_mem φ h')
      exact hv.2 (mem_image_of_mem φ (hK₀K hu))
    · exact hoff₁ (mem_image_of_mem φ h')

include h in
/-- What a cell has above and to the side of the finger is the region left by taking away the
strip up to the upper arc. -/
theorem diff_upToArc {c c' x : ℝ} (hc : c ∈ C) (hc' : c' ∈ C) :
    cellRegion D φ x \ φ '' {z | z ∈ Icc c c' ×ℂ Icc (-4 : ℝ) 1 ∧ z.im ≤ arcHeight z.re} =
      cellRegion D φ x \
        φ '' {z | z ∈ Ioo c c' ×ℂ Ioo (-4 : ℝ) 3 ∧ z.im ≤ arcHeight z.re} := by
  have hc0 := h.lt c hc
  have hc2 := h.lt_three_halves c' hc'
  ext y
  refine and_congr_right fun hy => not_congr ⟨?_, ?_⟩
  · rintro ⟨z, ⟨hz, hle⟩, rfl⟩
    refine h.image_inter_region_subset (K := {z | z ∈ Icc c c' ×ℂ Icc (-4 : ℝ) 1 ∧
      z.im ≤ arcHeight z.re}) (fun w hw => ⟨⟨by linarith [hw.1.1.1], by linarith [hw.1.1.2]⟩,
        by linarith [hw.1.2.1], by linarith [hw.1.2.2]⟩) (fun w hw => ?_) ⟨⟨z, ⟨hz, hle⟩, rfl⟩, hy⟩
    rcases hw.1.1.1.eq_or_lt with e | e
    · exact Or.inr (Or.inl (e ▸ hc))
    rcases hw.1.1.2.eq_or_lt with e' | e'
    · exact Or.inr (Or.inl (e'.symm ▸ hc'))
    rcases hw.1.2.1.eq_or_lt with e'' | e''
    · exact Or.inr (Or.inr ⟨⟨c, hc⟩, e''.symm⟩)
    · exact Or.inl ⟨⟨⟨e, e'⟩, e'', by linarith [hw.1.2.2]⟩, hw.2⟩
  · rintro ⟨z, ⟨hz, hle⟩, rfl⟩
    exact ⟨z, ⟨⟨Ioo_subset_Icc_self hz.1, hz.2.1.le, hle.trans (arcHeight_le_one _)⟩, hle⟩, rfl⟩

include h in
/-- On a middle cell the new circles are the two arcs between the verticals. -/
theorem mem_middle_of_sphere {c c' x : ℝ} (hc : c ∈ C) (hc' : c' ∈ C) (hx : x ∈ Ioo c c')
    (hxC : x ∉ C) {z : ℂ} (hz : z ∈ sphere (-(1 / 2) : ℂ) 1 ∪ sphere (1 / 2) 1)
    (hR : φ z ∈ cellRegion D φ x) :
    z.re ∈ Ioo c c' ∧ z.im ∈ Icc (-1 : ℝ) 1 ∧ |z.im| = arcHeight z.re := by
  have hc0 := h.lt c hc
  have hc2 := h.lt_three_halves c' hc'
  have hbd : z.re ∈ Icc (-(3 / 2) : ℝ) (3 / 2) ∧ z.im ∈ Icc (-1 : ℝ) 1 ∧
      (z ∈ sphere (-(1 / 2) : ℂ) 1 → z.re ≤ 1 / 2) := by
    simp only [mem_union, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_neg,
      mem_balls_real.2.2] at hz ⊢
    rcases hz with hz | hz <;>
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, fun _ => by nlinarith⟩
  have hd := (h.square x hxC ⟨c, hc, hx.1⟩ ⟨c', hc', hx.2⟩).1
  have hbox : x ∈ Ioo (-(11 / 5) : ℝ) 3 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hre : z.re ∈ Ioo (-(11 / 5) : ℝ) 3 :=
    ⟨by linarith [hbd.1.1], by linarith [hbd.1.2]⟩
  have him : z.im ∈ Ioo (-4 : ℝ) 3 := ⟨by linarith [hbd.2.1.1], by linarith [hbd.2.1.2]⟩
  have h1 := (h.re_mem_of_mem_cellRegion hc hbox hxC hd hre him hR).1 hx.1
  have h2 := (h.re_mem_of_mem_cellRegion hc' hbox hxC hd hre him hR).2 hx.2
  refine ⟨⟨h1, h2⟩, hbd.2.1, (mem_sphere_half_iff_arcHeight ⟨by linarith, by linarith⟩).1 ?_⟩
  exact hz.resolve_left fun hl => by linarith [hbd.2.2 hl]

include h in
/-- **The part of a middle cell above the finger is a region.** -/
theorem component_above {c c' x : ℝ} (hc : c ∈ C) (hc' : c' ∈ C) (hx : x ∈ Ioo c c')
    (hgap : ∀ y ∈ C, y ∉ Ioo c c') :
    (cellRegion D φ x \ φ '' {z | z ∈ Ioo c c' ×ℂ Ioo (-4 : ℝ) 3 ∧ z.im ≤ arcHeight z.re}) ⊆
        offFinger h ∧
      ∀ y ∈ cellRegion D φ x \
          φ '' {z | z ∈ Ioo c c' ×ℂ Ioo (-4 : ℝ) 3 ∧ z.im ≤ arcHeight z.re},
        connectedComponentIn (offFinger h) y = cellRegion D φ x \
          φ '' {z | z ∈ Ioo c c' ×ℂ Ioo (-4 : ℝ) 3 ∧ z.im ≤ arcHeight z.re} := by
  have hc0 := h.lt c hc
  have hc2 := h.lt_three_halves c' hc'
  have hxC : x ∉ C := fun e => hgap x e hx
  obtain ⟨e⟩ := h.nonempty_homeomorph_above hc hc' hx hgap
  have : PreconnectedSpace (cellRegion D φ x) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
  rw [← h.diff_upToArc hc hc'] at e ⊢
  refine h.component_outside (K₀ := {z | z ∈ Ioo c c' ×ℂ Ioo (-4 : ℝ) 1 ∧ z.im < arcHeight z.re})
    ?_ (fun z hz => ⟨⟨by linarith [hz.1.1.1], by linarith [hz.1.1.2]⟩, by linarith [hz.1.2.1],
      by linarith [hz.1.2.2]⟩) ?_
    (fun z hz => ⟨⟨Ioo_subset_Icc_self hz.1.1, Ioo_subset_Icc_self hz.1.2⟩, hz.2.le⟩) ?_ ?_ ?_
  · exact (isCompact_Icc.reProdIm isCompact_Icc).inter_right (isClosed_le Complex.continuous_im
      (continuous_arcHeight.comp Complex.continuous_re))
  · exact (isOpen_Ioo.reProdIm isOpen_Ioo).inter (isOpen_lt Complex.continuous_im
      (continuous_arcHeight.comp Complex.continuous_re))
  · intro z hz hR
    have hoff := connectedComponentIn_subset _ _ hR
    have hbox : z ∈ sidedBox :=
      ⟨⟨by linarith [hz.1.1.1], by linarith [hz.1.1.2]⟩, by linarith [hz.1.2.1],
        by linarith [hz.1.2.2]⟩
    have hre : z.re ∈ Ioo c c' :=
      ⟨hz.1.1.1.lt_of_ne fun e => hoff (Or.inl ((h.mem_lower z hbox).2 (e ▸ hc))),
        hz.1.1.2.lt_of_ne fun e => hoff (Or.inl ((h.mem_lower z hbox).2 (e.symm ▸ hc')))⟩
    have him : -4 < z.im :=
      hz.1.2.1.lt_of_ne fun e => hoff (Or.inr (h.line ⟨c, hc⟩ z hbox e.symm))
    rcases hz.2.eq_or_lt with e | e
    · refine Or.inr (Or.inr ((mem_sphere_half_iff_arcHeight
        ⟨by linarith [hre.1], by linarith [hre.2]⟩).2 ?_))
      rw [e, abs_of_nonneg (show 0 ≤ arcHeight z.re from Real.sqrt_nonneg _)]
    · exact Or.inl ⟨⟨hre, him, e.trans_le (arcHeight_le_one _)⟩, e⟩
  · intro z hz hR
    obtain ⟨hre, him, habs⟩ := h.mem_middle_of_sphere hc hc' hx hxC hz hR
    exact ⟨⟨Ioo_subset_Icc_self hre, by linarith [him.1], him.2⟩, (le_abs_self _).trans_eq habs⟩
  · have := e.surjective.denseRange.preconnectedSpace e.continuous
    exact isPreconnected_iff_preconnectedSpace.2 this

include h in
/-- **The part of a middle cell below the finger is a region.** -/
theorem component_below {c c' : ℝ} (hc : c ∈ C) (hc' : c' ∈ C)
    (hgap : ∀ y ∈ C, y ∉ Ioo c c') {z : ℂ} (hz : z ∈ belowCell c c') :
    connectedComponentIn (offFinger h) (φ z) = φ '' belowCell c c' := by
  have hc0 := h.lt c hc
  have hc2 := h.lt_three_halves c' hc'
  obtain ⟨ho, hp, -⟩ := belowCell_spec (hz.1.1.trans hz.1.2)
  have hsub : belowCell c c' ⊆ sidedBox := fun w hw =>
    ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, by linarith [hw.2.1],
      by linarith [hw.2.2, show 0 ≤ arcHeight w.re from Real.sqrt_nonneg _]⟩
  set K : Set ℂ := Icc c c' ×ℂ Icc (-4 : ℝ) 0 ∩ {w | w.im ≤ -arcHeight w.re}
  have hKbox : K ⊆ sidedBox := fun w hw =>
    ⟨⟨by linarith [hw.1.1.1], by linarith [hw.1.1.2]⟩, by linarith [hw.1.2.1],
      by linarith [hw.1.2.2]⟩
  have hK : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).inter_right
    (isClosed_le Complex.continuous_im (continuous_arcHeight.comp Complex.continuous_re).neg)
  have hcont := h.isDisc.contMDiffOn.continuousOn
  refine connectedComponentIn_eq_of_clopen (hp.image φ (hcont.mono hsub))
    (h.isDisc.isOpen_image ho hsub) ?_ ?_ (mem_image_of_mem φ hz)
  · rintro _ ⟨w, hw, rfl⟩
    refine h.mem_offFinger_iff.2 ⟨fun h' => h'.elim
      (fun hl => hgap _ ((h.mem_lower w (hsub hw)).1 hl) hw.1)
      fun hu => by linarith [h.mem_upper w (hsub hw) hu, hw.2.1], ?_⟩
    rintro ⟨u, hu, he⟩
    have hu2 : u ∈ sidedBox := by
      refine fingerBox_subset (h.isStraightFinger.isFingerDisc.subset ?_)
      exact hu.elim (fun h' => (ball_half_subset (c := -(1 / 2)) (by simp)).2.1 h')
        fun h' => (ball_half_subset (c := 1 / 2) (by simp)).2.1 h'
    obtain rfl := h.isDisc.injOn hu2 (hsub hw) he
    rcases hu with hu | hu
    · rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by norm_num, mem_balls_real.2.2] at hu
      nlinarith [hw.1.1]
    · have := (mem_sphere_half_iff_arcHeight ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩).1 hu
      have h0 : 0 ≤ arcHeight u.re := Real.sqrt_nonneg _
      rw [abs_of_nonpos (show u.im ≤ 0 by linarith [hw.2.2])] at this
      linarith [hw.2.2]
  · rintro y ⟨hy, hoff⟩
    obtain ⟨hoff₀, hoff₁⟩ := h.mem_offFinger_iff.1 hoff
    obtain ⟨w, hw, rfl⟩ : y ∈ φ '' K := closure_minimal
      (image_mono (show belowCell c c' ⊆ K from fun w hw => ⟨⟨Ioo_subset_Icc_self hw.1, hw.2.1.le,
        by linarith [hw.2.2, show 0 ≤ arcHeight w.re from Real.sqrt_nonneg _]⟩, hw.2.2.le⟩))
      (hK.image_of_continuousOn (hcont.mono hKbox)).isClosed hy
    have hre : w.re ∈ Ioo c c' :=
      ⟨hw.1.1.1.lt_of_ne fun e => hoff₀ (Or.inl ((h.mem_lower w (hKbox hw)).2 (e ▸ hc))),
        hw.1.1.2.lt_of_ne fun e => hoff₀ (Or.inl ((h.mem_lower w (hKbox hw)).2 (e.symm ▸ hc')))⟩
    refine mem_image_of_mem φ ⟨hre, hw.1.2.1.lt_of_ne fun e =>
      hoff₀ (Or.inr (h.line ⟨c, hc⟩ w (hKbox hw) e.symm)), hw.2.lt_of_ne fun e => ?_⟩
    refine hoff₁ (mem_image_of_mem φ (Or.inr ((mem_sphere_half_iff_arcHeight
      ⟨by linarith [hre.1], by linarith [hre.2]⟩).2 ?_)))
    have h0 : 0 ≤ arcHeight w.re := Real.sqrt_nonneg _
    rw [abs_of_nonpos (show w.im ≤ 0 by linarith), e, neg_neg]

omit h in
/-- A point of a middle cell off the new circles is above the finger, in its band or below. -/
theorem region_cases_middle {c c' x : ℝ} {y : D.Surface} (hy : y ∈ cellRegion D φ x) :
    y ∈ cellRegion D φ x \
        φ '' {z | z ∈ Ioo c c' ×ℂ Ioo (-4 : ℝ) 3 ∧ z.im ≤ arcHeight z.re} ∨
      y ∈ φ '' belowCell c c' ∨
        ∃ z : ℂ, y = φ z ∧ z.re ∈ Ioo c c' ∧ |z.im| ≤ arcHeight z.re := by
  by_cases hm : y ∈ φ '' {z | z ∈ Ioo c c' ×ℂ Ioo (-4 : ℝ) 3 ∧ z.im ≤ arcHeight z.re}
  · obtain ⟨z, hz, rfl⟩ := hm
    rcases lt_or_ge z.im (-arcHeight z.re) with h' | h'
    · exact Or.inr (Or.inl (mem_image_of_mem φ ⟨hz.1.1, hz.1.2.1, h'⟩))
    · exact Or.inr (Or.inr ⟨z, rfl, hz.1.1, abs_le.2 ⟨h', hz.2⟩⟩)
  · exact Or.inl ⟨hy, hm⟩

include h in
/-- **The part of the last cell beyond the finger is a region**, if the cell has no basepoint. -/
theorem component_beyond {c x : ℝ} (hc : c ∈ C) (hmax : ∀ y ∈ C, y ≤ c) (hx : x ∈ Ioo c 3)
    (hd : Disjoint (cellRegion D φ x) (range D.w)) :
    (cellRegion D φ x \ φ '' (Ioo c 3 ×ℂ Ioo (-4 : ℝ) 3 ∩ closedBall (1 / 2) 1)) ⊆ offFinger h ∧
      ∀ y ∈ cellRegion D φ x \ φ '' (Ioo c 3 ×ℂ Ioo (-4 : ℝ) 3 ∩ closedBall (1 / 2) 1),
        connectedComponentIn (offFinger h) y = cellRegion D φ x \
          φ '' (Ioo c 3 ×ℂ Ioo (-4 : ℝ) 3 ∩ closedBall (1 / 2) 1) := by
  have hc0 := h.lt c hc
  have hxC : x ∉ C := fun e => (hmax x e).not_gt hx.1
  obtain ⟨e⟩ := h.nonempty_homeomorph_beyond hc hmax hx
  have : PreconnectedSpace (cellRegion D φ x) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
  set K : Set ℂ := closedBall (1 / 2) 1 ∩ {z | c ≤ z.re}
  have hbd : ∀ z ∈ closedBall (1 / 2 : ℂ) 1, z.re ∈ Icc (-(1 / 2) : ℝ) (3 / 2) ∧
      z.im ∈ Icc (-1 : ℝ) 1 := fun z hz => by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, mem_balls_real.2.1] at hz
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  have hKbox : K ⊆ sidedBox := fun z hz =>
    ⟨⟨by linarith [(hbd z hz.1).1.1], by linarith [(hbd z hz.1).1.2]⟩,
      by linarith [(hbd z hz.1).2.1], by linarith [(hbd z hz.1).2.2]⟩
  have hdiff : cellRegion D φ x \ φ '' (Ioo c 3 ×ℂ Ioo (-4 : ℝ) 3 ∩ closedBall (1 / 2) 1) =
      cellRegion D φ x \ φ '' K := by
    ext y
    refine and_congr_right fun hy => not_congr ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, ⟨hz.2, hz.1.1.1.le⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z, ⟨⟨⟨?_, (hKbox hz).1.2⟩, by linarith [(hbd z hz.1).2.1], (hKbox hz).2.2⟩, hz.1⟩,
        rfl⟩
      exact hz.2.lt_of_ne fun e =>
        connectedComponentIn_subset _ _ hy (Or.inl ((h.mem_lower z (hKbox hz)).2 (e ▸ hc)))
  rw [hdiff] at e ⊢
  refine h.component_outside (K₀ := ball (1 / 2) 1 ∩ {z | c < z.re})
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_re))
    hKbox (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re))
    (fun z hz => ⟨ball_subset_closedBall hz.1, show c ≤ z.re from le_of_lt hz.2⟩) ?_ ?_ ?_
  · intro z hz hR
    rcases (mem_closedBall.1 hz.1).eq_or_lt with e | e
    · exact Or.inr (Or.inr e)
    · refine Or.inl ⟨e, show c < z.re from lt_of_le_of_ne hz.2 fun e' => ?_⟩
      exact connectedComponentIn_subset _ _ hR (Or.inl ((h.mem_lower z (hKbox hz)).2 (e' ▸ hc)))
  · intro z hz hR
    have hb : z ∈ closedBall (-(1 / 2) : ℂ) 1 ∪ closedBall (1 / 2) 1 :=
      hz.imp (fun h' => sphere_subset_closedBall h') fun h' => sphere_subset_closedBall h'
    have hr : z.re ∈ Icc (-(3 / 2) : ℝ) (3 / 2) ∧ z.im ∈ Icc (-1 : ℝ) 1 ∧
        (z ∈ closedBall (-(1 / 2) : ℂ) 1 → z.re ≤ 1 / 2) := by
      simp only [mem_union, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_neg,
        mem_balls_real.2.1] at hb ⊢
      rcases hb with hb | hb <;>
        exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, fun _ => by nlinarith⟩
    have h1 := (h.re_mem_of_mem_cellRegion hc ⟨by linarith [hx.1], hx.2⟩ hxC hd
      ⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩
      ⟨by linarith [hr.2.1.1], by linarith [hr.2.1.2]⟩ hR).1 hx.1
    refine ⟨sphere_subset_closedBall (hz.resolve_left fun hl => ?_), h1.le⟩
    linarith [hr.2.2 (sphere_subset_closedBall hl)]
  · have := e.surjective.denseRange.preconnectedSpace e.continuous
    exact isPreconnected_iff_preconnectedSpace.2 this

end IsSidedFinger

end FloerAnalysis.BP

end
