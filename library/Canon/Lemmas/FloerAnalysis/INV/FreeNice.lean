/-
The pair of circles in a disc without circles keeps a diagram nice.
-/
import Canon.Lemmas.FloerAnalysis.BP.CrossingSigns
import Canon.Lemmas.FloerAnalysis.BP.FingerDisc
import Canon.Lemmas.FloerAnalysis.BP.FingerPlaneArcs
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.INV.NiceStabilisation
import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum
import Canon.Lemmas.FloerAnalysis.NICE.CellsDomain

/-!
# Free pairs in a region with a basepoint

Two circles in a disc off all circles that lies in the region of a basepoint cut it into two
bigons, the lens with the new basepoint and the rest, which keeps the old one.  So a nice diagram
stays nice, and the bigons have Euler measure one half.

## Main results

* `FloerAnalysis.INV.isPolygonRegion_halfMoon`, `FloerAnalysis.INV.isPolygonRegion_fingerTip`.
* `FloerAnalysis.INV.isNiceDiagram_freePair`, `FloerAnalysis.INV.eulerMeasure_fingerTip`.
-/

open Set Function Metric Topology Filter Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

open BP (IsFingerDisc halfMoon fingerTip lensSet crossPoint discCircle)

variable {D : PointedDiagram} {Z : Set D.Surface} {φ : ℂ → D.Surface} {O : Set ℂ}

/-- The function of the plane that vanishes on the circle of radius one about `c`, negative
inside. -/
def roundSide (c : ℂ) (z : ℂ) : ℝ :=
  ‖z - c‖ ^ 2 - 1

/-- The signs of the round side functions describe the balls and spheres. -/
theorem roundSide_iff {c z : ℂ} :
    (z ∈ ball c 1 ↔ roundSide c z < 0) ∧ (z ∈ closedBall c 1 ↔ roundSide c z ≤ 0) ∧
      (z ∈ sphere c 1 ↔ roundSide c z = 0) := by
  simp only [mem_ball_iff_norm, mem_closedBall_iff_norm, mem_sphere_iff_norm, roundSide, sub_neg,
    sub_nonpos, sub_eq_zero, sq_lt_one_iff₀ (norm_nonneg _), sq_le_one_iff₀ (norm_nonneg _),
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, and_self]

/-- The point has the signs of the quarter `j` for the two round circles. -/
def HasQuarterSigns (j : ZMod 4) (z : ℂ) : Prop :=
  0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * roundSide (1 / 2) z ∧
    0 < (-1 : ℝ) ^ (j.val / 2) * roundSide (-(1 / 2)) z

/-- The half moon and the tip by signs. -/
theorem piece_signs :
    (∀ z, z ∈ halfMoon ↔ HasQuarterSigns 3 z) ∧ ∀ z, z ∈ fingerTip ↔ HasQuarterSigns 1 z := by
  constructor <;> intro z <;>
    simp only [halfMoon, fingerTip, Set.mem_sdiff, roundSide_iff, HasQuarterSigns,
      show (3 : ZMod 4).val = 3 from rfl, show (1 : ZMod 4).val = 1 from rfl, not_le] <;>
    norm_num [and_comm]

/-- No point has the signs of two quarters. -/
theorem quarterSigns_unique {j j' : ZMod 4} {z : ℂ} (h : HasQuarterSigns j z)
    (h' : HasQuarterSigns j' z) : j = j' := by
  fin_cases j <;> fin_cases j' <;> first
    | rfl
    | (exfalso; simp [HasQuarterSigns, ZMod.val] at h h'; linarith [h.1, h.2, h'.1, h'.2])

/-- At each common point all four pairs of signs occur arbitrarily near it. -/
theorem frequently_quarterSigns {z₀ : ℂ} (hz₀ : z₀ = crossPoint ∨ z₀ = -crossPoint) (j : ZMod 4) :
    ∃ᶠ z in 𝓝 z₀, HasQuarterSigns j z := by
  set ε : ℝ := if z₀ = crossPoint then 1 else -1 with hε
  have hz : z₀.re = 0 ∧ z₀.im = ε * (√3 / 2) := by
    rcases hz₀ with rfl | rfl
    · simp [hε, crossPoint]
    · rw [hε, if_neg BP.sphere_inter_sphere.2.symm]
      simp [crossPoint]
  have hε2 : ε * ε = 1 := by by_cases h : z₀ = crossPoint <;> simp [hε, h]
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h32 : (1 : ℝ) < √3 := by nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  -- the directions of the four quarters
  set d : ℂ := ![⟨0, ε⟩, ⟨1, 0⟩, ⟨0, -ε⟩, ⟨-1, 0⟩] j with hd
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, HasQuarterSigns j (z₀ + t • d) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    simp only [HasQuarterSigns, roundSide, Complex.sq_norm, Complex.normSq_apply]
    have hεt : ε * t * (ε * t) = t * t := by linear_combination (t * t) * hε2
    fin_cases j <;> simp [hd, hz, ZMod.val] <;> norm_num <;>
      (try constructor) <;>
        nlinarith [ht.1, ht.2, hεt, mul_pos ht.1 (sub_pos.2 h32), mul_pos ht.1 ht.1]
  have hlim : Tendsto (fun t : ℝ => z₀ + t • d) (𝓝[>] 0) (𝓝 z₀) := by
    have : Tendsto (fun t : ℝ => z₀ + t • d) (𝓝 0) (𝓝 (z₀ + (0 : ℝ) • d)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    simpa using this.mono_left nhdsWithin_le_nhds
  exact hlim.frequently hev.frequently

section Free

variable (h : IsFingerDisc D Z φ O)
  (hfree : Disjoint (φ '' closedBall (0 : ℂ) 2) (circleSet D.lower))

include h hfree in
/-- The disc lies off the circles. -/
theorem disc_subset_off :
    φ '' closedBall (0 : ℂ) 2 ⊆ univ \ (circleSet D.lower ∪ circleSet D.upper) :=
  fun _ hx => ⟨mem_univ _, fun h' => h'.elim (Set.disjoint_left.1 hfree hx) fun hu =>
    Set.disjoint_left.1 h.avoids hx (Or.inl (Or.inl hu))⟩

/-- The circles of the pair, in the plane. -/
theorem sphere_subset {z : ℂ} (hz : z ∈ sphere (-(1 / 2) : ℂ) 1 ∪ sphere (1 / 2) 1) :
    z ∈ closedBall (0 : ℂ) 2 :=
  hz.elim (fun h => (BP.ball_half_subset (c := -(1 / 2)) (by simp)).2.1 h)
    fun h => (BP.ball_half_subset (c := 1 / 2) (by simp)).2.1 h

/-- The circles of the stabilised diagram. -/
theorem circleSet_stabilised :
    circleSet h.stabilised.lower = φ '' sphere (-(1 / 2)) 1 ∪ circleSet D.lower ∧
      circleSet h.stabilised.upper = φ '' sphere (1 / 2) 1 ∪ circleSet D.upper := by
  constructor <;> rw [circleSet, circleSet, ← BP.range_discCircle] <;> ext x <;>
    simp [Fin.exists_fin_succ, IsFingerDisc.pairData]

include h hfree in
/-- The points of the disc off the circles of the stabilised diagram. -/
theorem off_stabilised_iff {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 2) :
    φ z ∈ univ \ (circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper) ↔
      z ∉ sphere (-(1 / 2) : ℂ) 1 ∪ sphere (1 / 2) 1 := by
  obtain ⟨h1, h2⟩ := circleSet_stabilised h
  rw [h1, h2]
  refine ⟨fun hx hz' => hx.2 (hz'.imp (fun h' => Or.inl (mem_image_of_mem φ h'))
    fun h' => Or.inl (mem_image_of_mem φ h')), fun hz' => ⟨mem_univ _, ?_⟩⟩
  have hoff := (disc_subset_off h hfree (mem_image_of_mem φ hz)).2
  rintro ((⟨v, hv, he⟩ | hx) | ⟨v, hv, he⟩ | hx)
  · exact hz' (Or.inl (h.isDisc.injOn (h.subset (sphere_subset (Or.inl hv))) (h.subset hz) he ▸ hv))
  · exact hoff (Or.inl hx)
  · exact hz' (Or.inr (h.isDisc.injOn (h.subset (sphere_subset (Or.inr hv))) (h.subset hz) he ▸ hv))
  · exact hoff (Or.inr hx)

include h hfree in
/-- An open piece of the plane bounded by the two circles is a region. -/
theorem component_piece {S K : Set ℂ} (hS : IsOpen S) (hSc : IsPreconnected S)
    (hK : IsCompact K) (hSK : S ⊆ K) (hK2 : K ⊆ closedBall 0 2)
    (hKS : K ⊆ S ∪ (sphere (-(1 / 2)) 1 ∪ sphere (1 / 2) 1))
    (hoff : Disjoint S (sphere (-(1 / 2)) 1 ∪ sphere (1 / 2) 1)) {z : ℂ} (hz : z ∈ S) :
    connectedComponentIn (univ \ (circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper))
      (φ z) = φ '' S := by
  set U := univ \ (circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper)
  have hcont : ContinuousOn φ K := h.isDisc.contMDiffOn.continuousOn.mono (hK2.trans h.subset)
  have hsub : φ '' S ⊆ U := by
    rintro _ ⟨v, hv, rfl⟩
    exact (off_stabilised_iff h hfree (hK2 (hSK hv))).2 (Set.disjoint_left.1 hoff hv)
  refine subset_antisymm ?_ ((hSc.image φ (hcont.mono hSK)).subset_connectedComponentIn
    (mem_image_of_mem φ hz) hsub)
  have hzU : φ z ∈ U := hsub (mem_image_of_mem φ hz)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (u := φ '' S) (v := (φ '' K)ᶜ) (h.isDisc.isOpen_image hS ((hSK.trans hK2).trans h.subset))
    (hK.image_of_continuousOn hcont).isClosed.isOpen_compl
    (Set.disjoint_left.2 fun x hx hx' => hx' (image_mono hSK hx)) (fun x hx => ?_)
    ⟨φ z, mem_connectedComponentIn hzU, mem_image_of_mem φ hz⟩
  by_cases hxK : x ∈ φ '' K
  · obtain ⟨v, hv, rfl⟩ := hxK
    exact Or.inl (mem_image_of_mem φ ((hKS hv).resolve_right
      ((off_stabilised_iff h hfree (hK2 hv)).1 (connectedComponentIn_subset _ _ hx))))
  · exact Or.inr hxK

include h hfree in
/-- At the new crossings there are charts with the quarters of given signs. -/
theorem exists_chart_cross {z₀ : ℂ} (hz₀ : z₀ = crossPoint ∨ z₀ = -crossPoint) :
    ∃ c, IsCrossingChart univ (circleSet h.stabilised.lower) (circleSet h.stabilised.upper)
        (φ z₀) c ∧
      ∀ j, ∀ x ∈ cornerSet c j, ∃ v ∈ closedBall (0 : ℂ) 2, x = φ v ∧ HasQuarterSigns j v := by
  have hmem : z₀ ∈ sphere (-(1 / 2) : ℂ) 1 ∩ sphere (1 / 2) 1 := by
    rw [BP.sphere_inter_sphere.1]; exact hz₀
  have hball : z₀ ∈ ball (0 : ℂ) 2 := by
    have : ‖z₀‖ = ‖crossPoint‖ := by rcases hz₀ with rfl | rfl <;> simp
    rw [mem_ball_zero_iff, this, ← sq_lt_sq₀ (norm_nonneg _) zero_le_two, Complex.sq_norm,
      Complex.normSq_apply, ← sq, ← sq, BP.crossPoint_im_sq]
    norm_num [crossPoint]
  obtain ⟨h1, h2⟩ := circleSet_stabilised h
  have hinj : InjOn φ (ball 0 2) := h.isDisc.injOn.mono (ball_subset_closedBall.trans h.subset)
  have : Nonempty ℂ := ⟨0⟩
  set g : D.Surface → ℂ := invFunOn φ (ball 0 2)
  have hg : ∀ v ∈ ball (0 : ℂ) 2, g (φ v) = v := fun v hv => hinj.leftInvOn_invFunOn hv
  have hU : IsOpen (φ '' ball 0 2) :=
    h.isDisc.isOpen_image isOpen_ball (ball_subset_closedBall.trans h.subset)
  have hgc : ContinuousOn g (φ '' ball 0 2) := by
    rw [continuousOn_open_iff hU]
    intro T hT
    have : φ '' ball 0 2 ∩ g ⁻¹' T = φ '' (ball 0 2 ∩ T) := by
      ext x
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hx⟩
        exact ⟨v, ⟨hv, by simpa [hg v hv] using hx⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hvT⟩, rfl⟩
        exact ⟨mem_image_of_mem φ hv, by simpa [hg v hv] using hvT⟩
    rw [this]
    exact h.isDisc.isOpen_image (isOpen_ball.inter hT)
      (inter_subset_left.trans (ball_subset_closedBall.trans h.subset))
  have hside : ∀ c, ContinuousOn (fun x => roundSide c (g x)) (φ '' ball 0 2) := fun c =>
    (show Continuous (roundSide c) by unfold roundSide; fun_prop).comp_continuousOn hgc
  have hzero : ∀ x ∈ φ '' ball 0 2,
      (x ∈ circleSet h.stabilised.lower ↔ roundSide (-(1 / 2)) (g x) = 0) ∧
        (x ∈ circleSet h.stabilised.upper ↔ roundSide (1 / 2) (g x) = 0) := by
    rintro _ ⟨v, hv, rfl⟩
    have hoff := (disc_subset_off h hfree (mem_image_of_mem φ (ball_subset_closedBall hv))).2
    rw [h1, h2, hg v hv, ← (roundSide_iff).2.2, ← (roundSide_iff).2.2]
    have key : ∀ c : ℂ, ‖c‖ = 1 / 2 → (φ v ∈ φ '' sphere c 1 ↔ v ∈ sphere c 1) := fun c hc =>
      ⟨fun ⟨u, hu, he⟩ => h.isDisc.injOn (h.subset ((BP.ball_half_subset hc).2.1 hu))
        (h.subset (ball_subset_closedBall hv)) he ▸ hu, mem_image_of_mem φ⟩
    rw [mem_union, mem_union, key _ (by simp), key _ (by simp)]
    exact ⟨or_iff_left fun h' => hoff (Or.inl h'), or_iff_left fun h' => hoff (Or.inr h')⟩
  have hp : φ z₀ ∈ circleSet h.stabilised.lower ∩ circleSet h.stabilised.upper := by
    rw [h1, h2]
    exact ⟨Or.inl (mem_image_of_mem φ hmem.1), Or.inl (mem_image_of_mem φ hmem.2)⟩
  have hnear : ∀ j : ZMod 4, ∃ᶠ x in 𝓝 (φ z₀),
      0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * roundSide (1 / 2) (g x) ∧
        0 < (-1 : ℝ) ^ (j.val / 2) * roundSide (-(1 / 2)) (g x) := fun j => by
    have hφc : ContinuousAt φ z₀ := h.isDisc.contMDiffOn.continuousOn.continuousAt
      (h.isDisc.isOpen.mem_nhds (h.subset (ball_subset_closedBall hball)))
    refine hφc.tendsto.frequently (((frequently_quarterSigns hz₀ j).and_eventually
      (isOpen_ball.mem_nhds hball)).mono fun v hv => ?_)
    rw [hg v hv.2]
    exact hv.1
  obtain ⟨c, hc, hsub⟩ := BP.exists_chart_of_signs h.stabilised hp
    (hU.mem_nhds (mem_image_of_mem φ hball)) (hside _) (hside _) (fun x hx => (hzero x hx).1)
    (fun x hx => (hzero x hx).2) hnear
  refine ⟨c, hc, fun j x hx => ?_⟩
  obtain ⟨⟨v, hv, rfl⟩, hb, ha⟩ := hsub j hx
  simp only [hg v hv] at ha hb
  exact ⟨v, ball_subset_closedBall hv, rfl, hb, ha⟩

include h hfree in
/-- **The pieces are bigons.** -/
theorem isPolygonRegion_piece {S : Set ℂ} {E : ℂ → ℂ} (hEc : ContinuousOn E (closedBall 0 1))
    (hEi : InjOn E (closedBall 0 1)) (hop : E '' ball 0 1 = S) (hS : IsOpen S)
    (hK2 : E '' closedBall 0 1 ⊆ closedBall 0 2)
    (hKS : E '' closedBall 0 1 ⊆ S ∪ (sphere (-(1 / 2)) 1 ∪ sphere (1 / 2) 1))
    (j₀ : ZMod 4) (hj₀ : ∀ z, z ∈ S ↔ HasQuarterSigns j₀ z) :
    (∀ z ∈ S, connectedComponentIn
        (univ \ (circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper)) (φ z) = φ '' S) ∧
      IsPolygonRegion univ (circleSet h.stabilised.lower) (circleSet h.stabilised.upper) 2
        (φ '' S) := by
  classical
  have hSK : S ⊆ E '' closedBall 0 1 := hop ▸ image_mono ball_subset_closedBall
  have hoff : Disjoint S (sphere (-(1 / 2) : ℂ) 1 ∪ sphere (1 / 2) 1) := by
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨hb, ha⟩ := (hj₀ z).1 hz
    rcases hz' with h' | h' <;> rw [roundSide_iff.2.2] at h'
    · rw [h', mul_zero] at ha
      exact lt_irrefl _ ha
    · rw [h', mul_zero] at hb
      exact lt_irrefl _ hb
  have hcomp := fun z hz => component_piece h hfree hS
    (hop ▸ (convex_ball (0 : ℂ) 1).isPreconnected.image E (hEc.mono ball_subset_closedBall))
    ((isCompact_closedBall _ _).image_of_continuousOn hEc) hSK hK2 hKS hoff (z := z) hz
  refine ⟨hcomp, ?_⟩
  have hz₁ : E 0 ∈ S := hop ▸ mem_image_of_mem E (mem_ball_self one_pos)
  set R := φ '' S
  have hRy : ∃ y ∈ univ \ (circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper),
      R = connectedComponentIn
        (univ \ (circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper)) y :=
    ⟨φ (E 0), (off_stabilised_iff h hfree (hK2 (hSK hz₁))).2 (Set.disjoint_left.1 hoff hz₁),
      (hcomp _ hz₁).symm⟩
  set F : closedBall (0 : ℂ) 1 → D.Surface := fun z => φ (E z)
  have hF : IsClosedEmbedding F := by
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    refine Continuous.isClosedEmbedding ?_ fun a b he => Subtype.ext (hEi a.2 b.2
      (h.isDisc.injOn (h.subset (hK2 (mem_image_of_mem E a.2)))
        (h.subset (hK2 (mem_image_of_mem E b.2))) he))
    exact (h.isDisc.contMDiffOn.continuousOn.comp hEc fun z hz =>
      h.subset (hK2 (mem_image_of_mem E hz))).domRestrict
  have hhom : Nonempty (R ≃ₜ ball (0 : ℂ) 1) := by
    have hG : IsEmbedding fun z : ball (0 : ℂ) 1 => F ⟨z, ball_subset_closedBall z.2⟩ :=
      hF.isEmbedding.comp (IsEmbedding.inclusion ball_subset_closedBall)
    refine ⟨(hG.toHomeomorph.trans (Homeomorph.setCongr ?_)).symm⟩
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact mem_image_of_mem φ (hop ▸ mem_image_of_mem E z.2)
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hop.symm ▸ hv
      exact ⟨⟨z, hz⟩, rfl⟩
  have hcl : closure R ⊆ φ '' closedBall 0 2 := by
    refine closure_minimal (image_mono (hSK.trans hK2)) (IsCompact.isClosed ?_)
    exact (isCompact_closedBall _ _).image_of_continuousOn
      (h.isDisc.contMDiffOn.continuousOn.mono h.subset)
  choose cP hcP hsigns using fun z₀ : {z : ℂ // z = crossPoint ∨ z = -crossPoint} =>
    exists_chart_cross h hfree z₀.2
  have hz2 : ∀ z₀ : {z : ℂ // z = crossPoint ∨ z = -crossPoint},
      z₀.1 ∈ closedBall (0 : ℂ) 2 := fun z₀ =>
    sphere_subset (Or.inl (BP.sphere_inter_sphere.1.symm ▸ z₀.2 :
      z₀.1 ∈ sphere (-(1 / 2) : ℂ) 1 ∩ sphere (1 / 2) 1).1)
  let ι : {z : ℂ // z = crossPoint ∨ z = -crossPoint} →
      (circleSet h.stabilised.lower ∩ circleSet h.stabilised.upper : Set D.Surface) := fun z₀ =>
    ⟨φ z₀, by
      have hm : z₀.1 ∈ sphere (-(1 / 2) : ℂ) 1 ∩ sphere (1 / 2) 1 :=
        BP.sphere_inter_sphere.1.symm ▸ z₀.2
      rw [(circleSet_stabilised h).1, (circleSet_stabilised h).2]
      exact ⟨Or.inl (mem_image_of_mem φ hm.1), Or.inl (mem_image_of_mem φ hm.2)⟩⟩
  have hι : Injective ι := fun a b he => Subtype.ext (h.isDisc.injOn (h.subset (hz2 a))
    (h.subset (hz2 b)) (congrArg Subtype.val he))
  choose c₀ hc₀ using fun p : (circleSet h.stabilised.lower ∩ circleSet h.stabilised.upper :
    Set D.Surface) => h.stabilised.exists_isCrossingChart p.2
  let cX : (circleSet h.stabilised.lower ∩ circleSet h.stabilised.upper : Set D.Surface) →
      OpenPartialHomeomorph (univ : Set D.Surface) ℂ :=
    fun p => if hp : ∃ q, ι q = p then cP hp.choose else c₀ p
  have hcX : ∀ p, IsCrossingChart univ (circleSet h.stabilised.lower)
      (circleSet h.stabilised.upper) p.1 (cX p) := fun p => by
    by_cases hp : ∃ q, ι q = p
    · have := hcP hp.choose
      simp only [cX, dif_pos hp]
      rwa [show φ hp.choose.1 = p.1 from congrArg Subtype.val hp.choose_spec] at this
    · simp only [cX, dif_neg hp]
      exact hc₀ p
  have hcXι : ∀ q, cX (ι q) = cP q := fun q => by
    have hq : ∃ q', ι q' = ι q := ⟨q, rfl⟩
    simp only [cX, dif_pos hq, hι hq.choose_spec]
  refine ⟨hRy, hhom, cX, hcX, ?_⟩
  have hset : {d : (circleSet h.stabilised.lower ∩ circleSet h.stabilised.upper : Set D.Surface) ×
      ZMod 4 | cornerSet (cX d.1) d.2 ⊆ R} = (fun q => (ι q, j₀)) '' univ := by
    ext ⟨p, j⟩
    simp only [mem_ofPred_eq, image_univ, mem_range, Prod.mk.injEq]
    constructor
    · intro hd
      obtain ⟨v, hv, hpv⟩ : (p : D.Surface) ∈ φ '' closedBall 0 2 :=
        hcl (mem_closure_of_cornerSet_subset (hcX p) hd)
      have hp := p.2
      simp only [(circleSet_stabilised h).1, (circleSet_stabilised h).2, mem_inter_iff,
        mem_union, ← hpv] at hp
      have hoff' := (disc_subset_off h hfree (mem_image_of_mem φ hv)).2
      have hsp : ∀ c : ℂ, ‖c‖ = 1 / 2 → φ v ∈ φ '' sphere c 1 → v ∈ sphere c 1 :=
        fun c hc ⟨u, hu, he⟩ => h.isDisc.injOn (h.subset ((BP.ball_half_subset hc).2.1 hu))
          (h.subset hv) he ▸ hu
      have hv' : v ∈ sphere (-(1 / 2) : ℂ) 1 ∩ sphere (1 / 2) 1 :=
        ⟨hsp _ (by simp) (hp.1.resolve_right fun h' => hoff' (Or.inl h')),
          hsp _ (by simp) (hp.2.resolve_right fun h' => hoff' (Or.inr h'))⟩
      rw [BP.sphere_inter_sphere.1] at hv'
      have hpι : ι ⟨v, hv'⟩ = p := Subtype.ext hpv
      refine ⟨⟨v, hv'⟩, hpι, ?_⟩
      subst hpι
      rw [hcXι] at hd
      obtain ⟨x, hx⟩ := cornerSet_nonempty (cP ⟨v, hv'⟩) j
      obtain ⟨u, hu, rfl, hsig⟩ := hsigns _ j x hx
      obtain ⟨u', hu', he⟩ := hd hx
      obtain rfl := h.isDisc.injOn (h.subset (hK2 (hSK hu'))) (h.subset hu) he
      exact quarterSigns_unique ((hj₀ u').1 hu') hsig
    · rintro ⟨q, rfl, rfl⟩
      rw [hcXι]
      intro x hx
      obtain ⟨u, -, rfl, hsig⟩ := hsigns _ _ x hx
      exact mem_image_of_mem φ ((hj₀ u).2 hsig)
  rw [hset, image_univ, ← image_univ, InjOn.encard_image (fun a _ b _ he =>
    hι (congrArg Prod.fst he)), encard_univ]
  show ({crossPoint, -crossPoint} : Set ℂ).encard = _
  rw [encard_pair BP.sphere_inter_sphere.2]
  rfl

include h hfree in
/-- The half moon is a bigon of the stabilised diagram. -/
theorem isPolygonRegion_halfMoon :
    (∀ z ∈ halfMoon, connectedComponentIn
        (univ \ (circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper)) (φ z) =
          φ '' halfMoon) ∧
      IsPolygonRegion univ (circleSet h.stabilised.lower) (circleSet h.stabilised.upper) 2
        (φ '' halfMoon) := by
  obtain ⟨E, hEc, hEi, hop, hcl, -⟩ := BP.exists_halfMoon_disc
  refine isPolygonRegion_piece h hfree hEc hEi hop (isOpen_ball.sdiff isClosed_closedBall)
    ?_ ?_ 3 piece_signs.1
  · rw [hcl]
    exact sdiff_subset.trans (BP.ball_half_subset (by simp)).2.2
  · rw [hcl]
    rintro z ⟨hz, hz'⟩
    rw [mem_ball, not_lt] at hz'
    rw [mem_closedBall] at hz
    rcases hz.lt_or_eq with h1 | h1
    · rcases hz'.lt_or_eq with h2 | h2
      · exact Or.inl ⟨h1, fun h3 => (mem_closedBall.1 h3).not_gt h2⟩
      · exact Or.inr (Or.inr h2.symm)
    · exact Or.inr (Or.inl h1)

include h hfree in
/-- The tip is a bigon of the stabilised diagram. -/
theorem isPolygonRegion_fingerTip :
    (∀ z ∈ fingerTip, connectedComponentIn
        (univ \ (circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper)) (φ z) =
          φ '' fingerTip) ∧
      IsPolygonRegion univ (circleSet h.stabilised.lower) (circleSet h.stabilised.upper) 2
        (φ '' fingerTip) := by
  obtain ⟨E, hEc, hEi, hop, hcl, -⟩ := BP.exists_fingerTip_disc
  refine isPolygonRegion_piece h hfree hEc hEi hop (isOpen_ball.sdiff isClosed_closedBall)
    ?_ ?_ 1 piece_signs.2
  · rw [hcl]
    exact sdiff_subset.trans (BP.ball_half_subset (by simp)).2.2
  · rw [hcl]
    rintro z ⟨hz, hz'⟩
    rw [mem_ball, not_lt] at hz'
    rw [mem_closedBall] at hz
    rcases hz.lt_or_eq with h1 | h1
    · rcases hz'.lt_or_eq with h2 | h2
      · exact Or.inl ⟨h1, fun h3 => (mem_closedBall.1 h3).not_gt h2⟩
      · exact Or.inr (Or.inl h2.symm)
    · exact Or.inr (Or.inr h1)

include h hfree in
/-- Outside the two closed discs a point of the disc is joined to the rim off the circles. -/
theorem exists_rim {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 2)
    (ha : z ∉ closedBall (-(1 / 2) : ℂ) 1) (hb : z ∉ closedBall (1 / 2 : ℂ) 1) :
    ∃ v : ℂ, ‖v‖ = 2 ∧ φ v ∈ connectedComponentIn
      (univ \ (circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper)) (φ z) := by
  have hz0 : z ≠ 0 := fun e => ha (by subst e; simp; norm_num)
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hz2 := mem_closedBall_zero_iff.1 hz
  set v : ℂ := (2 / ‖z‖) • z with hv
  have hseg : ∀ t ∈ Icc (1 : ℝ) (2 / ‖z‖), t • z ∈ closedBall (0 : ℂ) 2 ∧
      t • z ∉ sphere (-(1 / 2) : ℂ) 1 ∪ sphere (1 / 2) 1 := by
    intro t ht
    have hkey : ∀ c : ℂ, ‖c‖ = 1 / 2 → z ∉ closedBall c 1 → t • z ∉ closedBall c 1 := by
      intro c hc hzc hm
      refine hzc ?_
      have h0 : (0 : ℂ) ∈ closedBall c 1 := by simp [hc]; norm_num
      have := (convex_closedBall c 1).smul_mem_of_zero_mem h0 hm
        (t := t⁻¹) ⟨by have := ht.1; positivity, inv_le_one_of_one_le₀ ht.1⟩
      rwa [inv_smul_smul₀ (by linarith [ht.1] : t ≠ 0)] at this
    refine ⟨?_, fun h' => h'.elim (fun h1 => hkey _ (by simp) ha (sphere_subset_closedBall h1))
      fun h1 => hkey _ (by simp) hb (sphere_subset_closedBall h1)⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
    calc t * ‖z‖ ≤ 2 / ‖z‖ * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 hn.le
      _ = 2 := div_mul_cancel₀ _ hn.ne'
  have h12 : 1 ≤ 2 / ‖z‖ := (one_le_div hn).2 hz2
  refine ⟨v, by rw [hv, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hn.ne'], ?_⟩
  have hpre : IsPreconnected ((fun t : ℝ => φ (t • z)) '' Icc 1 (2 / ‖z‖)) :=
    isPreconnected_Icc.image _ (h.isDisc.contMDiffOn.continuousOn.comp
      (continuous_id.smul continuous_const).continuousOn fun t ht => h.subset (hseg t ht).1)
  exact hpre.subset_connectedComponentIn ⟨1, left_mem_Icc.2 h12, by simp⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact (off_stabilised_iff h hfree (hseg t ht).1).2 (hseg t ht).2)
    ⟨_, right_mem_Icc.2 h12, rfl⟩

variable {m : Fin D.k}
  (hm : D.w m ∈ connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet D.upper)) (φ 0))

include h hfree hm in
/-- Outside the disc of radius `8 / 5` the region of the disc stays in the region of the
basepoint. -/
theorem mem_component_of_outside {x : D.Surface}
    (hx : x ∈ connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet D.upper)) (φ 0))
    (hxd : x ∉ φ '' closedBall 0 (8 / 5)) :
    x ∈ connectedComponentIn
      (univ \ (circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper)) (D.w m) := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set R₀ := connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet D.upper)) (φ 0)
  have hdisc : φ '' closedBall 0 2 ⊆ R₀ := ((convex_closedBall (0 : ℂ) 2).isPreconnected.image φ
    (h.isDisc.contMDiffOn.continuousOn.mono h.subset)).subset_connectedComponentIn
      (mem_image_of_mem φ (mem_closedBall_self zero_le_two)) (disc_subset_off h hfree)
  have hA : IsPreconnected (R₀ \ φ '' closedBall 0 (8 / 5)) :=
    h.isDisc.isPreconnected_diff_image_closedBall (R := 2) (by norm_num) (by norm_num)
      (ball_subset_closedBall.trans h.subset) isPreconnected_connectedComponentIn
      ((image_mono ball_subset_closedBall).trans hdisc)
  refine hA.subset_connectedComponentIn ⟨hm, fun h' => Set.disjoint_left.1 h.avoids
    (image_mono (closedBall_subset_closedBall (by norm_num)) h') (Or.inl (Or.inr ⟨m, rfl⟩))⟩
    ?_ ⟨hx, hxd⟩
  have hin : ∀ c : ℂ, ‖c‖ = 1 / 2 → closedBall c 1 ⊆ closedBall (0 : ℂ) (8 / 5) := fun c hc =>
    closedBall_subset_closedBall' (by rw [dist_zero_right, hc]; norm_num)
  rintro y ⟨hy, hyd⟩
  have hoff : y ∉ circleSet D.lower ∪ circleSet D.upper :=
    (connectedComponentIn_subset _ _ hy).2
  refine ⟨mem_univ _, ?_⟩
  rw [(circleSet_stabilised h).1, (circleSet_stabilised h).2]
  rintro ((h' | h') | h' | h')
  · exact hyd (image_mono (sphere_subset_closedBall.trans (hin _ (by simp))) h')
  · exact hoff (Or.inl h')
  · exact hyd (image_mono (sphere_subset_closedBall.trans (hin _ (by simp))) h')
  · exact hoff (Or.inr h')

include h hfree hm in
/-- In the region of the disc every unmarked region is one of the two bigons. -/
theorem region_cases {y : D.Surface}
    (hy : y ∈ univ \ (circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper))
    (hyR : y ∈ connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet D.upper)) (φ 0))
    (hd : Disjoint (connectedComponentIn
      (univ \ (circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper)) y)
        (range h.stabilised.w)) :
    y ∈ φ '' halfMoon ∪ φ '' fingerTip := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set U := univ \ (circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper)
  set R₀ := connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet D.upper)) (φ 0)
  have hcont : ContinuousOn φ (closedBall 0 2) :=
    h.isDisc.contMDiffOn.continuousOn.mono h.subset
  have hdisc : φ '' closedBall 0 2 ⊆ R₀ :=
    ((convex_closedBall (0 : ℂ) 2).isPreconnected.image φ hcont).subset_connectedComponentIn
      (mem_image_of_mem φ (mem_closedBall_self zero_le_two)) (disc_subset_off h hfree)
  set A := R₀ \ φ '' closedBall 0 (8 / 5)
  have hnot : ∀ x ∈ A, x ∉ connectedComponentIn U y := fun x hx hxy => by
    have h1 := mem_component_of_outside h hfree hm hx.1 hx.2
    have hwU : D.w m ∈ U := connectedComponentIn_nonempty_iff.1 ⟨x, h1⟩
    refine Set.disjoint_left.1 hd ?_ (mem_range_self m.succ)
    rw [connectedComponentIn_eq hxy, ← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn hwU
  by_contra hcon
  by_cases hyK : y ∈ φ '' closedBall 0 2
  · obtain ⟨z, hz, rfl⟩ := hyK
    have hsph := (off_stabilised_iff h hfree hz).1 hy
    simp only [mem_union, mem_sphere, not_or] at hsph
    by_cases ha : z ∈ closedBall (-(1 / 2) : ℂ) 1
    · have ha' : z ∈ ball (-(1 / 2) : ℂ) 1 := lt_of_le_of_ne ha hsph.1
      by_cases hb : z ∈ closedBall (1 / 2 : ℂ) 1
      · -- the lens
        have hb' : z ∈ ball (1 / 2 : ℂ) 1 := lt_of_le_of_ne hb hsph.2
        have hlsub : lensSet ⊆ closedBall 0 2 := inter_subset_left.trans
          (ball_subset_closedBall.trans (BP.ball_half_subset (by simp)).2.2)
        have hl : φ 0 ∈ connectedComponentIn U (φ z) := by
          refine IsPreconnected.subset_connectedComponentIn
            (((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image φ (hcont.mono hlsub))
            (mem_image_of_mem φ (show z ∈ lensSet from ⟨ha', hb'⟩)) ?_
            (mem_image_of_mem φ (show (0 : ℂ) ∈ lensSet from ⟨by simp; norm_num,
              by simp; norm_num⟩))
          rintro _ ⟨v, hv, rfl⟩
          refine (off_stabilised_iff h hfree (hlsub hv)).2 fun h' => h'.elim ?_ ?_
          · exact fun e => (mem_ball.1 hv.1).ne e
          · exact fun e => (mem_ball.1 hv.2).ne e
        exact Set.disjoint_left.1 hd hl (mem_range_self 0)
      · exact hcon (Or.inl (mem_image_of_mem φ ⟨ha', hb⟩))
    · by_cases hb : z ∈ closedBall (1 / 2 : ℂ) 1
      · exact hcon (Or.inr (mem_image_of_mem φ ⟨lt_of_le_of_ne hb hsph.2, ha⟩))
      · obtain ⟨v, hv, hvc⟩ := exists_rim h hfree hz ha hb
        refine hnot _ ⟨hdisc (mem_image_of_mem φ (by simp [hv])), ?_⟩ hvc
        rintro ⟨u, hu, he⟩
        obtain rfl := h.isDisc.injOn (h.subset (closedBall_subset_closedBall (by norm_num) hu))
          (h.subset (by simp [hv])) he
        rw [mem_closedBall_zero_iff, hv] at hu
        norm_num at hu
  · exact hnot y ⟨hyR, fun h' => hyK (image_mono (closedBall_subset_closedBall (by norm_num)) h')⟩
      (mem_connectedComponentIn hy)

include h hfree hm in
/-- **A free pair keeps a diagram nice.** -/
theorem isNiceDiagram_freePair
    (hnice : IsNiceDiagram univ D.lower D.upper (range D.w)) :
    IsNiceDiagram univ h.stabilised.lower h.stabilised.upper (range h.stabilised.w) := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  intro y hy hd
  set U₀ := univ \ (circleSet D.lower ∪ circleSet D.upper) with hU₀
  have hy₀ : y ∈ U₀ := by
    refine ⟨mem_univ _, fun h' => hy.2 ?_⟩
    rw [(circleSet_stabilised h).1, (circleSet_stabilised h).2]
    exact h'.imp Or.inr Or.inr
  by_cases hyR : y ∈ connectedComponentIn U₀ (φ 0)
  · rcases region_cases h hfree hm hy hyR hd with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [(isPolygonRegion_halfMoon h hfree).1 z hz]
      exact Or.inl (isPolygonRegion_halfMoon h hfree).2
    · rw [(isPolygonRegion_fingerTip h hfree).1 z hz]
      exact Or.inl (isPolygonRegion_fingerTip h hfree).2
  · set R := connectedComponentIn U₀ y
    set K := φ '' closedBall (0 : ℂ) 2
    have hK : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
      (h.isDisc.contMDiffOn.continuousOn.mono h.subset)).isClosed
    have hKR₀ : K ⊆ connectedComponentIn U₀ (φ 0) :=
      ((convex_closedBall (0 : ℂ) 2).isPreconnected.image φ (h.isDisc.contMDiffOn.continuousOn.mono
        h.subset)).subset_connectedComponentIn
          (mem_image_of_mem φ (mem_closedBall_self zero_le_two)) (disc_subset_off h hfree)
    have hU₀o : IsOpen U₀ := isOpen_univ.sdiff ((isClosed_iUnion_of_finite fun i =>
      (D.isClosed_circles i).1).union (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2))
    have hcl : closure R ⊆ Kᶜ := fun x hx hxK => by
      obtain ⟨v, hv, hvR⟩ := mem_closure_iff.1 hx _ hU₀o.connectedComponentIn (hKR₀ hxK)
      refine hyR ?_
      rw [connectedComponentIn_eq hv, ← connectedComponentIn_eq hvR]
      exact mem_connectedComponentIn hy₀
    have hsame : ∀ x ∉ K, (x ∈ circleSet h.stabilised.lower ↔ x ∈ circleSet D.lower) ∧
        (x ∈ circleSet h.stabilised.upper ↔ x ∈ circleSet D.upper) := fun x hx => by
      rw [(circleSet_stabilised h).1, (circleSet_stabilised h).2]
      exact ⟨or_iff_right fun h' => hx (image_mono (fun v hv => sphere_subset (Or.inl hv)) h'),
        or_iff_right fun h' => hx (image_mono (fun v hv => sphere_subset (Or.inr hv)) h')⟩
    have hRF : connectedComponentIn
        (univ \ (circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper)) y = R := by
      refine subset_antisymm (connectedComponentIn_mono y fun x hx => ⟨mem_univ _, fun h' =>
        hx.2 ?_⟩) (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hy₀) fun x hx => ⟨mem_univ _, fun h' => ?_⟩)
      · rw [(circleSet_stabilised h).1, (circleSet_stabilised h).2]
        exact h'.imp Or.inr Or.inr
      · have hs := hsame x (hcl (subset_closure hx))
        exact (connectedComponentIn_subset _ _ hx).2 (h'.imp hs.1.1 hs.2.1)
    rw [hRF] at hd ⊢
    have hd₀ : Disjoint R (range D.w) := hd.mono_right <| by
      rintro x ⟨i, hi⟩
      exact ⟨i.succ, by simpa using hi⟩
    set g : (Kᶜ : Set D.Surface) → D.Surface := Subtype.val
    have hg : IsOpenEmbedding g := hK.isOpen_compl.isOpenEmbedding_subtypeVal
    have hpre : g ⁻¹' circleSet h.stabilised.lower = g ⁻¹' circleSet D.lower ∧
        g ⁻¹' circleSet h.stabilised.upper = g ⁻¹' circleSet D.upper :=
      ⟨ext fun x => (hsame x x.2).1, ext fun x => (hsame x x.2).2⟩
    have hyK : y ∉ K := hcl (subset_closure (mem_connectedComponentIn hy₀))
    have hiff : ∀ n, IsPolygonRegion univ (circleSet D.lower) (circleSet D.upper) n R →
        IsPolygonRegion univ (circleSet h.stabilised.lower) (circleSet h.stabilised.upper) n R :=
      fun n hn => by
        rw [isPolygonRegion_preimage_iff hg (x := ⟨y, hyK⟩) hRF.symm
          (mem_connectedComponentIn hy₀) (by rwa [Subtype.range_coe])
          (fun _ => h.stabilised.exists_isCrossingChart), hpre.1, hpre.2]
        exact (isPolygonRegion_preimage_iff hg (x := ⟨y, hyK⟩) rfl (mem_connectedComponentIn hy₀)
          (by rwa [Subtype.range_coe]) (fun _ => D.exists_isCrossingChart)).1 hn
    exact (hnice y hy₀ hd₀).imp (hiff 2) (hiff 4)

include h hfree in
/-- **The tip has Euler measure one half.** -/
theorem eulerMeasure_fingerTip :
    eulerMeasure (range ∘ h.stabilised.lower) (range ∘ h.stabilised.upper)
      ((φ '' fingerTip).indicator 1) = 1 / 2 := by
  classical
  obtain ⟨hcomp, hpoly⟩ := isPolygonRegion_fingerTip h hfree
  obtain ⟨⟨y, hy, hR⟩, hhom, -, hall⟩ := isPolygonRegion_iff_forall.1 hpoly
  set a := range ∘ h.stabilised.lower
  set b := range ∘ h.stabilised.upper
  set R := φ '' fingerTip
  have hoff : offCurves a b =
      univ \ (circleSet h.stabilised.lower ∪ circleSet h.stabilised.upper) :=
    compl_eq_univ_sdiff _
  have hmem : R ∈ regions a b := ⟨y, hoff ▸ hy, by rw [hR, hoff]⟩
  have hother : ∀ R' ∈ regions a b, R' ≠ R →
      regionValue (R.indicator (1 : D.Surface → ℤ)) R' = 0 := by
    rintro R' ⟨y', hy', rfl⟩ hne
    have hne' : (connectedComponentIn (offCurves a b) y').Nonempty :=
      ⟨y', mem_connectedComponentIn hy'⟩
    rw [regionValue, dif_pos hne', indicator_of_notMem]
    intro hin
    refine hne ?_
    have h1 := hne'.some_mem
    rw [connectedComponentIn_eq h1]
    rw [hR, ← hoff] at hin
    rw [hR, ← hoff, connectedComponentIn_eq hin]
  have hcc : cornerCount a b R = 2 := by
    rw [IND.cornerCount_eq_ncard hmem (fun p => crossingChart p.2)
      fun p => Classical.choose_spec p.2]
    set e : {p : D.Surface // IsCrossing a b p} ≃
        (circleSet h.stabilised.lower ∩ circleSet h.stabilised.upper : Set D.Surface) :=
      Equiv.subtypeEquivRight fun p => ⟨fun ⟨c, hc⟩ => by
        have h0 := hc.2.2 0 (mem_ball_self one_pos)
        rw [hc.2.1] at h0
        exact ⟨h0.1.2 rfl, h0.2.2 rfl⟩, fun hp => h.stabilised.exists_isCrossingChart hp⟩
    have hchart : ∀ p, IsCrossingChart univ (circleSet h.stabilised.lower)
        (circleSet h.stabilised.upper) p.1 (crossingChart (e.symm p).2) := fun p =>
      Classical.choose_spec (e.symm p).2
    rw [Set.ncard, ← ((e.prodCongr (Equiv.refl (ZMod 4))).injective).encard_image]
    rw [show (2 : ℕ) = (((2 : ℕ) : ℕ∞)).toNat from rfl, ← hall _ hchart]
    refine congrArg (fun T => (Set.encard T).toNat) (ext fun ⟨p, j⟩ => ⟨?_, fun hp => ?_⟩)
    · rintro ⟨⟨q, j'⟩, hq, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      show cornerSet (crossingChart (e.symm (e q)).2) j' ⊆ R
      rw [Equiv.symm_apply_apply]
      simp only [mem_ofPred_eq, hR] at hq ⊢
      exact ((Classical.choose_spec q.2).cornerSet_subset_iff j' y).2
        ⟨_, ⟨_, CornerChart.middle_mem_sector j', rfl⟩, hq⟩
    · exact ⟨(e.symm p, j), hp ⟨_, CornerChart.middle_mem_sector j, rfl⟩, by simp⟩
  rw [eulerMeasure, finsum_mem_eq_sum_of_subset _ (t := {R}) ?_ ?_]
  · have hne : R.Nonempty := ⟨y, hR ▸ mem_connectedComponentIn hy⟩
    rw [Finset.sum_singleton, hcc, regionValue, dif_pos hne, indicator_of_mem hne.some_mem,
      Cells.eulerCharacteristic_of_homeomorph_ball hhom]
    norm_num
  · rintro R' ⟨hR', hne⟩
    rw [Finset.coe_singleton, mem_singleton_iff]
    by_contra h'
    exact hne (by simp [hother R' hR' h'])
  · simpa using hmem

end Free

end FloerAnalysis.INV

end
