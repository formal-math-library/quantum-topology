/-
The moves of the torus with one hole as products of twists.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Equivariance
import Canon.Lemmas.BordismPresentation.Markings.Lego.Joined
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.SMoveRelations
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.CurveTwist
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.BoundaryTwists
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusBraiding
import Canon.Surface.GraphMarking.Witnesses.Pieces

/-!
# The moves of the torus with one hole

Read in the standard marking, every move is the image under a mapping class, which is a product of
the left-handed twists about the curve and the seam.

## Main results

* `AdditionalLemmas.Lego.exists_of_isTwistMove`, `AdditionalLemmas.Lego.exists_of_isBraidingMove`,
  `AdditionalLemmas.Lego.exists_of_isSMove`, `AdditionalLemmas.Lego.not_isFusionMove`: the moves.
* `AdditionalLemmas.Lego.isTwistMove`, `AdditionalLemmas.Lego.isSMove`,
  `AdditionalLemmas.Lego.exists_sideBraiding`: an example of each kind.
-/

open scoped Manifold ContDiff unitInterval
open Set Metric Surface Surface.Planar
open BordismPresentation BordismPresentation.Markings BordismPresentation.OneHoledTorus
open BordismPresentation.GenusZero
open StableMappingClass (mapClass mapClass_trans mapClass_symm mapClass_eq_self)

noncomputable section

namespace AdditionalLemmas.Lego

open PantsPaths hiding arc

variable {a b g t : homeoGroup eSurface.orientation (∅ : Set Body)} {N N' : Marking eSurface}
  {φ : ℂ → Body}

/-- The image of the standard marking under a homeomorphism which comes after another. -/
theorem eq_imageMarking_mul {k : homeoGroup eSurface.orientation (∅ : Set Body)}
    (h : imageMarking g⁻¹ N = imageMarking k marking) : N = imageMarking (g * k) marking := by
  rw [imageMarking_mul, ← h, ← imageMarking_mul, mul_inv_cancel, imageMarking_one]

/-- The chart of a braiding move, after the half twist, is a standard chart. -/
theorem isStandardChart_comp_halfTwist (hφ : N'.IsStandardChart φ) (hc : N.curves = N'.curves)
    (hp : N.points = N'.points) (hs : N.seams = (N'.seams \ seamsIn N'.seams
      (φ '' openHoledDisc 2 pantsHoles)) ∪ (fun s => φ '' (halfTwist '' s)) '' standardSeams) :
    N.IsStandardChart (φ ∘ halfTwist) := by
  have hψ := ArbitrarySeams.isPieceChart_comp_halfTwist hφ.1
  have he : (φ ∘ halfTwist) '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles := by
    rw [image_comp, halfTwist_image_open]
  have : N = chartSeamMarking N' hψ := Marking.ext hc hp (by
    rw [hs]
    show _ = (N'.seams \ _) ∪ _
    rw [he]
    simp only [image_comp])
  rw [this]
  exact isStandardChart_chartSeamMarking hψ

/-- The square of the product of three twists. -/
theorem loopAction_sq (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b)) :
    loopAction ((a * b * a) ^ 2) seamClass =
        seamClass * curveClass * seamClass⁻¹ * curveClass⁻¹ * seamClass⁻¹ ∧
      loopAction ((a * b * a) ^ 2) curveClass = seamClass * curveClass⁻¹ * seamClass⁻¹ := by
  obtain ⟨a1, a2⟩ := loopAction_curve ha
  obtain ⟨b1, b2⟩ := loopAction_seam hb
  rw [sq]
  constructor <;> simp only [map_mul, MulAut.mul_apply, map_inv, a1, a2, b1, b2] <;> group

/-- **Braiding moves** of the torus with one hole: the half twists are products of the twists about
the curve and the seam. -/
theorem exists_of_isBraidingMove (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b))
    (h : N.IsBraidingMove (imageMarking g marking)) :
    ∃ k : homeoGroup eSurface.orientation (∅ : Set Body), N = imageMarking (g * k) marking ∧
      (loopAction k = loopAction ((a * b * a) ^ 2) ∨
        loopAction k = loopAction (((a * b * a) ^ 2)⁻¹ * a)) := by
  obtain ⟨φ, hφ, hc, hp, hs⟩ := isBraidingMove_imageMarking g⁻¹ h
  rw [← imageMarking_mul, inv_mul_cancel, imageMarking_one] at hφ hc hp hs
  have hN := isStandardChart_comp_halfTwist hφ hc hp hs
  obtain ⟨s1, s2⟩ := loopAction_sq ha hb
  have key (k) (h1 : loopAction k seamClass =
      seamClass * curveClass * seamClass⁻¹ * curveClass⁻¹ * seamClass⁻¹)
      (h2 : loopAction k curveClass = seamClass * curveClass⁻¹ * seamClass⁻¹) :
      loopAction k = loopAction ((a * b * a) ^ 2) :=
    loopAction_ext (h2.trans s2.symm) (h1.trans s1.symm)
  obtain ⟨C₀, hC₀, h0, hC⟩ := circle_cases hφ
  have hol : sphere (-1 : ℂ) (1 / 2) ∈ circles 2 pantsHoles := mem_pantsCircles.2 (.inr (.inl rfl))
  have hor : sphere (1 : ℂ) (1 / 2) ∈ circles 2 pantsHoles := mem_pantsCircles.2 (.inr (.inr rfl))
  have hoo : sphere (0 : ℂ) 2 ∈ circles 2 pantsHoles := mem_pantsCircles.2 (.inl rfl)
  have hne {c d : ℂ} {r s : ℝ} (x : ℂ) (h : ‖x - c‖ = r) (h' : ‖x - d‖ ≠ s) :
      sphere c r ≠ sphere d s := fun e =>
    h' (mem_sphere_iff_norm.1 (e.subset (mem_sphere_iff_norm.2 h)))
  have hlr : sphere (-1 : ℂ) (1 / 2) ≠ sphere 1 (1 / 2) :=
    hne (-3 / 2) (by norm_num) (by norm_num)
  have hlo : sphere (-1 : ℂ) (1 / 2) ≠ sphere 0 2 := hne (-3 / 2) (by norm_num) (by norm_num)
  have hro : sphere (1 : ℂ) (1 / 2) ≠ sphere 0 2 := hne (3 / 2) (by norm_num) (by norm_num)
  rcases mem_pantsCircles.1 hC₀ with rfl | rfl | rfl
  · obtain ⟨k, hk, k1, k2⟩ := exists_outerTwist hφ hN hc hp (hC _ hol hlo) (hC _ hor hro)
    refine ⟨k, eq_imageMarking_mul hk, .inr ?_⟩
    have : loopAction ((a * b * a) ^ 2 * k) = loopAction a := by
      obtain ⟨a1, a2⟩ := loopAction_curve ha
      refine loopAction_ext ?_ ?_
      · rw [map_mul, MulAut.mul_apply, k2, a1]
        simp only [map_mul, map_inv, s1, s2]
        group
      · rw [map_mul, MulAut.mul_apply, k1, a2]
        simp only [map_mul, map_inv, s1, s2]
        group
    rw [map_mul, map_inv, ← this, map_mul, inv_mul_cancel_left]
  · obtain ⟨k, hk, k1, k2⟩ := exists_sideTwist hφ hN hc hp (hC _ hoo hlo.symm)
      (.inl ⟨h0, hC _ hor hlr.symm⟩)
    exact ⟨k, eq_imageMarking_mul hk, .inl (key k k1 k2)⟩
  · obtain ⟨k, hk, k1, k2⟩ := exists_sideTwist hφ hN hc hp (hC _ hoo hro.symm)
      (.inr ⟨h0, hC _ hol hlr⟩)
    exact ⟨k, eq_imageMarking_mul hk, .inl (key k k1 k2)⟩

/-- The surface has one boundary circle. -/
theorem isBoundaryCircle_iff {d : Set Body} :
    IsBoundaryCircle (𝓡∂ 2) d ↔ d = (𝓡∂ 2).boundary Body := by
  have h : IsPreconnected ((𝓡∂ 2).boundary Body) := by
    rw [← image_chart_outer]
    exact (isPreconnected_sphere (by simp) 0 2).image _ (continuousOn_chart.mono outer_subset)
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h.connectedComponentIn hx
  · rintro rfl
    exact ⟨_, outer_mem_boundary, (h.connectedComponentIn outer_mem_boundary).symm⟩

/-- **The twist about the boundary**, in the chart. -/
theorem exists_boundaryTwist :
    ∃ (t : homeoGroup eSurface.orientation (∅ : Set Body)) (c d : Set Body),
      IsBoundaryCircle (𝓡∂ 2) d ∧ CoboundAnnulus c d ∧
      IsLeftDehnTwist eSurface.orientation c (HomeoMod.mk t) ∧ ∀ z ∈ closedPants,
        (t : Body ≃ₜ Body) (chart z) = chart (turn 0 (-2 * Real.pi) (8 / 5) 2 z) := by
  have hb : IsBoundaryCircle (𝓡∂ 2) (chart '' sphere 0 2) :=
    isBoundaryCircle_iff.2 image_chart_outer
  have hin : Twist.annulus 0 (8 / 5) 2 \ sphere 0 2 ⊆ openHoledDisc 2 pantsHoles := fun z hz => by
    have h1 : 8 / 5 ≤ ‖z‖ := by simpa using hz.1.1
    have h2 : ‖z‖ < 2 := lt_of_le_of_ne (by simpa using hz.1.2) fun h => hz.2 (by simpa using h)
    have h3 := norm_sub_norm_le z (-1)
    have h4 := norm_sub_norm_le z 1
    rw [norm_neg, norm_one, sub_neg_eq_add] at h3
    rw [norm_one] at h4
    exact mem_openHoledDisc_pants.2 ⟨h2, by linarith, by linarith⟩
  obtain ⟨t, ht, -, -, c, hc, h⟩ := exists_collarTwist isStandardChart_chart.1 (a := 0) (r := 8 / 5)
    (s := 2) (ρ := 2) (by norm_num) (by norm_num) (.inr rfl) (mem_insert _ _) hin (.inr hb)
  rcases h with ⟨rfl, hd⟩ | ⟨hd, hcd⟩
  · rw [image_chart_outer] at hd
    exact absurd outer_mem_boundary (disjoint_left.1 hd outer_mem_boundary)
  · exact ⟨t, c, _, hd, hcd, hc, ht⟩

/-- The fourth power of the product of three twists. -/
theorem loopAction_pow_four (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b))
    {L : FundamentalGroup Body (chart outerPoint)}
    (hL : L = seamClass * curveClass * seamClass⁻¹ * curveClass⁻¹) :
    loopAction ((a * b * a) ^ 4) seamClass = L * seamClass * L⁻¹ ∧
      loopAction ((a * b * a) ^ 4) curveClass = L * curveClass * L⁻¹ := by
  obtain ⟨s1, s2⟩ := loopAction_sq ha hb
  rw [show 4 = 2 * 2 from rfl, pow_mul, sq ((a * b * a) ^ 2), map_mul]
  constructor <;> simp only [MulAut.mul_apply, map_mul, map_inv, s1, s2, hL] <;> group

theorem norm_left_le : ‖(left : ℂ)‖ ≤ 8 / 5 := by
  have := norm_add_le ((left : ℂ) - -1) (-1)
  rw [sub_add_cancel, norm_left, norm_neg, norm_one] at this
  linarith

theorem norm_right_le : ‖(right : ℂ)‖ ≤ 8 / 5 := by
  have := norm_add_le ((right : ℂ) - 1) 1
  rw [sub_add_cancel, norm_right, norm_one] at this
  linarith

/-- **The twists about the boundary** are the fourth power of the product of three twists. -/
theorem loopAction_boundary (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b)) {c d : Set Body}
    (hd : IsBoundaryCircle (𝓡∂ 2) d) (hc : CoboundAnnulus c d)
    (ht : IsLeftDehnTwist eSurface.orientation c (HomeoMod.mk t)) :
    loopAction t = loopAction ((a * b * a) ^ 4) := by
  obtain ⟨t', c', d', hd', hc', ht', h⟩ := exists_boundaryTwist
  rw [isBoundaryCircle_iff] at hd'
  subst hd'
  have e := isBoundaryCircle_iff.1 hd
  subst e
  rw [loopAction_eq_of_mk_eq (eq_of_isBoundaryCircle (n := 0) isOfType_body hd hc hc' ht ht')]
  have hz (z : closedPants) : (t' : Body ≃ₜ Body) (chartMap z) =
      chartMap (outerTurn exp_neg_two_pi z) := by
    refine (h z z.2).trans (congrArg chart ?_)
    rw [neg_mul]
    rfl
  have hin {z : closedPants} (hz' : ‖(z : ℂ)‖ ≤ 8 / 5) : outerTurn exp_neg_two_pi z = z :=
    Subtype.ext (by
      show turn 0 (-(2 * Real.pi)) (8 / 5) 2 z = z
      rw [turn_of_le (by norm_num) (by rwa [sub_zero]), exp_neg_two_pi]
      ring)
  have hout : outerTurn exp_neg_two_pi outer = outer :=
    Subtype.ext (turn_of_ge (by norm_num) (by rw [sub_zero, norm_outer]))
  have hp : (t' : Body ≃ₜ Body) basePoint = basePoint := by
    rw [← chartMap_left, hz, hin norm_left_le]
  set L : FundamentalGroup Body (chart outerPoint) :=
    mapClass chartMap chartMap_outer chartMap_outer (.mk outerLoop) with hL
  have harc {p : closedPants} (hp' : ‖(p : ℂ)‖ ≤ 8 / 5) (hpb : chartMap p = basePoint)
      (γ : Path p outer) : mapClass ((t' : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer
        (mapClass chartMap hpb chartMap_outer (.mk γ)) =
          (mapClass chartMap hpb chartMap_outer (.mk γ)).trans L := by
    refine (mapClass_comp_congr (F' := chartMap) (f' := outerTurn exp_neg_two_pi) (γ' := γ)
      (fun t => hz (γ t)) hpb chartMap_outer (hin hp') hout hp apply_outer hpb
        chartMap_outer).trans ?_
    rw [mapClass_outerTurn exp_neg_two_pi hp' norm_outer.ge
      (sphere_subset_outer (by rw [sub_zero, norm_outer])) (by rw [neg_neg, exp_two_pi]; ring),
      mapClass_trans _ _ chartMap_outer]
    congr 3
    ext t
    simp only [arc_apply, outerLoop, neg_neg]
  have hcore : mapClass ((t' : Body ≃ₜ Body) : C(Body, Body)) hp hp coreClass = coreClass := by
    rw [← mapClass_leftLoop]
    refine mapClass_eq_self _ ((leftLoop.map chartMap.continuous).cast chartMap_left.symm
      chartMap_left.symm) (fun t => (hz _).trans (congrArg chartMap (hin ?_))) _ _
    have := norm_add_le ((leftLoop t : ℂ) - -1) (-1)
    rw [sub_add_cancel, mem_sphere_iff_norm.1 (leftLoop_mem t), norm_neg, norm_one] at this
    linarith
  obtain ⟨h1, h2⟩ := loopAction_pow_four ha hb mapClass_outerLoop
  obtain ⟨hs, hx⟩ := loopAction_of_arcs (hp := hp)
  have hr : mapClass ((t' : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer rightArc =
    rightArc.trans L := harc norm_right_le chartMap_right rightOuter
  have hl : mapClass ((t' : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer leftArc =
    leftArc.trans L := harc norm_left_le chartMap_left leftOuter
  refine loopAction_ext ?_ ?_
  · rw [h2, hx, hcore, hr]
    refine conj_eq_offset.trans ?_
    rw [offset_trans_loop, offset_rightArc, mul_one,
      ← zpow_one (show FundamentalGroup Body basePoint from coreClass), carried_coreClass, zpow_one]
  · rw [h1, hs, hr, hl]
    refine symm_trans_eq_offset.trans ?_
    rw [offset_trans_loop, offset_trans_loop, offset_rightArc, offset_leftArc, mul_one]


/-- The left-handed twists about the curve act alike. -/
theorem loopAction_eq_of_curve (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (ht : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk t)) :
    loopAction t = loopAction a :=
  loopAction_ext ((loopAction_curve ht).1.trans (loopAction_curve ha).1.symm)
    ((loopAction_curve ht).2.trans (loopAction_curve ha).2.symm)

/-- The left-handed twists about the seam act alike. -/
theorem loopAction_eq_of_seam (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b))
    (ht : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk t)) :
    loopAction t = loopAction b :=
  loopAction_ext ((loopAction_seam ht).2.trans (loopAction_seam hb).2.symm)
    ((loopAction_seam ht).1.trans (loopAction_seam hb).1.symm)

/-- **Twist moves** of the torus with one hole. -/
theorem exists_of_isTwistMove (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b))
    (h : (imageMarking g marking).IsTwistMove N) :
    ∃ k : homeoGroup eSurface.orientation (∅ : Set Body), N = imageMarking (g * k) marking ∧
      (loopAction k = loopAction a ∨ loopAction k = loopAction ((a * b * a) ^ 4)) := by
  have h' := isTwistMove_imageMarking g⁻¹ h
  rw [← imageMarking_mul, inv_mul_cancel, imageMarking_one] at h'
  obtain ⟨c, t, hc, ht, hi⟩ := h'
  refine ⟨t, eq_imageMarking_mul (eq_imageMarking t hi), ?_⟩
  rcases hc with rfl | ⟨d, hd, hcd⟩
  · exact .inl (loopAction_eq_of_curve ha ht)
  · exact .inr (loopAction_boundary ha hb hd hcd ht)

/-- **S-moves** of the torus with one hole. -/
theorem exists_of_isSMove (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b))
    (h : (imageMarking g marking).IsSMove N) :
    ∃ k : homeoGroup eSurface.orientation (∅ : Set Body), N = imageMarking (g * k) marking ∧
      loopAction k = loopAction (a * b * a)⁻¹ := by
  have h' := isSMove_imageMarking g⁻¹ h
  rw [← imageMarking_mul, inv_mul_cancel, imageMarking_one] at h'
  obtain ⟨_, rfl, φ, hφ, hh, tc, tb, s, hc, hb', hs, hi⟩ := h'
  rw [image_longitude hφ hh] at hb'
  refine ⟨s⁻¹, eq_imageMarking_mul ?_, ?_⟩
  · have := congrArg (imageMarking s⁻¹) (eq_imageMarking s hi)
    rwa [← imageMarking_mul, inv_mul_cancel, imageMarking_one, eq_comm] at this
  · rw [map_inv, map_inv, loopAction_eq_of_mk_eq hs, map_mul, map_mul, map_mul, map_mul,
      loopAction_eq_of_curve ha hc, loopAction_eq_of_seam hb hb']

/-- There are **no fusion moves** on a torus with one hole. -/
theorem not_isFusionMove : ¬ (imageMarking g marking).IsFusionMove N := by
  intro h
  have h' := isFusionMove_imageMarking g⁻¹ h
  rw [← imageMarking_mul, inv_mul_cancel, imageMarking_one] at h'
  obtain ⟨_, rfl, φ, hφ, -⟩ := h'
  have h4 := FurtherTheory.Marking.isOfType_image (by norm_num) (fun z hz => ?_) ?_ hφ
  · have h1 : IsOfType ↥((𝓡∂ 2).interior Body) 1 0 1 := isOfType_body.interior (𝓡∂ 2) (by simp)
    have hc : IsPreconnected ((𝓡∂ 2).interior Body) := by
      have := h1.connectedSpace
      exact isPreconnected_iff_preconnectedSpace.2 inferInstance
    obtain ⟨x, hx, e⟩ := hφ.2.2.1
    have hD : ((𝓡∂ 2).boundary Body ∪ ⋃₀ (marking.curves \ {curve}))ᶜ = (𝓡∂ 2).interior Body := by
      rw [show marking.curves \ {curve} = ∅ from Set.sdiff_self, sUnion_empty, union_empty,
        ModelWithCorners.compl_boundary]
    rw [hD] at hx e
    rw [e, hc.connectedComponentIn hx] at h4
    exact zero_ne_one (eq_of_isOfType h4 h1).1
  · simp only [fourHoles, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> norm_num
  · intro z hz w hw hzw
    simp only [fourHoles, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hz hw
    rcases hz with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      simp [dist_eq_norm] at hzw ⊢ <;> norm_num

/-- The twist move about the curve. -/
theorem isTwistMove (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a)) :
    (imageMarking g marking).IsTwistMove (imageMarking (g * a) marking) := by
  rw [imageMarking_mul]
  exact isTwistMove_imageMarking g ⟨curve, a, .inl rfl, ha, isImage_imageMarking a marking⟩

/-- The S-move. -/
theorem isSMove (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b)) :
    (imageMarking g marking).IsSMove (imageMarking (g * (a * b * a)⁻¹) marking) := by
  rw [imageMarking_mul]
  refine isSMove_imageMarking g ⟨curve, rfl, chart, isStandardChart_chart, chart_holes, a, b,
    a * b * a, ha, ?_, rfl, ?_⟩
  · rwa [image_longitude isStandardChart_chart chart_holes]
  · have := isImage_imageMarking (a * b * a) (imageMarking (a * b * a)⁻¹ marking)
    rwa [← imageMarking_mul, mul_inv_cancel, imageMarking_one] at this

/-- **The braiding move** which fixes a side of the curve. -/
theorem exists_sideBraiding (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b)) :
    ∃ k : homeoGroup eSurface.orientation (∅ : Set Body),
      (imageMarking (g * k) marking).IsBraidingMove (imageMarking g marking) ∧
        loopAction k = loopAction ((a * b * a) ^ 2) := by
  obtain ⟨ρ, R, -, -, -, -, -, -, ho, hr, hl, hρ⟩ := exists_rotationMap
  have hφ := hρ isStandardChart_chart
  have hψ := ArbitrarySeams.isPieceChart_comp_halfTwist hφ.1
  have hside (C C' : Set ℂ) (h : ρ '' C = C') : (chart ∘ ρ) '' C = chart '' C' := by
    rw [image_comp, h]
  obtain ⟨k, hk, k1, k2⟩ := exists_sideTwist hφ (isStandardChart_chartSeamMarking hψ) rfl rfl
    ((hside _ _ ho).trans (chart_holes 1 (by simp [pantsHoles])))
    (.inl ⟨(hside _ _ hl).trans image_chart_outer,
      (hside _ _ hr).trans (chart_holes (-1) (by simp [pantsHoles]))⟩)
  obtain ⟨s1, s2⟩ := loopAction_sq ha hb
  refine ⟨k, ?_, loopAction_ext (k2.trans s2.symm) (k1.trans s1.symm)⟩
  rw [imageMarking_mul, ← hk]
  refine isBraidingMove_imageMarking g ⟨_, hφ, rfl, rfl, ?_⟩
  show (marking.seams \ _) ∪ _ = _
  rw [image_comp (chart ∘ ρ), halfTwist_image_open]
  simp only [image_comp]

end AdditionalLemmas.Lego
