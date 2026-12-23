/-
The collar of the outgoing end of the glued cylinder.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Band
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.EmbeddedCollar

/-!
# The collar of the outgoing end

The top of the glued cylinder off the open caps is the glued surface.  It has a collar which is
straight in seam coordinates next to the rims and is that of the cylinder elsewhere.

## Main definitions

* `DefectTQFT.FRS.CapCharts.collarGerm`: the germ of the collar.

## Main results

* `DefectTQFT.FRS.CapCharts.exists_outCollar`: the collar.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Filter Manifold Function
open BordismB (cylinderOutCollar collarProfile)
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

open CapModel HalfAngle

namespace CapModel

theorem collarProfile_halfLineCoord_le (u : EuclideanHalfSpace 1) :
    collarProfile (halfLineCoord u) ≤ halfLineCoord u :=
  div_le_self (halfLineCoord_nonneg u) (by linarith [halfLineCoord_nonneg u])

end CapModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}

/-- Off the closed caps the map of a folded surface is a local diffeomorphism. -/
theorem IsFolded.isLocalDiffeomorphAt (hf : IsFolded P glue) {s : S.surface.carrier}
    (hs : s ∉ P.closedCaps) : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ glue s := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ (hf.smooth s hs).2.bijective_mfderiv
  filter_upwards [P.isCompact_closedCaps.isClosed.isOpen_compl.mem_nhds hs] with y hy
  exact (hf.smooth y hy).1

namespace CapCharts

variable (K : CapCharts P glue)

/-- The projection is a local diffeomorphism off the closed caps on top. -/
theorem isLocalDiffeomorphAt_glued {a : Icc (0 : ℝ) 1 × S.surface.carrier}
    (ha : a ∈ P.cylDomain) :
    letI := K.chartedSpace
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ P.glued a := by
  let := K.chartedSpace
  have hv := isLocalDiffeomorph_subtype_val (I := (𝓡∂ 1).prod (𝓡 2)) (n := ∞) P.cylDomain
    ⟨a, ha⟩
  have hi := isLocalDiffeomorphAt_inl (I := (𝓡∂ 1).prod (𝓡 2)) (n := ∞)
    (M' := Sheets (Fin P.num) (discDomain K.width) ⊕ Sheets (Fin P.num) (seamDomain K.width))
    (⟨a, ha⟩ : P.cylDomain)
  have hqi : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (P.glued ∘ Subtype.val) (⟨a, ha⟩ : P.cylDomain) :=
    IsLocalDiffeomorphAt.comp _ _ hi (K.isLocalDiffeomorph_cover _)
  exact isLocalDiffeomorphAt_of_comp_right hv hqi

/-- The seam coordinate map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_seamQ {i : Fin P.num} {x : Model} (hx : x ∈ seamDomain K.width) :
    letI := K.chartedSpace
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (K.seamQ i) x := by
  let := K.chartedSpace
  set w : Sheets (Fin P.num) (seamDomain K.width) := Sheets.mk i ⟨x, hx⟩
  have hin : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (fun z => (Sum.inr (Sum.inr z) : K.Pieces)) w :=
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_inr w) (isLocalDiffeomorphAt_inr _)
  refine isLocalDiffeomorphAt_of_comp_right (ψ := K.seamQ i) (j := sheetPoint) (w := w)
    (isLocalDiffeomorph_sheetPoint _ w) (isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ hin (K.isLocalDiffeomorph_cover _)) ?_)
  filter_upwards [eventually_index_eq w] with z hz
  show K.seamQ (Sheets.index z) (sheetPoint z) = K.seamQ i (sheetPoint z)
  rw [hz]
  rfl

variable {η : ℝ} (hη : 0 < η) (hf : IsFolded P glue)

/-- The bands of half width, in the glued surface. -/
def innerBand (η : ℝ) : Set T.surface.carrier :=
  ⋃ i, (fun x : S2 => K.rim i (spacePoint x)) '' {x | |(spacePoint x).2.2| ≤ η / 2}

theorem mem_innerBand_iff {t : T.surface.carrier} :
    t ∈ K.innerBand η ↔
      ∃ a : Fin P.num × S2, |(spacePoint a.2).2.2| ≤ η / 2 ∧ K.rim a.1 (spacePoint a.2) = t := by
  simp only [innerBand, mem_iUnion, mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨i, x, h⟩ => ⟨(i, x), h⟩, fun ⟨⟨i, x⟩, h⟩ => ⟨i, x, h⟩⟩

open Classical in
/-- The germ of the collar: straight over the bands, vertical elsewhere. -/
def collarGerm (p : EuclideanHalfSpace 1 × T.surface.carrier) : P.Glued :=
  if hb : ∃ a : Fin P.num × S2,
      |(spacePoint a.2).2.2| ≤ η / 2 ∧ K.rim a.1 (spacePoint a.2) = p.2
  then K.seamQ hb.choose.1 (collarShape hη (p.1, bandPlane (spacePoint hb.choose.2)))
  else P.glued (cylinderOutCollar _ (p.1, topPreimage hf p.2))

include K in
theorem topPreimage_glue {s : S.surface.carrier} (hs : s ∉ P.closedCaps) :
    topPreimage hf (glue s) = s := by
  have hso : s ∉ P.openCaps := fun h => hs (P.openCaps_subset_closedCaps h)
  exact (congrArg Prod.snd (P.eq_of_mem_cylDomain (b := atTop (topPreimage hf (glue s)))
    (show atTop s ∈ P.cylDomain from fun h => hs h.2) (K.topEnd_glue hf hso).symm)).symm

include K in
/-- On a band away from its middle the collar is vertical in both readings. -/
theorem seamQ_collarShape {i : Fin P.num} {b : Bool} {p : ℝ × ℝ × ℝ} (hη1 : η ≤ K.width)
    (hp : p ∈ roundSphere) (hb : side b * p.2.2 ≤ 0) (h1 : η / 2 ≤ |p.2.2|)
    (h2 : |p.2.2| ≤ 3 * η / 4) {u : EuclideanHalfSpace 1} (hu : halfLineCoord u < η / 8) :
    K.seamQ i (collarShape hη (u, bandPlane p)) =
      P.glued (cylinderOutCollar _ (u, P.cap i b p)) := by
  have hpw : p ∈ equatorialAnnulus K.width := ⟨hp, by show |p.2.2| < K.width; linarith⟩
  have hz : |p.2.2| < 1 := by linarith [K.width_le_half]
  have hp' := equatorialAnnulus_subset_sphereCap _ b hpw
  have hm := K.cap_mem i b p hp'
  obtain ⟨hn, hd⟩ := norm_bandPlane hp hz
  have hh : K.height i b (P.cap i b p) = -|p.2.2| := by
    rw [K.height_cap hp', ← abs_side_mul b p.2.2, abs_of_nonpos hb, neg_neg]
  have ht : 1 - ((cylinderOutCollar _ (u, P.cap i b p)).1 : ℝ) =
      collarProfile (halfLineCoord u) := by
    rw [BordismB.cylinderOutCollar_fst, sub_sub_cancel]
  have hP0 := BordismB.collarProfile_nonneg (halfLineCoord_nonneg u)
  have hz' : cylinderOutCollar _ (u, P.cap i b p) ∈ K.seamZone i b := by
    refine ⟨hm.1, ?_⟩
    show radius (K.height i b (P.cap i b p), 1 - _) < K.width
    rw [hh, ht, radius, Real.sqrt_lt' K.width_mem.1]
    nlinarith [abs_nonneg p.2.2, collarProfile_halfLineCoord_le u]
  obtain ⟨e1, e2, e3, -⟩ := K.seamInv_mem hz'
  have e : collarShape hη (u, bandPlane p) =
      K.seamInv i b (cylinderOutCollar _ (u, P.cap i b p)) := by
    rw [collarShape_eq hη (b := b) (by rw [hn, sub_sub_cancel_left]; linarith)
      (by rw [hn, sub_sub_cancel_left, abs_neg]; exact h1)
      (by rw [hn, sub_sub_cancel_left, abs_neg]; exact h2), seamInv, ht,
      show (cylinderOutCollar _ (u, P.cap i b p)).2 = P.cap i b p from rfl, hh, hm.2]
    simp only [hn, sub_sub_cancel_left, abs_neg]
    rw [← hn, hd]
  rw [e, K.seamQ_eq e1 e2, e3]

theorem collarGerm_band (hη1 : η ≤ K.width) {i : Fin P.num} {x : S2}
    (hx : |(spacePoint x).2.2| < 3 * η / 4) {u : EuclideanHalfSpace 1}
    (hu : halfLineCoord u < η / 8) :
    K.collarGerm hη hf (u, K.rim i (spacePoint x)) =
      K.seamQ i (collarShape hη (u, bandPlane (spacePoint x))) := by
  have hxw : |(spacePoint x).2.2| < K.width := by linarith
  simp only [collarGerm]
  split_ifs with hb
  · obtain ⟨h1, h2⟩ := hb.choose_spec
    obtain ⟨e1, e2⟩ := K.band_injective hf (by linarith) hxw h2
    rw [e1, e2]
  · have hp := spacePoint_mem_roundSphere x
    have hhi : η / 2 < |(spacePoint x).2.2| := not_le.1 fun hle => hb ⟨(i, x), hle, rfl⟩
    obtain ⟨b, hb'⟩ := exists_side_mul_nonneg (-(spacePoint x).2.2)
    rw [mul_neg, neg_nonneg] at hb'
    have hpw : spacePoint x ∈ equatorialAnnulus K.width := ⟨hp, hxw⟩
    have hcap : P.cap i b (spacePoint x) ∉ P.closedCaps := by
      have hp' := equatorialAnnulus_subset_sphereCap _ b hpw
      rw [K.mem_closedCaps_iff (K.cap_mem i b _ hp').1, K.height_cap hp', not_le]
      refine lt_of_le_of_ne hb' fun h => ?_
      have := eq_zero_of_side_mul_eq_zero h
      rw [this, abs_zero] at hhi
      linarith
    rw [K.seamQ_collarShape hη hη1 hp hb' hhi.le hx.le hu, ← K.glue_cap i b _ hpw hb',
      K.topPreimage_glue hf hcap]

theorem collarGerm_zero (hη1 : η ≤ K.width) (t : T.surface.carrier) :
    K.collarGerm hη hf (halfLineMk 0, t) = topEnd hf t := by
  simp only [collarGerm]
  split_ifs with hb
  · obtain ⟨h1, h2⟩ := hb.choose_spec
    set a := hb.choose
    have hpw : spacePoint a.2 ∈ equatorialAnnulus K.width :=
      ⟨spacePoint_mem_roundSphere _, by show |(spacePoint a.2).2.2| < K.width; linarith⟩
    have hz : |(spacePoint a.2).2.2| < 1 := by linarith [K.width_le_half]
    rw [collarShape_zero hη (bandPlane_ne_zero hpw.1 hz), ← h2, K.topEnd_rim hf hpw]
    rfl
  · refine congrArg P.glued (Prod.ext (Subtype.ext ?_) rfl)
    rw [BordismB.cylinderOutCollar_fst, halfLineCoord_mk_of_nonneg le_rfl,
      BordismB.collarProfile_zero, sub_zero]
    rfl

theorem isClosed_innerBand
    (hband : ∀ i, ∀ x : S2, |(spacePoint x).2.2| < η →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (K.rim i ∘ spacePoint) x) (hη : 0 < η) :
    IsClosed (K.innerBand η) := by
  refine (isCompact_iUnion fun i => IsCompact.image_of_continuousOn ?_ fun x hx => ?_).isClosed
  · exact (isClosed_le contMDiff_spacePoint.continuous.snd.snd.abs continuous_const).isCompact
  · exact (hband i x (lt_of_le_of_lt hx (by linarith))).contMDiffAt.continuousAt.continuousWithinAt

/-- Off the bands the germ is vertical, in the coordinates of a local inverse of `glue`. -/
theorem collarGerm_outer
    (hband : ∀ i, ∀ x : S2, |(spacePoint x).2.2| < η →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (K.rim i ∘ spacePoint) x)
    {t : T.surface.carrier} (ht : t ∉ K.innerBand η) :
    ∃ s, s ∉ P.closedCaps ∧ glue s = t ∧ ∀ hs : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ glue s,
      hs.localInverse t = s ∧
      ∀ᶠ p in 𝓝 ((halfLineMk 0, t) : EuclideanHalfSpace 1 × T.surface.carrier),
        K.collarGerm hη hf p = P.glued (cylinderOutCollar _ (p.1, hs.localInverse p.2)) := by
  obtain ⟨hso, hst⟩ := (hf.surj t).choose_spec
  set s := (hf.surj t).choose
  have hsc : s ∉ P.closedCaps := fun hc => by
    obtain ⟨i, b, p, hp, hps⟩ := P.exists_of_mem_closedCaps hc
    have hz : p.2.2 = 0 := by
      by_contra hn
      exact hso (ArcPairs.openCaps_iff.2 ⟨i, b, p, hp, hn, hps⟩)
    refine ht ((K.mem_innerBand_iff).2 ⟨(i, ofSpace p), ?_, ?_⟩)
    · rw [spacePoint_ofSpace hp.1, hz, abs_zero]
      positivity
    · rw [spacePoint_ofSpace hp.1, ← hst, ← hps]
      exact (K.glue_cap i b p ⟨hp.1, by rw [hz, abs_zero]; exact K.width_mem.1⟩
        (by simp [hz])).symm
  refine ⟨s, hsc, hst, fun hs => ?_⟩
  have h0 : hs.localInverse t = s := by
    rw [← hst]
    exact hs.localInverse_left_inv hs.localInverse_mem_target
  refine ⟨h0, ?_⟩
  have hc : ContinuousAt hs.localInverse t := hst ▸ hs.localInverse_contMDiffAt.continuousAt
  have hr : ∀ᶠ t' in 𝓝 t, glue (hs.localInverse t') = t' :=
    hst ▸ hs.localInverse_eventuallyEq_right
  have hn : ∀ᶠ t' in 𝓝 t, hs.localInverse t' ∉ P.closedCaps :=
    hc.eventually (P.isCompact_closedCaps.isClosed.isOpen_compl.eventually_mem
      (show hs.localInverse t ∈ P.closedCapsᶜ by rw [h0]; exact hsc))
  have hout : ∀ᶠ t' in 𝓝 t, t' ∉ K.innerBand η :=
    (K.isClosed_innerBand hband hη).isOpen_compl.eventually_mem ht
  have hev := (hr.and (hn.and hout))
  refine ((continuous_snd.tendsto (halfLineMk 0, t)).eventually hev).mono fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := hp
  rw [collarGerm, dif_neg (fun hb => h3 (K.mem_innerBand_iff.2 hb))]
  have e : topPreimage hf p.2 = hs.localInverse p.2 := by
    conv_lhs => rw [← h1]
    exact K.topPreimage_glue hf h2
  rw [e]

/-- The germ is a local diffeomorphism along the boundary. -/
theorem isLocalDiffeomorphAt_collarGerm (hη1 : η ≤ K.width)
    (hband : ∀ i, ∀ x : S2, |(spacePoint x).2.2| < η →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (K.rim i ∘ spacePoint) x) (t : T.surface.carrier) :
    letI := K.chartedSpace
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (K.collarGerm hη hf)
      (halfLineMk 0, t) := by
  let := K.chartedSpace
  by_cases ht : t ∈ K.innerBand η
  · obtain ⟨⟨i, x⟩, hx, rfl⟩ := K.mem_innerBand_iff.1 ht
    simp only at hx
    have hx34 : |(spacePoint x).2.2| < 3 * η / 4 := by linarith
    have hR := hband i x (by linarith)
    have hz : |(spacePoint x).2.2| < 1 := by linarith [K.width_le_half]
    have hj : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
        (Prod.map id (K.rim i ∘ spacePoint)) ((halfLineMk 0, x) : EuclideanHalfSpace 1 × S2) :=
      IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph _) hR
    have hb : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
        (Prod.map id (bandPlane ∘ spacePoint)) ((halfLineMk 0, x) : EuclideanHalfSpace 1 × S2) :=
      IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph _)
        (isLocalDiffeomorphAt_bandPlane hz)
    have hne := bandPlane_ne_zero (spacePoint_mem_roundSphere x) hz
    have hS : collarShape hη (halfLineMk 0, bandPlane (spacePoint x)) ∈ seamDomain K.width := by
      rw [collarShape_zero hη hne]
      exact K.bandCoord_mem ⟨spacePoint_mem_roundSphere x, by
        show |(spacePoint x).2.2| < K.width; linarith⟩
    have hcomp := IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ hb (isLocalDiffeomorphAt_collarShape hη hne))
      (K.isLocalDiffeomorphAt_seamQ (i := i) hS)
    refine isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := K.collarGerm hη hf)
      (j := Prod.map id (K.rim i ∘ spacePoint))
      (w := ((halfLineMk 0, x) : EuclideanHalfSpace 1 × S2)) hj hcomp ?_
    filter_upwards [prod_mem_nhds
      ((isOpen_Iio.preimage continuous_halfLineCoord).mem_nhds
        (show halfLineCoord (halfLineMk 0) ∈ Iio (η / 8) by
          rw [halfLineCoord_mk_of_nonneg le_rfl]; exact div_pos hη (by norm_num)))
      ((isOpen_lt contMDiff_spacePoint.continuous.snd.snd.abs continuous_const).mem_nhds hx34)]
      with p hp
    exact K.collarGerm_band hη hf hη1 hp.2 hp.1
  · obtain ⟨s, hsc, hst, hall⟩ := K.collarGerm_outer hη hf hband ht
    have hs := hf.isLocalDiffeomorphAt hsc
    obtain ⟨h0, hev⟩ := hall hs
    have hinv : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ hs.localInverse t :=
      hst ▸ hs.localInverse_isLocalDiffeomorphAt
    have hP : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
        (Prod.map id hs.localInverse)
        ((halfLineMk 0, t) : EuclideanHalfSpace 1 × T.surface.carrier) :=
      IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph _) hinv
    have hmem : cylinderOutCollar S.surface.carrier (halfLineMk 0, hs.localInverse t) ∈
        P.cylDomain := by
      rintro ⟨-, h⟩
      exact hsc (by rwa [BordismB.cylinderOutCollar_snd, h0] at h)
    have hcomp := IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ hP
        (BordismB.isLocalDiffeomorph_cylinderOutCollar (I := 𝓡 2) _))
      (K.isLocalDiffeomorphAt_glued hmem)
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq hcomp (hev.mono fun p hp => hp.symm)

theorem collarGerm_reverses_outer
    (hband : ∀ i, ∀ x : S2, |(spacePoint x).2.2| < η →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (K.rim i ∘ spacePoint) x) {t : T.surface.carrier}
    (ht : t ∉ K.innerBand η) :
    letI := K.chartedSpace
    haveI := K.isManifold_one
    (BordismB.halfLine.prod T.surface.orientation).PreservesAt (-K.orientation)
      (K.collarGerm hη hf) (halfLineMk 0, t) := by
  let := K.chartedSpace
  have := K.isManifold
  have := K.isManifold_one
  obtain ⟨s, hsc, hst, hall⟩ := K.collarGerm_outer hη hf hband ht
  have hs := hf.isLocalDiffeomorphAt hsc
  obtain ⟨h0, hev⟩ := hall hs
  have hinv : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ hs.localInverse t :=
    hst ▸ hs.localInverse_isLocalDiffeomorphAt
  have hio : T.surface.orientation.PreservesAt S.surface.orientation hs.localInverse t := by
    rw [← hst]
    refine Orientation.PreservesAt.of_comp_right (hf.smooth s hsc).2
      ((Orientation.preservesAt_id _ _).congr_of_eventuallyEq
        hs.localInverse_eventuallyEq_left.symm)
      (by rw [hst]; exact hinv.contMDiffAt.mdifferentiableAt (by simp))
      ((hf.smooth s hsc).1.mdifferentiableAt (by simp))
  have hP : (BordismB.halfLine.prod T.surface.orientation).PreservesAt
      (BordismB.halfLine.prod S.surface.orientation) (Prod.map id hs.localInverse)
      ((halfLineMk 0, t) : EuclideanHalfSpace 1 × T.surface.carrier) :=
    Orientation.PreservesAt.prodMap (Orientation.preservesAt_id _ _) hio mdifferentiableAt_id
      (hinv.contMDiffAt.mdifferentiableAt (by simp))
  set a := cylinderOutCollar S.surface.carrier (halfLineMk 0, hs.localInverse t)
  have hC : (BordismB.halfLine.prod S.surface.orientation).PreservesAt
      (-((Orientation.icc 0 1).prod S.surface.orientation))
      (cylinderOutCollar S.surface.carrier) (halfLineMk 0, hs.localInverse t) :=
    Orientation.preserves_iff_forall_preservesAt.1
      (BordismB.reverses_cylinderOutCollar S.surface.orientation) _
  have hmem : a ∉ P.seam := by
    rintro ⟨-, hr⟩
    refine hsc ?_
    simp only [mem_preimage, ArcPairs.rims, mem_iUnion, mem_image, mem_ofPred_eq] at hr
    obtain ⟨i, b, p, ⟨hp, -⟩, hps⟩ := hr
    rw [BordismB.cylinderOutCollar_snd, h0] at hps
    rw [← show P.cap i b p = s from hps]
    exact P.cap_mem_closedCaps i hp
  obtain ⟨hqs, hqo⟩ := K.contMDiffAt_glued_and_preservesAt hmem
  have hCd := (BordismB.isLocalDiffeomorph_cylinderOutCollar (I := 𝓡 2)
    ((halfLineMk 0, hs.localInverse t) :
      EuclideanHalfSpace 1 × S.surface.carrier)).contMDiffAt.mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hPd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2))
      (Prod.map id hs.localInverse)
      ((halfLineMk 0, t) : EuclideanHalfSpace 1 × T.surface.carrier) :=
    MDifferentiableAt.prodMap mdifferentiableAt_id (hinv.contMDiffAt.mdifferentiableAt (by simp))
  have h1 := Orientation.PreservesAt.comp (x := (halfLineMk 0, hs.localInverse t)) hqo.neg_neg hC
    (hqs.mdifferentiableAt (by simp)) hCd
  refine (Orientation.PreservesAt.comp (f := Prod.map id hs.localInverse)
    (x := ((halfLineMk 0, t) : EuclideanHalfSpace 1 × T.surface.carrier)) h1 hP
    (MDifferentiableAt.comp (g := P.glued) (f := cylinderOutCollar S.surface.carrier)
      ((halfLineMk 0, hs.localInverse t) : EuclideanHalfSpace 1 × S.surface.carrier)
      (hqs.mdifferentiableAt (by simp)) hCd) hPd).congr_of_eventuallyEq ?_
  exact hev.mono fun p hp => hp.symm

theorem collarGerm_reverses (hη1 : η ≤ K.width)
    (hband : ∀ i, ∀ x : S2, |(spacePoint x).2.2| < η →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (K.rim i ∘ spacePoint) x) (t : T.surface.carrier) :
    letI := K.chartedSpace
    haveI := K.isManifold_one
    (BordismB.halfLine.prod T.surface.orientation).PreservesAt (-K.orientation)
      (K.collarGerm hη hf) (halfLineMk 0, t) := by
  let := K.chartedSpace
  have := K.isManifold_one
  by_cases ht : t ∈ K.innerBand η
  swap
  · exact K.collarGerm_reverses_outer hη hf hband ht
  obtain ⟨⟨i, x⟩, hx, rfl⟩ := K.mem_innerBand_iff.1 ht
  simp only at hx
  set B := (fun y : S2 =>
    ((halfLineMk 0, K.rim i (spacePoint y)) : EuclideanHalfSpace 1 × T.surface.carrier)) ''
      {y | |(spacePoint y).2.2| < min (3 * η / 4) 1}
  have hB : _root_.IsPreconnected B := (isPreconnected_band (3 * η / 4)).image _ fun y hy =>
    (continuousAt_const.prodMk (hband i y ((lt_of_lt_of_le hy (min_le_left _ _)).trans
      (by linarith))).contMDiffAt.continuousAt).continuousWithinAt
  have hone : 5 * η / 8 < 1 := by linarith [K.width_le_half]
  set p₀ : ℝ × ℝ × ℝ := (√(1 - (5 * η / 8) ^ 2), 0, 5 * η / 8)
  have hp₀ : p₀ ∈ roundSphere := by
    show √(1 - (5 * η / 8) ^ 2) ^ 2 + (0 : ℝ) ^ 2 + (5 * η / 8) ^ 2 = 1
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  have hzx : |(spacePoint (ofSpace p₀)).2.2| = 5 * η / 8 := by
    rw [spacePoint_ofSpace hp₀]
    exact abs_of_pos (show 0 < 5 * η / 8 by linarith)
  have hy₀ : (halfLineMk 0, K.rim i (spacePoint (ofSpace p₀))) ∈ B :=
    ⟨ofSpace p₀, by rw [mem_ofPred_eq, hzx]; exact lt_min (by linarith) hone, rfl⟩
  have hout : K.rim i (spacePoint (ofSpace p₀)) ∉ K.innerBand η := by
    intro h
    obtain ⟨⟨j, y⟩, hy, e⟩ := K.mem_innerBand_iff.1 h
    simp only at hy e
    obtain ⟨-, rfl⟩ := K.band_injective hf (by linarith) (by linarith) e
    linarith
  exact (K.collarGerm_reverses_outer hη hf hband hout).of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) hB (by rintro _ ⟨y, -, rfl⟩; exact
      K.isLocalDiffeomorphAt_collarGerm hη hf hη1 hband _) hy₀
    ⟨x, lt_of_le_of_lt hx (lt_min (by linarith) (by linarith [K.width_le_half])), rfl⟩

/-- The upper half of the glued cylinder. -/
def upperHalf (P : ArcPairs S) : Set P.Glued :=
  P.glued '' {a | (1 / 2 : ℝ) < a.1}

theorem isOpen_upperHalf : IsOpen (upperHalf P) := by
  refine P.isOpen_image_glued ?_
  have e : P.glued ⁻¹' upperHalf P = {a | (1 / 2 : ℝ) < a.1} := by
    ext a
    refine ⟨?_, fun h => mem_image_of_mem _ h⟩
    rintro ⟨c, hc, h⟩
    rcases P.glued_eq_iff.1 h with rfl | ⟨-, h1, -⟩
    · exact hc
    · show (1 / 2 : ℝ) < a.1
      rw [h1]
      norm_num
  rw [e]
  exact isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)

/-- **The collar of the outgoing end.** -/
theorem exists_outCollar (hf : IsFolded P glue) :
    letI := K.chartedSpace
    haveI := K.isManifold_one
    ∃ c : EuclideanHalfSpace 1 × T.surface.carrier → P.Glued,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ c ∧ Injective c ∧
      (BordismB.halfLine.prod T.surface.orientation).Preserves (-K.orientation) c ∧
      (∀ t, c (halfLineMk 0, t) = topEnd hf t) ∧ (∀ p, c p ∈ upperHalf P) ∧
      ∃ ε > (0 : ℝ), ∃ W : Set S.surface.carrier, IsOpen W ∧ Disjoint W P.closedCaps ∧
        (∀ s ∉ P.closedCaps, (∀ i b, s ∉ K.region i b) → s ∈ W) ∧
        ∀ s ∈ W, ∀ u, halfLineCoord u < ε →
          c (u, glue s) = P.glued (cylinderOutCollar _ (u, s)) := by
  let := K.chartedSpace
  have := K.isManifold
  have := K.isManifold_one
  obtain ⟨η, hη, hη1, hband⟩ := K.exists_bandWidth
  set c₀ := K.collarGerm hη hf
  have hloc := K.isLocalDiffeomorphAt_collarGerm hη hf hη1 hband
  set B : Set (EuclideanHalfSpace 1 × T.surface.carrier) := {halfLineMk 0} ×ˢ univ
  have hBeq : ∀ p ∈ B, p = (halfLineMk 0, p.2) := fun p hp => Prod.ext hp.1 rfl
  have hinjB : InjOn c₀ B := by
    intro p hp q hq h
    rw [hBeq p hp, hBeq q hq] at h
    replace h : K.collarGerm hη hf (halfLineMk 0, p.2) = K.collarGerm hη hf (halfLineMk 0, q.2) :=
      h
    rw [K.collarGerm_zero hη hf hη1, K.collarGerm_zero hη hf hη1] at h
    rw [hBeq p hp, hBeq q hq, K.topEnd_injective hf h]
  obtain ⟨U, hU, hUi⟩ := hinjB.exists_mem_nhdsSet (isCompact_singleton.prod isCompact_univ)
    (fun p hp => by rw [hBeq p hp]; exact (hloc p.2).contMDiffAt.continuousAt)
    (fun p hp => by rw [hBeq p hp]; exact (hloc p.2).exists_injOn)
  set O : Set (EuclideanHalfSpace 1 × T.surface.carrier) :=
    interior {p | IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ c₀ p ∧
      c₀ p ∈ upperHalf P}
  have hBO : B ⊆ O ∩ interior U := fun p hp => by
    refine ⟨mem_interior_iff_mem_nhds.2 ?_, subset_interior_iff_mem_nhdsSet.2 hU hp⟩
    rw [hBeq p hp]
    have h0 : c₀ (halfLineMk 0, p.2) ∈ upperHalf P := by
      show K.collarGerm hη hf _ ∈ _
      rw [K.collarGerm_zero hη hf hη1]
      exact ⟨_, show (1 / 2 : ℝ) < 1 by norm_num, rfl⟩
    have hu := (hloc p.2).contMDiffAt.continuousAt.eventually
      (isOpen_upperHalf.eventually_mem h0)
    obtain ⟨Φ, hx, hΦ⟩ := hloc p.2
    filter_upwards [Φ.open_source.mem_nhds hx, hu] with y hy hy'
    exact ⟨⟨Φ, hy, hΦ⟩, hy'⟩
  obtain ⟨u, v, hu, -, hSu, hSv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (isOpen_interior.inter isOpen_interior) hBO
  obtain ⟨ε, hε, hεu⟩ := exists_halfLineCoord_lt_subset hu (hSu rfl)
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := exists_contDiff_squeeze hε
  have hκ0 : κ 0 = 0 := hκid 0 (by positivity)
  have hκmono : StrictMono κ := strictMono_of_deriv_pos hκd
  have hκnn : ∀ t, 0 ≤ t → 0 ≤ κ t := fun t ht => hκ0 ▸ hκmono.monotone ht
  set sq : EuclideanHalfSpace 1 × T.surface.carrier → EuclideanHalfSpace 1 × T.surface.carrier :=
    Prod.map (halfLineMap κ) id
  have hsqmem : ∀ p, sq p ∈ O ∩ interior U := fun p =>
    huv ⟨hεu _ (by
      change halfLineCoord (halfLineMap κ p.1) < ε
      rw [halfLineCoord_map (hκnn _ (halfLineCoord_nonneg _))]
      exact hκlt _), hSv (mem_univ _)⟩
  have hsqid : ∀ p : EuclideanHalfSpace 1 × T.surface.carrier,
      halfLineCoord p.1 ≤ ε / 4 → sq p = p := fun p hp =>
    prodMap_halfLineMap_of_eq (hκid _ hp)
  have hLD : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (c₀ ∘ sq) := fun p =>
    IsLocalDiffeomorphAt.comp _ _
      (((isLocalDiffeomorph_halfLineMap_of_deriv_pos hκ hκd hκ0).prodMap
        (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞).isLocalDiffeomorph) p)
      (interior_subset (hsqmem p).1).1
  have hbottom : ∀ t, (c₀ ∘ sq) (halfLineMk 0, t) = topEnd hf t := fun t => by
    rw [Function.comp_apply, hsqid _ (by rw [halfLineCoord_mk_of_nonneg le_rfl]; positivity)]
    show K.collarGerm hη hf _ = _
    rw [K.collarGerm_zero hη hf hη1]
  refine ⟨c₀ ∘ sq, hLD, fun p q h => injective_prodMap_halfLineMap hκmono hκ0
    (hUi (interior_subset (hsqmem p).2) (interior_subset (hsqmem q).2) h), ?_, hbottom,
    fun p => (interior_subset (hsqmem p).1).2, ε / 4, by positivity,
    {s | s ∉ P.closedCaps ∧ glue s ∉ K.innerBand η}, ?_, ?_, ?_, ?_⟩
  · refine Orientation.preserves_iff_forall_preservesAt.2 fun q => ?_
    refine ((K.collarGerm_reverses hη hf hη1 hband q.2).congr_of_eventuallyEq ?_
      ).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        (isPreconnected_univ.image
          (fun t : ℝ => ((halfLineMk t, q.2) : EuclideanHalfSpace 1 × T.surface.carrier))
          (continuous_halfLineMk.prodMk continuous_const).continuousOn)
        (fun w _ => hLD w) ⟨0, mem_univ _, rfl⟩
        ⟨halfLineCoord q.1, mem_univ _, Prod.ext (halfLineMk_coord _) rfl⟩
    filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds (show halfLineCoord
        ((halfLineMk 0, q.2) : EuclideanHalfSpace 1 × T.surface.carrier).1 < ε / 4 by
          rw [halfLineCoord_mk_of_nonneg le_rfl]; positivity)] with w hw
    rw [Function.comp_apply, hsqid w (le_of_lt hw)]
  · have hc : ContinuousOn glue P.closedCapsᶜ := fun s hs =>
      (hf.smooth s hs).1.continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage P.isCompact_closedCaps.isClosed.isOpen_compl
      (K.isClosed_innerBand hband hη).isOpen_compl
  · exact disjoint_left.2 fun s hs => hs.1
  · refine fun s hs hr => ⟨hs, fun hin => ?_⟩
    obtain ⟨⟨i, x⟩, hx, e⟩ := K.mem_innerBand_iff.1 hin
    simp only at hx e
    obtain ⟨b, hb⟩ := exists_side_mul_nonneg (-(spacePoint x).2.2)
    rw [mul_neg, neg_nonneg] at hb
    have hpw : spacePoint x ∈ equatorialAnnulus K.width :=
      ⟨spacePoint_mem_roundSphere x, by show |(spacePoint x).2.2| < K.width; linarith⟩
    have hp' := equatorialAnnulus_subset_sphereCap _ b hpw
    rw [← K.glue_cap i b _ hpw hb] at e
    rcases K.eq_or_identified_of_glue_eq hf (K.cap_notMem_openCaps hp' hb)
      (fun h => hs (P.openCaps_subset_closedCaps h)) e with e' | e'
    · exact hr i b (e' ▸ (K.cap_mem i b _ hp').1)
    · exact hs e'.symm.mem_closedCaps
  · rintro s ⟨hs, hin⟩ w hw
    rw [Function.comp_apply, hsqid (w, glue s) hw.le]
    show K.collarGerm hη hf (w, glue s) = _
    rw [collarGerm, dif_neg (fun hb => hin (K.mem_innerBand_iff.2 hb)), K.topPreimage_glue hf hs]

end CapCharts

end DefectTQFT.FRS

end
