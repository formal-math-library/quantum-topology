/-
Moves of a surface inside a piece come from moves of a model of the piece.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.HalfTwistChart
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.ChartSeams
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Nested
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Push

/-!
# Moves of a model from moves of the surface

## Main results

-/

open scoped Manifold ContDiff Topology
open Set Function Metric Surface BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

open Twist (annulus rotate rotate_mem_annulus)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]
  {X : ESurface I S} {Z : ESurface I' Y}
  {M : Marking X} {U : Set S} {π : Y → S} {R R' : Marking Z}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The piece goes continuously back to the interior of the model. -/
theorem exists_inverse (hπ : IsInnerModel Z M U π) :
    ∃ σ : S → Y, ContinuousOn σ U ∧ ∀ x ∈ U, π (σ x) = x := by
  obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent hπ.isCutComponent).nonempty
  have : Nonempty Y := ⟨(hπ.image_eq.symm.subset hx).choose⟩
  refine ⟨invFunOn π (I'.boundary Y)ᶜ, ?_, fun x hx => invFunOn_eq (hπ.image_eq.symm.subset hx)⟩
  have hbd : IsClosed (I'.boundary Y) :=
    ModelWithCorners.isClosed_boundary (I := I') (M := Y) (n := ∞) (by simp)
  refine (_root_.continuousOn_iff').2 fun O hO => ⟨π '' (O ∩ (I'.boundary Y)ᶜ),
    hπ.isOpen_image (hO.inter hbd.isOpen_compl) inter_subset_right, ?_⟩
  ext x
  constructor
  · rintro ⟨hxO, hx⟩
    have h := hπ.image_eq.symm.subset hx
    exact ⟨⟨_, ⟨hxO, invFunOn_mem h⟩, invFunOn_eq h⟩, hx⟩
  · rintro ⟨⟨y, ⟨hyO, hy⟩, rfl⟩, hx⟩
    refine ⟨?_, hx⟩
    show invFunOn π _ (π y) ∈ O
    rwa [← hπ.eq_of_apply_eq hy (invFunOn_eq (mem_image_of_mem π hy)).symm]

variable [T2Space Y]

/-- **Lifts of turns.**  A turn of an annulus inside the piece comes from a turn in the model. -/
theorem IsTurn.exists_lift (hπ : IsInnerModel Z M U π) {ψ : ℂ → S} {r m s : ℝ} {f : ℝ → ℝ}
    {c : Set S} {t : S → S} (h : IsTurn X ψ r m s f c t) (hU : MapsTo ψ (annulus 0 r s) U) :
    ∃ (ψ' : ℂ → Y) (t' : homeoGroup Z.orientation (∅ : Set Y)),
      IsTurn Z ψ' r m s f (π ⁻¹' c) (t' : Y ≃ₜ Y) ∧ ∀ x, IsInnerModel.extendMap U π t'.1 x = t x := by
  obtain ⟨σ, hσ, hπσ⟩ := exists_inverse hπ
  have hop : {z : ℂ | r < ‖z - 0‖ ∧ ‖z - 0‖ < s} ⊆ annulus 0 r s := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hπψ : ∀ z ∈ annulus 0 r s, π (σ (ψ z)) = ψ z := fun z hz => hπσ _ (hU hz)
  have hc : ContinuousOn (σ ∘ ψ) (annulus 0 r s) := hσ.comp h.continuousOn hU
  have hi : InjOn (σ ∘ ψ) (annulus 0 r s) := fun z hz w hw e => h.injOn hz hw <| by
    rw [← hπψ z hz, ← hπψ w hw]
    exact congrArg π e
  have hb : ∀ z ∈ annulus 0 r s, σ (ψ z) ∉ I'.boundary Y := fun z hz =>
    hπ.preimage_eq.subset (show π (σ (ψ z)) ∈ U from (hπψ z hz).symm ▸ hU hz)
  have hp : ∀ z, r < ‖z - 0‖ → ‖z - 0‖ < s → PreservesOrientationAt Z.orientation (σ ∘ ψ) z :=
    fun z h₁ h₂ => (hπ.model.preserves_comp_iff (isOpen_openAnnulus 0 r s) (hc.mono hop)
      (hi.mono hop) ⟨h₁, h₂⟩ (hb z (hop ⟨h₁, h₂⟩))).1 <| (h.preserves z h₁ h₂).congr <|
        Filter.eventuallyEq_of_mem ((isOpen_openAnnulus 0 r s).mem_nhds ⟨h₁, h₂⟩)
          fun w hw => (hπψ w (hop hw)).symm
  obtain ⟨t', -, happ, hid⟩ := exists_isLeftDehnTwist_carry Z 0 h.pos h.lt_mid h.mid_lt hc hi
    (fun z h₁ h₂ => isInteriorPoint_of_notMem_boundary (hb z (hop ⟨h₁, h₂⟩)))
    hp h.continuous_angle h.angle_inner h.angle_outer
  have hsph : sphere (0 : ℂ) m ⊆ annulus 0 r s := fun z hz => by
    rw [mem_sphere_iff_norm] at hz
    exact ⟨hz ▸ h.lt_mid.le, hz ▸ h.mid_lt.le⟩
  have hturn : IsTurn Z (σ ∘ ψ) r m s f (π ⁻¹' c) (t' : Y ≃ₜ Y) := by
    refine ⟨h.pos, h.lt_mid, h.mid_lt, hc, hi, hb, hp, ?_, h.continuous_angle, h.angle_inner,
      h.angle_outer, happ, hid⟩
    rw [← h.image_eq]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hπψ z (hsph hz)).symm⟩
    · rintro ⟨z, hz, e⟩
      exact ⟨z, hz, hπ.eq_of_apply_eq (hb z (hsph hz)) ((hπψ z (hsph hz)).trans e)⟩
  refine ⟨_, t', hturn, fun x => ?_⟩
  have h' := hturn.push hπ
  by_cases hx : x ∈ ψ '' annulus 0 r s
  · obtain ⟨z, hz, rfl⟩ := hx
    have e := h'.apply_eq z hz
    have hr : rotate 0 f z ∈ annulus 0 r s := rotate_mem_annulus _ hz
    rw [comp_apply, comp_apply, hπψ z hz, comp_apply, comp_apply, hπψ _ hr] at e
    rw [h.apply_eq z hz]
    exact e
  · rw [h.apply_of_notMem x hx]
    refine h'.apply_of_notMem x fun ⟨z, hz, e⟩ => hx ⟨z, hz, (hπψ z hz).symm.trans e⟩

variable [T2Space S]

/-- **Lifts of twists.**  A left-handed Dehn twist about a curve inside the piece acts on the markings
carried from the model as a left-handed Dehn twist of the model. -/
theorem exists_twist_lift (hπ : IsInnerModel Z M U π) {c : Set S}
    {t : homeoGroup X.orientation (∅ : Set S)} (hc : c ⊆ U)
    (ht : IsLeftDehnTwist X.orientation c (HomeoMod.mk t)) :
    ∃ t' : homeoGroup Z.orientation (∅ : Set Y),
      IsLeftDehnTwist Z.orientation (π ⁻¹' c) (HomeoMod.mk t') ∧
      ∀ R : Marking Z, (hπ.push (imageMarking t' R)).toClass =
        (imageMarking t (hπ.push R)).toClass := by
  obtain ⟨ψ, r, m, s, f, t₀, h, hU, hmk⟩ := exists_isTurn ht (isOpen_of_isAdapted hπ.isAdapted) hc
    (disjoint_left.2 fun x hx => notMem_boundary_of_isAdapted hπ.isAdapted hx)
  obtain ⟨ψ', t', h', he⟩ := h.exists_lift hπ hU
  obtain ⟨_, hl⟩ := h'.isLeftDehnTwist
  have hfix : (t' : Y ≃ₜ Y) ∈ Homeomorph.fixing (I'.boundary Y) := t'.2.2.1
  refine ⟨t', hl, fun R => ?_⟩
  rw [← toClass_imageMarking_of_mk_eq hmk]
  refine congrArg Marking.toClass (eq_imageMarking t₀ (hπ.isImage_push (t := t₀)
    (fun y => ?_) (fun x hx => ?_) (isImage_imageMarking t' R)))
  · rw [← he, hπ.extendMap_apply hfix]
  · rw [← he, IsInnerModel.extendMap_of_notMem _ hx]

/-! ### Charts -/

section Charts

open Surface.Planar

omit [T2Space S] [T2Space Y]

/-- The marking with the standard seams of a chart of the model is carried to one with the standard
seams of the composite chart. -/
theorem push_chartSeamMarking (hπ : IsInnerModel Z M U π) {ψ : ℂ → Y} {φ : ℂ → S}
    (hψ : IsPieceChart Z R.curves (R.points ∪ Z.markedPoints) 2 pantsHoles ψ)
    (ho : EqOn (π ∘ ψ) φ (openHoledDisc 2 pantsHoles)) (he : ∀ s ∈ standardSeams, EqOn (π ∘ ψ) φ s)
    {N : Marking X} (hc : N.curves = (hπ.push R).curves) (hp : N.points = (hπ.push R).points)
    (hs : N.seams =
      ((hπ.push R).seams \ seamsIn (hπ.push R).seams (φ '' openHoledDisc 2 pantsHoles)) ∪
        (fun s => φ '' s) '' standardSeams) : hπ.push (chartSeamMarking R hψ) = N := by
  refine Marking.ext hc.symm hp.symm (Eq.trans ?_ hs.symm)
  have hint : ψ '' openHoledDisc 2 pantsHoles ⊆ (I'.boundary Y)ᶜ := fun y hy =>
    (mem_region.1 (subset_region hψ.2.2.1 hy)).1
  refine (hπ.pushSeams_replace hint R.seams _).trans ?_
  rw [← image_comp, image_image, ho.image_eq]
  refine congrArg₂ _ rfl (image_congr fun s hs => ?_)
  rw [← image_comp]
  exact (he s hs).image_eq

/-- The curves of a carried marking inside the piece. -/
theorem preimage_curves (hπ : IsInnerModel Z M U π) (R : Marking Z) :
    (fun c => π ⁻¹' c) '' {c ∈ (hπ.push R).curves | c ⊆ U} = R.curves := by
  have e : ∀ c ∈ R.curves, π ⁻¹' (π '' c) = c := fun c hc => by
    ext y
    exact hπ.apply_mem_image_iff (IsInnerModel.curve_subset R hc)
  ext c
  constructor
  · rintro ⟨_, ⟨hc | ⟨c, hc, rfl⟩, hcU⟩, rfl⟩
    · exact absurd hcU hc.2
    · simpa only [e c hc] using hc
  · exact fun hc => ⟨π '' c, ⟨Or.inr ⟨c, hc, rfl⟩, image_subset_iff.2 fun y hy =>
      hπ.mapsTo_interior (IsInnerModel.curve_subset R hc hy)⟩, e c hc⟩

/-- The points of a carried marking inside the piece. -/
theorem preimage_points (hπ : IsInnerModel Z M U π) (R : Marking Z) :
    π ⁻¹' ((hπ.push R).points ∩ U) = R.points := by
  have hint : R.points ⊆ (I'.boundary Y)ᶜ := fun p hp => by
    obtain ⟨c, hc, hpc⟩ := R.points_subset hp
    exact IsInnerModel.curve_subset R hc hpc
  ext y
  constructor
  · rintro ⟨hy | hy, hyU⟩
    exacts [absurd hyU hy.2, (hπ.apply_mem_image_iff hint).1 hy]
  · exact fun hy => ⟨Or.inr (mem_image_of_mem π hy), hπ.mapsTo_interior (hint hy)⟩

/-- **Lifts of charts.**  A standard chart of a carried marking inside the piece comes from a standard
chart of the marking of the model. -/
theorem exists_standardChart_lift (hπ : IsInnerModel Z M U π) {φ : ℂ → S}
    (hφ : (hπ.push R).IsStandardChart φ) (hU : φ '' openHoledDisc 2 pantsHoles ⊆ U) :
    ∃ ψ : ℂ → Y, R.IsStandardChart ψ ∧ EqOn (π ∘ ψ) φ (holedDisc 2 pantsHoles) := by
  obtain ⟨ψ, hψ, -, he⟩ := hπ.exists_chart_lift (agreeOutside_self_push hπ R) hφ hU
  rw [preimage_curves hπ, preimage_points hπ] at hψ
  have h : chartSeamMarking R hψ = R := push_injective hπ <|
    push_chartSeamMarking hπ hψ (he.mono (openHoledDisc_subset 2 pantsHoles)) (fun s hs => he.mono
      (PantsModel.carrier_eq ▸ (PantsModel.seams_subset isPantsSeams_standardSeams hs).1)) rfl rfl (by
        rw [← hφ.2, sdiff_union_of_subset fun A hA => hA.1])
  exact ⟨ψ, h ▸ isStandardChart_chartSeamMarking hψ, he⟩

/-- **Lifts of braiding moves.**  A braiding move inside the piece to a carried marking comes from a
braiding move of the model. -/
theorem exists_braiding_lift (hπ : IsInnerModel Z M U π) {φ : ℂ → S} {N : Marking X}
    (hφ : (hπ.push R).IsStandardChart φ) (hU : φ '' openHoledDisc 2 pantsHoles ⊆ U)
    (hc : N.curves = (hπ.push R).curves) (hp : N.points = (hπ.push R).points) (hs : N.seams =
      ((hπ.push R).seams \ seamsIn (hπ.push R).seams (φ '' openHoledDisc 2 pantsHoles)) ∪
        (fun s => φ '' (halfTwist '' s)) '' standardSeams) :
    ∃ R' : Marking Z, R'.IsBraidingMove R ∧ hπ.push R' = N ∧ (R.IsStandard → R'.IsStandard) := by
  obtain ⟨ψ, hψ, he⟩ := exists_standardChart_lift hπ hφ hU
  have hψ' := ArbitrarySeams.isPieceChart_comp_halfTwist hψ.1
  refine ⟨chartSeamMarking R hψ', ⟨ψ, hψ, rfl, rfl, ?_⟩, push_chartSeamMarking hπ (φ := φ ∘ halfTwist)
    hψ' (fun z hz => he (openHoledDisc_subset 2 pantsHoles (halfTwist_mem_iff.2 hz)))
    (fun s hs z hz => he ?_) hc hp ?_, isStandard_chartSeamMarking hψ'⟩
  · show (R.seams \ seamsIn R.seams ((ψ ∘ halfTwist) '' openHoledDisc 2 pantsHoles)) ∪
      (fun s => (ψ ∘ halfTwist) '' s) '' standardSeams = _
    simp only [image_comp, halfTwist_image_open]
  · rcases (isPantsSeams_subset isPantsSeams_standardSeams hs).1 hz with h | h
    · exact openHoledDisc_subset 2 pantsHoles (halfTwist_mem_iff.2 h)
    · refine PantsModel.carrier_eq ▸ (PantsModel.vertices_subset ?_).1
      rw [PantsModel.vertices_eq] at h ⊢
      rcases h with rfl | rfl | rfl
      · rw [halfTwist_outerPoint]
        exact mem_insert _ _
      · rw [halfTwist_leftPoint]
        exact mem_insert_of_mem _ (mem_insert_of_mem _ rfl)
      · rw [halfTwist_rightPoint]
        exact mem_insert_of_mem _ (mem_insert _ _)
  · simp only [hs, image_comp, halfTwist_image_open]

end Charts

end AdditionalLemmas.Lego
