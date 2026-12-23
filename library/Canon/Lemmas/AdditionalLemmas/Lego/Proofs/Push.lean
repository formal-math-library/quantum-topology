/-
Moves of markings of a model of a piece carried to the surface.
-/
import Canon.Lemmas.BordismPresentation.Markings.Connected.PieceExtend
import Canon.Lemmas.BordismPresentation.Markings.Lego.SeamLoop
import Canon.Lemmas.AdditionalLemmas.Lego.Cells
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.ParallelCurves
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Turn

/-!
# Moves inside a piece

A model of a piece carries markings to markings.  It carries moves to moves of the same kind, up to
isotopy: for twists and S-moves the turn of an annulus in the model is a turn of an annulus in the
surface.  A twist about a curve parallel to a boundary circle of the model may become one about the
curve under that circle.

## Main results

* `AdditionalLemmas.Lego.IsInnerModel.leads_push`: moves go to moves.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Topology Surface BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

open Twist (annulus rotate band)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]
  {X : ESurface I S} {Z : ESurface I' Y}
  {M : Marking X} {U : Set S} {π : Y → S} {R R' : Marking Z}

/-- A turn in the model goes to a turn in the surface. -/
theorem IsTurn.push (hπ : IsInnerModel Z M U π) {ψ : ℂ → Y} {r m s : ℝ} {f : ℝ → ℝ} {c : Set Y}
    {t : Y → Y} (h : IsTurn Z ψ r m s f c t) :
    IsTurn X (π ∘ ψ) r m s f (π '' c) (IsInnerModel.extendMap U π t) := by
  have hfix : ∀ y ∈ I'.boundary Y, t y = y := fun y hy => h.apply_of_notMem y fun ⟨z, hz, e⟩ =>
    h.notMem_boundary z hz (e ▸ hy)
  have hop : {z : ℂ | r < ‖z - 0‖ ∧ ‖z - 0‖ < s} ⊆ annulus 0 r s := fun z hz => ⟨hz.1.le, hz.2.le⟩
  refine ⟨h.pos, h.lt_mid, h.mid_lt, hπ.model.continuous.comp_continuousOn h.continuousOn,
    hπ.model.injOn.comp h.injOn h.notMem_boundary, fun z hz =>
      notMem_boundary_of_isAdapted hπ.isAdapted (hπ.mapsTo_interior (h.notMem_boundary z hz)),
    fun z h₁ h₂ => ?_, by rw [image_comp, h.image_eq], h.continuous_angle, h.angle_inner,
    h.angle_outer, fun z hz => ?_, fun x hx => ?_⟩
  · exact (hπ.model.preserves_comp_iff (isOpen_openAnnulus 0 r s) (h.continuousOn.mono hop)
      (h.injOn.mono hop) ⟨h₁, h₂⟩ (h.notMem_boundary z (hop ⟨h₁, h₂⟩))).2 (h.preserves z h₁ h₂)
  · rw [comp_apply, hπ.extendMap_apply hfix, h.apply_eq z hz]
    rfl
  · by_cases hxU : x ∈ U
    · obtain ⟨y, -, rfl⟩ := hπ.image_eq.symm.subset hxU
      rw [hπ.extendMap_apply hfix, h.apply_of_notMem]
      rintro ⟨z, hz, rfl⟩
      exact hx ⟨z, hz, rfl⟩
    · exact IsInnerModel.extendMap_of_notMem _ hxU

variable [T2Space S] [T2Space Y]

/-- A left-handed Dehn twist of the model, up to isotopy, comes from one of the surface. -/
theorem exists_twist_extend (hπ : IsInnerModel Z M U π) {c : Set Y}
    {t : homeoGroup Z.orientation (∅ : Set Y)} (hc : Disjoint c (I'.boundary Y))
    (ht : IsLeftDehnTwist Z.orientation c (HomeoMod.mk t)) :
    ∃ (τ : homeoGroup X.orientation (∅ : Set S)) (t₀ : homeoGroup Z.orientation (∅ : Set Y)),
      IsLeftDehnTwist X.orientation (π '' c) (HomeoMod.mk τ) ∧ HomeoMod.mk t₀ = HomeoMod.mk t ∧
      (∀ y, (τ : S ≃ₜ S) (π y) = π ((t₀ : Y ≃ₜ Y) y)) ∧ ∀ x ∉ U, (τ : S ≃ₜ S) x = x := by
  have hbd : IsClosed (I'.boundary Y) :=
    ModelWithCorners.isClosed_boundary (I := I') (M := Y) (n := ∞) (by simp)
  obtain ⟨ψ, r, m, s, f, t₀, h, -, hmk⟩ :=
    exists_isTurn ht hbd.isOpen_compl hc.subset_compl_right disjoint_compl_left
  have hfix : (t₀ : Y ≃ₜ Y) ∈ Homeomorph.fixing (I'.boundary Y) := t₀.2.2.1
  obtain ⟨hτ, hl⟩ := IsTurn.isLeftDehnTwist (t := hπ.extend t₀ hfix) (h.push hπ)
  exact ⟨⟨_, hτ⟩, t₀, hl, hmk, fun y => hπ.extendMap_apply hfix y,
    fun x hx => IsInnerModel.extendMap_of_notMem _ hx⟩

/-- A left-handed Dehn twist of the model acts on markings inside the piece as a left-handed Dehn
twist of the surface. -/
theorem exists_twist_push (hπ : IsInnerModel Z M U π) {c : Set Y}
    {t : homeoGroup Z.orientation (∅ : Set Y)} (hc : Disjoint c (I'.boundary Y))
    (ht : IsLeftDehnTwist Z.orientation c (HomeoMod.mk t)) :
    ∃ τ : homeoGroup X.orientation (∅ : Set S),
      IsLeftDehnTwist X.orientation (π '' c) (HomeoMod.mk τ) ∧
      ∀ R : Marking Z, (imageMarking τ (hπ.push R)).toClass =
        (hπ.push (imageMarking t R)).toClass := by
  obtain ⟨τ, t₀, hτ, hmk, hin, hout⟩ := exists_twist_extend hπ hc ht
  refine ⟨τ, hτ, fun R => ?_⟩
  rw [← eq_imageMarking τ (hπ.isImage_push hin hout (isImage_imageMarking t₀ R))]
  exact hπ.toClass_push (toClass_imageMarking_of_mk_eq hmk R)

omit [FiniteDimensional ℝ E] in
/-- A curve which cobounds an annulus with a boundary circle of the model goes to one which cobounds
an annulus with the image of this circle. -/
theorem coboundAnnulus_push (hπ : IsInnerModel Z M U π) {c d : Set Y} (h : CoboundAnnulus c d)
    (hc : Disjoint c (I'.boundary Y)) (hd : IsBoundaryCircle I' d) :
    CoboundAnnulus (π '' c) (π '' d) := by
  have := Z.compactSpace
  obtain ⟨e, he, rfl, rfl⟩ := h
  have hone : ∀ p : Circle × unitInterval, e p ∈ I'.boundary Y → p.2 = 1 := fun p hp =>
    eq_one_of_mem_boundary Z.finrank_eq_two he hc hp
  refine ⟨π ∘ e, ((hπ.model.continuous.comp he.continuous).isClosedEmbedding fun p q h => ?_
    ).isEmbedding, image_comp π e _, image_comp π e _⟩
  refine he.injective ?_
  by_cases hp : e p ∈ I'.boundary Y
  · by_cases hq : e q ∈ I'.boundary Y
    · exact hπ.model.injOn_circle _ hd ⟨p, hone p hp, rfl⟩ ⟨q, hone q hq, rfl⟩ h
    · exact (hπ.eq_of_apply_eq hq h.symm).symm
  · exact hπ.eq_of_apply_eq hp h

/-- Moves of the model go to moves, up to isotopy. -/
theorem exists_rel_push (hπ : IsInnerModel Z M U π) {k : MoveKind} (h : k.Rel R R') :
    ∃ N N' : Marking X, N.toClass = (hπ.push R).toClass ∧ N'.toClass = (hπ.push R').toClass ∧
      k.Rel N N' := by
  cases k with
  | braiding => exact ⟨_, _, rfl, rfl, hπ.isBraidingMove_push h⟩
  | fusion => exact ⟨_, _, rfl, rfl, hπ.isFusionMove_push h⟩
  | twist =>
    obtain ⟨c, t, hc, ht, hi⟩ := h
    rw [eq_imageMarking t hi]
    rcases hc with hc | ⟨d, hd, hcd⟩
    · obtain ⟨τ, hτ, hτc⟩ := exists_twist_push hπ (R.disjoint_boundary c hc) ht
      exact ⟨hπ.push R, imageMarking τ (hπ.push R), rfl, hτc R,
        _, τ, Or.inl (Or.inr (mem_image_of_mem _ hc)), hτ, isImage_imageMarking τ _⟩
    obtain ⟨d', Γ, hΓ, -⟩ := exists_isParallelChart_toBoundary Z.finrank_eq_two ht hcd
      isOpen_univ (subset_univ d)
    have hcb : Disjoint c (I'.boundary Y) := disjoint_left.2 fun x hx => by
      obtain ⟨p, -, rfl⟩ := hΓ.image_zero.symm.subset hx
      exact hΓ.range_subset (mem_range_self p)
    obtain ⟨τ, hτ, hτc⟩ := exists_twist_push hπ hcb ht
    have hcd' := coboundAnnulus_push hπ hcd hcb hd
    rcases hπ.model.image_circle d hd with hk | hk
    · -- the circle lies over a curve of the marking, onto which the curve of the twist is pushed
      have hkM : π '' d ∈ M.curves := hk.1
      have hint : Disjoint (π '' c) (I.boundary S) := disjoint_left.2 (by
        rintro _ ⟨y, hy, rfl⟩
        exact notMem_boundary_of_isAdapted hπ.isAdapted
          (hπ.mapsTo_interior (disjoint_left.1 hcb hy)))
      obtain ⟨Γ', hΓ'⟩ := isParallelIn_of_coboundAnnulus X hcd' hint (M.disjoint_boundary _ hkM)
      obtain ⟨q, hq, hqc⟩ := exists_isIsotopy_carry X hΓ' disjoint_compl_left
      refine ⟨hπ.push R, imageMarking (q * τ * q⁻¹) (hπ.push R), rfl,
        (toClass_imageMarking_of_mk_eq ?_ _).trans (hτc R), π '' d, q * τ * q⁻¹, Or.inl (Or.inl hk),
        hqc ▸ isLeftDehnTwist_conj q hτ, isImage_imageMarking _ _⟩
      simp only [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq ⊢
      rw [hq, one_mul, inv_one, mul_one]
    · exact ⟨hπ.push R, imageMarking τ (hπ.push R), rfl, hτc R,
        _, τ, Or.inr ⟨_, hk, hcd'⟩, hτ, isImage_imageMarking τ _⟩
  | sMove =>
    obtain ⟨c, hc, φ, hφ, hhole, tc, tb, t, htc, htb, ht, hi⟩ := h
    have hV := subsingleton_points_inter hc
    have hb : Disjoint (φ '' Planar.longitude) (I'.boundary Y) :=
      disjoint_left.2 fun x hx => by
        rcases image_longitude_subset hφ.1 hhole hV hx with h | h
        · exact (mem_region.1 (subset_region hφ.1.2.2.1 h)).1
        · exact disjoint_left.1 (R.disjoint_boundary c hc) h
    obtain ⟨τc, hτc, hc'⟩ := exists_twist_push hπ (R.disjoint_boundary c hc) htc
    obtain ⟨τb, hτb, hb'⟩ := exists_twist_push hπ hb htb
    simp only [← markingClassImage_toClass] at hc' hb'
    set τ := τc * τb * τc with hτ
    have hN : imageMarking τ (imageMarking τ⁻¹ (hπ.push R)) = hπ.push R := by
      rw [← imageMarking_mul, mul_inv_cancel, imageMarking_one]
    refine ⟨hπ.push R, imageMarking τ⁻¹ (hπ.push R), rfl, ?_, π '' c,
      Or.inr (mem_image_of_mem _ hc), π ∘ φ, hπ.isStandardChart_comp hφ,
      fun a ha => by rw [image_comp, hhole a ha], τc, τb, τ, hτc, by rwa [image_comp], rfl, ?_⟩
    · have h₁ : (imageMarking τ (hπ.push R')).toClass = (hπ.push R).toClass := by
        have e : (imageMarking (tc * tb * tc) R').toClass = R.toClass := by
          rw [eq_imageMarking t hi]
          exact toClass_imageMarking_of_mk_eq ht.symm R'
        rw [← hπ.toClass_push e, hτ, imageMarking_mul, imageMarking_mul, imageMarking_mul,
          imageMarking_mul, ← hc', ← hb', ← hc']
        rfl
      rw [← markingClassImage_toClass, ← h₁, markingClassImage_toClass, ← imageMarking_mul,
        inv_mul_cancel, imageMarking_one]
    · conv_rhs => rw [← hN]
      exact isImage_imageMarking τ _

/-! ### Pieces -/

section Pieces

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space S] [T2Space Y]

/-- Markings of the model which agree outside a piece give such markings of the surface. -/
theorem agreeOutside_push [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hπ : IsInnerModel Z M U π) {V : Set Y} (h : Marking.AgreeOutside V R R') :
    Marking.AgreeOutside (π '' V) (hπ.push R) (hπ.push R') := by
  obtain ⟨hV, hV', hc, hp, hs⟩ := h
  have hVb : V ⊆ (I'.boundary Y)ᶜ := fun y hy => notMem_boundary_of_isAdapted hV hy
  have had : ∀ {Q : Marking Z}, Q.IsAdapted V → (hπ.push Q).IsAdapted (π '' V) :=
    fun {Q} ⟨D, hD, hcut⟩ => ⟨IsInnerModel.pushCurves M U π D,
      union_subset_union_right _ (image_mono hD), hπ.isCutComponent_image hD hcut⟩
  have hcur : ∀ Q : Marking Z, {c ∈ (hπ.push Q).curves | ¬ c ⊆ π '' V} =
      {c ∈ outer M U | ¬ c ⊆ π '' V} ∪ (fun c => π '' c) '' {c ∈ Q.curves | ¬ c ⊆ V} := fun Q => by
    have key : ∀ {c}, c ∈ Q.curves → (π '' c ⊆ π '' V ↔ c ⊆ V) := fun {c} hc =>
      ⟨fun h y hy => (hπ.apply_mem_image_iff hVb).1 (h (mem_image_of_mem π hy)), image_mono⟩
    ext c
    constructor
    · rintro ⟨hc | ⟨c, hc, rfl⟩, hcV⟩
      · exact Or.inl ⟨hc, hcV⟩
      · exact Or.inr ⟨c, ⟨hc, fun h => hcV (image_mono h)⟩, rfl⟩
    · rintro (⟨hc, hcV⟩ | ⟨c, ⟨hc, hcV⟩, rfl⟩)
      · exact ⟨Or.inl hc, hcV⟩
      · exact ⟨Or.inr ⟨c, hc, rfl⟩, fun h => hcV ((key hc).1 h)⟩
  have hpts : ∀ Q : Marking Z, (hπ.push Q).points \ π '' V =
      (M.points \ U) \ π '' V ∪ π '' (Q.points \ V) := fun Q => by
    show (M.points \ U ∪ π '' Q.points) \ π '' V = _
    rw [union_sdiff_distrib]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hyV⟩
      exact ⟨y, ⟨hy, fun h => hyV (mem_image_of_mem π h)⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyV⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, fun h => hyV ((hπ.apply_mem_image_iff hVb).1 h)⟩
  have hseam : ∀ Q : Marking Z, (hπ.push Q).seams \ seamsIn (hπ.push Q).seams (π '' V) =
      IsInnerModel.pushSeams M U π (Q.seams \ seamsIn Q.seams V) := fun Q => by
    have h := hπ.pushSeams_replace hVb Q.seams ∅
    rw [union_empty, image_empty, union_empty] at h
    exact h.symm
  refine ⟨had hV, had hV', ?_, ?_, ?_⟩
  · rw [hcur, hcur, hc]
  · rw [hpts, hpts, hp]
  · rw [hseam, hseam, hs]

/-- A piece of the model and its image have one type. -/
theorem isOfType_push (hπ : IsInnerModel Z M U π) {V : Set Y} (hV : R.IsAdapted V) {g b : ℕ}
    (h : IsOfType V g 0 b) : IsOfType (π '' V) g 0 b := by
  have hVb : V ⊆ (I'.boundary Y)ᶜ := fun y hy => notMem_boundary_of_isAdapted hV hy
  have hVo := isOpen_of_isAdapted hV
  let f : V → S := fun y => π y
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap (hπ.model.continuous.comp continuous_subtype_val)
      (fun a b e => Subtype.ext (hπ.model.injOn (hVb a.2) (hVb b.2) e)) fun O hO => ?_
    have h := hπ.isOpen_image (hVo.isOpenMap_subtype_val _ hO) (by
      rintro _ ⟨y, -, rfl⟩
      exact hVb y.2)
    rwa [← image_comp] at h
  have hr : range f = π '' V := by
    rw [image_eq_range]
  exact h.of_homeomorph (hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr))

end Pieces

end AdditionalLemmas.Lego
