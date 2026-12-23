/-
Isotopies carry steps between standard markings to steps with the same label.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.StepLabels

/-!
# Images of steps under isotopies

An isotopy of a surface carries models of pieces to models of pieces, so it carries a walk inside a
piece to a walk inside the image of the piece which runs through the same classes.

## Main results

* `AdditionalLemmas.Lego.isInnerModel_image`: images of models.
* `AdditionalLemmas.Lego.InsideWalk.image`: images of walks inside pieces.
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]
  {X : ESurface I S} {Z : ESurface I' Y} {U V W : Set S} {π : Y → S}

/-- The image of the curves outside a piece. -/
theorem outer_imageMarking (h : homeoGroup X.orientation (∅ : Set S)) (M : Marking X) (U : Set S) :
    outer (imageMarking h M) ((h : S ≃ₜ S) '' U) = (fun c => (h : S ≃ₜ S) '' c) '' outer M U := by
  ext c
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hcU⟩
    exact ⟨c, ⟨hc, fun h' => hcU (image_mono h')⟩, rfl⟩
  · rintro ⟨c, ⟨hc, hcU⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hc, fun h' =>
      hcU ((image_subset_image_iff (h : S ≃ₜ S).injective).1 h')⟩

omit [FiniteDimensional ℝ E'] in
/-- **Images of models.**  A model of a piece followed by a homeomorphism fixing the boundary is a
model of the image of the piece. -/
theorem isInnerModel_image (h : homeoGroup X.orientation (∅ : Set S)) {M : Marking X}
    (hπ : IsInnerModel Z M U π) :
    IsInnerModel Z (imageMarking h M) ((h : S ≃ₜ S) '' U) ((h : S ≃ₜ S) ∘ π) := by
  have hm := hπ.model
  have hi := (h : S ≃ₜ S).injective
  refine ⟨⟨(h : S ≃ₜ S).continuous.comp hm.continuous, hi.comp_injOn hm.injOn, ?_, fun y hy => ?_,
    hm.finite_circles, hm.isSimpleClosedCurve, fun d hd => hi.comp_injOn (hm.injOn_circle d hd),
    fun d hd => ?_, fun y hy => ?_⟩, ?_⟩
  · rw [image_comp, outer_imageMarking]
    exact isCutComponent_image h hm.isCutComponent
  · obtain ⟨f, u, O, hO, hu, hc, hi, rfl, h₁, h₂⟩ := hm.preserves y hy
    refine ⟨f, u, O, hO, hu, hc, hi, rfl, h₁, PreservesOrientationAt.comp_homeomorph_interior h₂
      (hm.continuous.continuousAt.comp (hc.continuousAt (hO.mem_nhds hu)))
      (isInteriorPoint_of_isCutComponent hm.isCutComponent (mem_image_of_mem π hy)) h.2.1⟩
  · rw [image_comp, outer_imageMarking]
    refine (hm.image_circle d hd).imp (mem_image_of_mem _) fun hb => ?_
    rwa [image_eq_of_subset_boundary h (subset_boundary_of_isBoundaryCircle hb)]
  · exact (image_points_union h M.points).subset (mem_image_of_mem _ (hm.mapsTo hy))
  · rw [image_comp, hπ.image_eq]

/-- A marking of the model is carried to the image of the carried marking. -/
theorem push_image (h : homeoGroup X.orientation (∅ : Set S)) {M : Marking X}
    (hπ : IsInnerModel Z M U π) (R : Marking Z) :
    (isInnerModel_image h hπ).push R = imageMarking h (hπ.push R) := by
  refine Marking.ext ?_ ?_ ?_
  · show outer _ _ ∪ _ = _ '' (outer M U ∪ _)
    rw [outer_imageMarking, image_union, image_image]
    simp only [image_comp]
  · show (h : S ≃ₜ S) '' M.points \ _ ∪ _ = (h : S ≃ₜ S) '' (M.points \ U ∪ _)
    rw [image_union, image_sdiff (h : S ≃ₜ S).injective, image_comp]
  · show (fun A => (h : S ≃ₜ S) '' A) '' M.seams \ _ ∪ _ = _ '' (M.seams \ _ ∪ _)
    rw [image_union, image_sdiff (h : S ≃ₜ S).injective.image_injective, image_image]
    simp only [image_comp]
    rw [← seamsIn_image]
    rfl

variable {M N M' N' : StandardMarking X} {h : homeoGroup X.orientation (∅ : Set S)}

/-- An isotopy keeps the class of a standard marking. -/
theorem cls_eq_of_isIsotopy (hh : IsIsotopy h) (hM : M'.1 = imageMarking h M.1) : cls M = cls M' :=
  Subtype.ext ((toClass_imageMarking hh M.1).symm.trans (congrArg Marking.toClass hM.symm))

variable [T2Space S]

/-- **Images of walks.**  An isotopy carries a walk inside a piece to one through the same classes
inside the image of the piece. -/
theorem InsideWalk.image (hh : IsIsotopy h) {p : (Surface.legoGraph X).Walk (cls M) (cls N)}
    (hp : InsideWalk W M N p) (hM : M'.1 = imageMarking h M.1) (hN : N'.1 = imageMarking h N.1) :
    InsideWalk ((h : S ≃ₜ S) '' W) M' N'
      (p.copy (cls_eq_of_isIsotopy hh hM) (cls_eq_of_isIsotopy hh hN)) := by
  induction hp generalizing M' N' with
  | nil M =>
    obtain rfl : M' = N' := Subtype.ext (hM.trans hN.symm)
    rw [Walk.copy_nil]
    exact .nil _
  | @append M N P p q _ _ ihp ihq =>
    let Q : StandardMarking X := ⟨imageMarking h N.1, isStandard_imageMarking h N.2⟩
    rw [← Walk.append_copy_copy (hv := cls_eq_of_isIsotopy (M' := Q) hh rfl)]
    exact .append (ihp hM rfl) (ihq rfl hN)
  | @model V hVW hV Y _ _ _ _ Z π M₀ hπ hM₀ R R' p =>
    have hπ' := isInnerModel_image h hπ
    have hM₀' := isStandard_imageMarking h hM₀
    have hR : ∀ R : StandardMarking Z, pushStd hπ' hM₀' R =
        ⟨imageMarking h (pushStd hπ hM₀ R).1, isStandard_imageMarking h (pushStd hπ hM₀ R).2⟩ :=
      fun R => Subtype.ext (push_image h hπ R.1)
    refine .of_runsThrough (image_mono hVW) (isMovePiece_image (h : S ≃ₜ S) hV) hπ' hM₀' p
      ((hR R).trans (Subtype.ext hM.symm)) ((hR R').trans (Subtype.ext hN.symm)) ?_
    have hc : pushClass hπ' hM₀' = pushClass hπ hM₀ := by
      funext a
      obtain ⟨_, R, rfl, hR'⟩ := a
      exact (congrArg cls (hR ⟨R, hR'⟩)).trans
        (cls_eq_of_isIsotopy (M := pushStd hπ hM₀ ⟨R, hR'⟩) hh rfl).symm
    rw [hc]
    exact ((runsThrough_support p).mapWalk fun _ _ h =>
      length_stepWalk_le (near_push hπ hM₀ h)).copy _ _

variable {g n : ℕ} {Γ : Type*} [Group Γ] {θ : StandardMarkingClass X → StandardMarkingClass X → Γ}
  (hθ : IsFlat θ) (h4 : IsSimplyConnectedType 0 4) (hS : IsOfType S g n 0)
include hθ h4 hS

/-- An isotopy carries a step to one with the same label. -/
theorem IsFlat.stepLabel_image (hh : IsIsotopy h) (hV : Marking.IsMovePiece V)
    (hMN : Marking.AgreeOutside V M.1 N.1) (hM : M'.1 = imageMarking h M.1)
    (hN : N'.1 = imageMarking h N.1) : stepLabel θ M' N' = stepLabel θ M N := by
  obtain ⟨p, hp⟩ := exists_insideWalk hS hV hMN
  rw [← hθ.walkLabel_eq_stepLabel h4 hS hV hMN hp, ← hθ.walkLabel_eq_stepLabel h4 hS
    (isMovePiece_image (h : S ≃ₜ S) hV) (hM ▸ hN ▸ agreeOutside_imageMarking h hMN)
    (hp.image hh hM hN), walkLabel_copy]

/-- An isotopy inside a place of moves leads from a marking to its image by a step with the label
`1`. -/
theorem IsFlat.stepLabel_eq_one (hV : Marking.IsMovePiece V) (hM : M.1.IsAdapted V) {f : S ≃ₜ S}
    (hf : Homeomorph.IsotopicThrough (Homeomorph.fixing Vᶜ) f 1) (hN : Marking.IsImage f M.1 N.1) :
    Marking.AgreeOutside V M.1 N.1 ∧ stepLabel θ M N = 1 := by
  have hMN : Marking.AgreeOutside V M.1 N.1 :=
    agreeOutside_of_fixed_compl (fun x hx => hf.mem_left x hx) (fun _ hc => hc.1)
      (isCutComponent_outer hM) hN
  obtain ⟨e, he⟩ := exists_insideWalk_nil hS hV hM hf hN
  refine ⟨hMN, ?_⟩
  rw [← hθ.walkLabel_eq_stepLabel h4 hS hV hMN he, walkLabel_copy]
  rfl

end AdditionalLemmas.Lego
