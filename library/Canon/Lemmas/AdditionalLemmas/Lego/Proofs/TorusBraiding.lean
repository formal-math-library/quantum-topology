/-
Half twists in standard charts of the torus with one hole.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.HalfTwistChart
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.ChartSeams
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusMarkings
import Canon.Lemmas.AdditionalLemmas.Lego.RotationPaths
import Canon.Lemmas.AdditionalLemmas.Lego.TorusHalfTwists

/-!
# Half twists in standard charts of the torus with one hole

One circle of a standard chart lies over the boundary, the other two over the curve.  The half twist
in the chart carries the standard marking to its image under a homeomorphism, whose action on loops
depends on whether it fixes the boundary.

## Main results

* `AdditionalLemmas.Lego.circle_cases`: the circles of a standard chart.
* `AdditionalLemmas.Lego.exists_outerTwist`, `AdditionalLemmas.Lego.exists_sideTwist`: the half twists.
-/

open scoped Manifold ContDiff unitInterval
open Set Metric Surface Surface.Planar
open BordismPresentation BordismPresentation.Markings BordismPresentation.OneHoledTorus
open BordismPresentation.GenusZero
open StableMappingClass (mapClass mapClass_trans mapClass_symm)

noncomputable section

namespace AdditionalLemmas.Lego

open PantsPaths hiding arc

/-- Which circles of a standard chart lie over the curve and which one over the boundary. -/
theorem circle_cases {φ : ℂ → Body} (hφ : marking.IsStandardChart φ) :
    ∃ C₀ ∈ circles 2 pantsHoles, φ '' C₀ = (𝓡∂ 2).boundary Body ∧
      ∀ C ∈ circles 2 pantsHoles, C ≠ C₀ → φ '' C = curve := by
  have ho : chart '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles :=
    (eq_or_disjoint hφ.1.2.2.1 isStandardChart_chart.1.2.2.1).resolve_right fun hd => by
      have h0 : (0 : ℂ) ∈ openHoledDisc 2 pantsHoles := by
        simp [openHoledDisc, pantsHoles]
        norm_num
      refine disjoint_left.1 hd (image_chart_open.symm.subset ?_) (mem_image_of_mem φ h0)
      have := mem_region.1 (subset_region hφ.1.2.2.1 (mem_image_of_mem φ h0))
      rintro (h | ⟨d, hd, h⟩)
      exacts [this.1 h, this.2 d hd h]
  obtain ⟨g, g', hc, hc', hm, hm', hl, hr, he, hg⟩ :=
    exists_chartChange isStandardChart_chart.1 hφ.1 ho
  have hsub {C} (hC : C ∈ circles 2 pantsHoles) : C ⊆ holedDisc 2 pantsHoles := fun z hz =>
    mem_pants_iff.2 (Or.inr ⟨_, hC, hz⟩)
  have hout : sphere (0 : ℂ) 2 ∈ circles 2 pantsHoles := mem_pantsCircles.2 (Or.inl rfl)
  have hg' : ∀ z ∈ holedDisc 2 pantsHoles,
      g' z ∈ openHoledDisc 2 pantsHoles ↔ z ∈ openHoledDisc 2 pantsHoles := fun z hz => by
    rw [← hg _ (hm' hz), hr hz]
  have hC {C} (hC : C ∈ circles 2 pantsHoles) : φ '' C = chart '' (g '' C) := by
    rw [← image_comp]
    exact (image_congr fun z hz => he (hsub hC hz)).symm
  have hinv : g '' (g' '' sphere 0 2) = sphere 0 2 := by
    rw [← image_comp]
    exact (image_congr fun z hz => hr (hsub hout hz)).trans (image_id _)
  refine ⟨g' '' sphere 0 2, exists_image_circle hc' hc hm' hm hr hl hg' hout, ?_,
    fun C hCm hne => ?_⟩
  · rw [hC (exists_image_circle hc' hc hm' hm hr hl hg' hout), hinv, image_chart_outer]
  · rw [hC hCm]
    rcases mem_pantsCircles.1 (exists_image_circle hc hc' hm hm' hl hr hg hCm) with h | h | h
    · refine absurd ?_ hne
      rw [← h, ← image_comp]
      exact ((image_congr fun z hz => hl (hsub hCm hz)).trans (image_id _)).symm
    · rw [h]
      simpa using (chart_hole (.inr rfl)).2
    · rw [h]
      simpa using (chart_hole (.inl rfl)).2

/-- Paths with one image. -/
theorem mapClass_congr {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] {f : C(X, Y)} {f' : C(X', Y)} {p q : X} {p' q' : X'} {y z : Y}
    {γ : Path p q} {γ' : Path p' q'} (h : ∀ t, f (γ t) = f' (γ' t)) (hp : f p = y) (hq : f q = z)
    (hp' : f' p' = y) (hq' : f' q' = z) :
    mapClass f hp hq (.mk γ) = mapClass f' hp' hq' (.mk γ') :=
  congrArg Path.Homotopic.Quotient.mk (Path.ext (funext h) :
    (γ.map f.continuous).cast hp.symm hq.symm = (γ'.map f'.continuous).cast hp'.symm hq'.symm)

/-- Paths with one image under two maps. -/
theorem mapClass_comp_congr {X X' Y Y' Z : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Z] {f : C(X, Y)} {F : C(Y, Z)}
    {f' : C(X', Y')} {F' : C(Y', Z)} {p q : X} {p' q' : X'} {a b : Y} {a' b' : Y'} {y z : Z}
    {γ : Path p q} {γ' : Path p' q'} (h : ∀ t, F (f (γ t)) = F' (f' (γ' t))) (hp : f p = a)
    (hq : f q = b) (hp' : f' p' = a') (hq' : f' q' = b') (ha : F a = y) (hb : F b = z)
    (ha' : F' a' = y) (hb' : F' b' = z) :
    mapClass F ha hb (mapClass f hp hq (.mk γ)) =
      mapClass F' ha' hb' (mapClass f' hp' hq' (.mk γ')) :=
  congrArg Path.Homotopic.Quotient.mk (Path.ext (funext h) :
    (((γ.map f.continuous).cast hp.symm hq.symm).map F.continuous).cast ha.symm hb.symm =
      (((γ'.map f'.continuous).cast hp'.symm hq'.symm).map F'.continuous).cast ha'.symm hb'.symm)

/-- The points of the standard seams. -/
def seamPoints : Set closedPants :=
  {z | ∃ s ∈ standardSeams, (z : ℂ) ∈ s}

theorem leftOuter_mem_seamPoints (t : I) : leftOuter t ∈ seamPoints :=
  ⟨_, .inr (.inl rfl), seam_mem (p := left) (q := outer) isPantsArc_leftOuter t⟩

theorem rightOuter_mem_seamPoints (t : I) : rightOuter t ∈ seamPoints :=
  ⟨_, .inr (.inr rfl), seam_mem (p := right) (q := outer) isPantsArc_rightOuter t⟩

variable {N : Marking eSurface} {φ : ℂ → Body}

/-- The chart read through a homeomorphism which keeps the standard marking. -/
theorem exists_transport (hφ : ContinuousOn φ closedPants) {τ τ' : C(closedPants, closedPants)}
    {g₁ g₂ : homeoGroup eSurface.orientation (∅ : Set Body)}
    (h₁ : Marking.IsImage (X := eSurface) (g₁ : Body ≃ₜ Body) marking marking)
    (h₂ : Marking.IsImage (X := eSurface) (g₂ : Body ≃ₜ Body) marking N) (hc : N.curves = {curve})
    (hp : N.points = {basePoint})
    (e₁ : ∀ z ∈ seamPoints, (g₁ : Body ≃ₜ Body) (chart z) = φ (τ z))
    (e₂ : ∀ z ∈ seamPoints, (g₂ : Body ≃ₜ Body) (chart z) = φ (halfTwist (τ' z))) :
    ∃ (f : C(closedPants, Body)) (k : homeoGroup eSurface.orientation (∅ : Set Body)),
      (k : Body ≃ₜ Body) basePoint = basePoint ∧ (k : Body ≃ₜ Body) '' curve = curve ∧
      loopAction g₂ = loopAction k ∧ (∀ z : closedPants, φ z ∈ curve → f z ∈ curve) ∧
      (∀ z : closedPants, φ z ∈ (𝓡∂ 2).boundary Body → f z ∈ (𝓡∂ 2).boundary Body) ∧
      (∀ z ∈ seamPoints, f (τ z) = chart z) ∧
      ∀ z ∈ seamPoints, (k : Body ≃ₜ Body) (chart z) = f (halfTwistMap (τ' z)) := by
  have hp₁ := apply_basePoint h₁
  have hc₁ := image_curve_of_isImage h₁
  have hp₂ : (g₂ : Body ≃ₜ Body) basePoint = basePoint := by
    have := h₂.2.1
    rw [hp, show marking.points = {basePoint} from rfl, image_singleton] at this
    exact (singleton_injective this).symm
  have hc₂ : (g₂ : Body ≃ₜ Body) '' curve = curve := by
    have := h₂.1
    rw [hc, show marking.curves = {curve} from rfl, image_singleton] at this
    exact (singleton_injective this).symm
  refine ⟨⟨fun z => (g₁ : Body ≃ₜ Body).symm (φ z), (g₁ : Body ≃ₜ Body).symm.continuous.comp
    (continuousOn_iff_continuous_domRestrict.1 hφ)⟩, g₁⁻¹ * g₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (g₁ : Body ≃ₜ Body).symm ((g₂ : Body ≃ₜ Body) basePoint) = _
    rw [hp₂, Homeomorph.symm_apply_eq, hp₁]
  · show ((g₁ : Body ≃ₜ Body).symm ∘ (g₂ : Body ≃ₜ Body)) '' curve = _
    rw [image_comp, hc₂]
    conv_lhs => rw [← hc₁, ← image_comp]
    simp
  · rw [map_mul, map_inv, loopAction_eq_one_of_isImage h₁, inv_one, one_mul]
  · intro z hz
    rw [← hc₁] at hz
    obtain ⟨x, hx, e⟩ := hz
    exact ((Homeomorph.symm_apply_eq _).2 e.symm : (g₁ : Body ≃ₜ Body).symm (φ z) = x) ▸ hx
  · intro z hz
    exact ((Homeomorph.symm_apply_eq _).2 (g₁.2.2.1 _ hz).symm :
      (g₁ : Body ≃ₜ Body).symm (φ z) = φ z).symm ▸ hz
  · exact fun z hz => (Homeomorph.symm_apply_eq _).2 (e₁ z hz).symm
  · intro z hz
    exact congrArg (g₁ : Body ≃ₜ Body).symm (e₂ z hz)

/-- The half twist exchanges the holes. -/
theorem image_halfTwist : halfTwist '' sphere 0 2 = sphere 0 2 ∧
    halfTwist '' sphere 1 (1 / 2) = sphere (-1) (1 / 2) ∧
      halfTwist '' sphere (-1) (1 / 2) = sphere 1 (1 / 2) := by
  refine ⟨(image_congr fun z hz => halfTwist_outer ?_).trans (image_id' _),
    (image_congr fun z hz => halfTwist_right ?_).trans ?_,
    (image_congr fun z hz => halfTwist_left ?_).trans ?_⟩
  · exact (mem_sphere_zero_iff_norm.1 hz).ge
  · rw [← mem_sphere_iff_norm.1 hz]
  · exact ((IsometryEquiv.addRight (-2 : ℂ)).image_sphere _ _).trans (by norm_num)
  · rw [← sub_neg_eq_add, ← mem_sphere_iff_norm.1 hz]
  · exact ((IsometryEquiv.addRight (2 : ℂ)).image_sphere _ _).trans (by norm_num)

/-- The holes of the chart of the standard marking. -/
theorem chart_holes : ∀ a ∈ pantsHoles, chart '' holeCircle a = curve := by
  intro a ha
  simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · simpa [holeCircle] using (chart_hole (.inr rfl)).2
  · simpa [holeCircle] using (chart_hole (.inl rfl)).2

theorem leftLoop_mem (t : I) : (leftLoop t : ℂ) ∈ sphere (-1) (1 / 2) := by
  rw [mem_sphere_iff_norm, leftLoop, arc_apply, add_sub_cancel_left, norm_mul,
    Complex.norm_exp_ofReal_mul_I, norm_left, mul_one]

theorem rightLoop_mem (t : I) : (rightLoop t : ℂ) ∈ sphere 1 (1 / 2) := by
  rw [mem_sphere_iff_norm, rightLoop, arc_apply, add_sub_cancel_left, norm_mul,
    Complex.norm_exp_ofReal_mul_I, norm_right, mul_one]

theorem outerLoop_mem (t : I) : (outerLoop t : ℂ) ∈ sphere 0 2 := by
  rw [mem_sphere_zero_iff_norm, outerLoop, arc_apply, zero_add, sub_zero, norm_mul,
    Complex.norm_exp_ofReal_mul_I, norm_outer, mul_one]

/-- **The half twist which fixes the boundary.** -/
theorem exists_outerTwist (hφ : marking.IsStandardChart φ) (hN : N.IsStandardChart (φ ∘ halfTwist))
    (hc : N.curves = {curve}) (hp : N.points = {basePoint}) (hl : φ '' sphere (-1) (1 / 2) = curve)
    (hr : φ '' sphere 1 (1 / 2) = curve) :
    ∃ k : homeoGroup eSurface.orientation (∅ : Set Body), N = imageMarking k marking ∧
      loopAction k seamClass = seamClass⁻¹ * curveClass⁻¹ ∧ loopAction k curveClass =
        curveClass * seamClass * curveClass⁻¹ * seamClass⁻¹ * curveClass⁻¹ := by
  obtain ⟨-, i1, i2⟩ := image_halfTwist
  obtain ⟨g₁, h₁, e₁⟩ := exists_homeoGroup_eqOn isOfType_body (M := marking) (N := marking)
    isStandardChart_chart hφ (mem_singleton _) (mem_singleton _) chart_holes (by
      simp only [pantsHoles, holeCircle, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, hl, hr, and_self])
  obtain ⟨g₂, h₂, e₂⟩ := exists_homeoGroup_eqOn isOfType_body (M := marking) (N := N)
    isStandardChart_chart hN (mem_singleton _) (hc ▸ mem_singleton _) chart_holes (by
      simp only [pantsHoles, holeCircle, image_comp, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, i1, i2, hl, hr, and_self])
  obtain ⟨f, k, hkp, hkc, hk, hf, -, hfs, hks⟩ := exists_transport (τ := .id _) (τ' := .id _)
    hφ.1.1 h₁ h₂ hc hp (fun z ⟨s, hs, hz⟩ => e₁ s hs z hz) (fun z ⟨s, hs, hz⟩ => e₂ s hs z hz)
  refine ⟨g₂, eq_imageMarking g₂ h₂, ?_⟩
  rw [hk]
  have vl : left ∈ seamPoints := by simpa using leftOuter_mem_seamPoints 0
  have vr : right ∈ seamPoints := by simpa using rightOuter_mem_seamPoints 0
  have vo : outer ∈ seamPoints := by simpa using rightOuter_mem_seamPoints 1
  exact loopAction_outer hkp hkc ((hfs _ vl).trans chart_ends.1) ((hfs _ vr).trans chart_ends.2)
    (hfs _ vo) (fun t => hf _ (hl.subset (mem_image_of_mem φ (leftLoop_mem t))))
    (fun t => hf _ (hr.subset (mem_image_of_mem φ (rightLoop_mem t))))
    (mapClass_congr (fun t => hfs _ (leftOuter_mem_seamPoints t)) _ _ _ _)
    (mapClass_congr (fun t => hfs _ (rightOuter_mem_seamPoints t)) _ _ _ _)
    (mapClass_comp_congr (fun t => hks _ (leftOuter_mem_seamPoints t)) _ _ _ _ _ _ _ _)
    (mapClass_comp_congr (fun t => hks _ (rightOuter_mem_seamPoints t)) _ _ _ _ _ _ _ _)

open Path.Homotopic.Quotient (mk) in
/-- **The half twist which fixes a side of the curve.** -/
theorem exists_sideTwist (hφ : marking.IsStandardChart φ) (hN : N.IsStandardChart (φ ∘ halfTwist))
    (hc : N.curves = {curve}) (hp : N.points = {basePoint}) (ho : φ '' sphere 0 2 = curve)
    (h : φ '' sphere (-1) (1 / 2) = (𝓡∂ 2).boundary Body ∧ φ '' sphere 1 (1 / 2) = curve ∨
      φ '' sphere 1 (1 / 2) = (𝓡∂ 2).boundary Body ∧ φ '' sphere (-1) (1 / 2) = curve) :
    ∃ k : homeoGroup eSurface.orientation (∅ : Set Body), N = imageMarking k marking ∧
      loopAction k seamClass = seamClass * curveClass * seamClass⁻¹ * curveClass⁻¹ * seamClass⁻¹ ∧
      loopAction k curveClass = seamClass * curveClass⁻¹ * seamClass⁻¹ := by
  obtain ⟨i0, i1, i2⟩ := image_halfTwist
  obtain ⟨ρ, R, vl, vr, vo, hR, rl, rr, j0, j1, j2, hst⟩ := exists_rotationMap
  have ml : left ∈ seamPoints := by simpa using leftOuter_mem_seamPoints 0
  have mr : right ∈ seamPoints := by simpa using rightOuter_mem_seamPoints 0
  have mo : outer ∈ seamPoints := by simpa using rightOuter_mem_seamPoints 1
  have rm : mapClass R vl vr (mk leftRight) = (mk leftOuter).symm := by
    have h : mk leftRight = (mk leftOuter).trans (mk rightOuter).symm := by
      rw [← mk_leftRight_trans, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
    rw [← mk_leftRight_trans, Path.Homotopic.Quotient.symm_trans_eq, h, mapClass_trans _ _ vo,
      mapClass_symm, rl, rr, ← h]
  rcases h with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · obtain ⟨g₁, h₁, e₁⟩ := exists_homeoGroup_eqOn isOfType_body (M := marking) (N := marking)
      isStandardChart_chart (hst (hst hφ)) (mem_singleton _) (mem_singleton _) chart_holes (by
        simp only [pantsHoles, holeCircle, image_comp, Finset.mem_insert, Finset.mem_singleton,
          forall_eq_or_imp, forall_eq, j0, j1, j2, ho, hr, and_self])
    obtain ⟨g₂, h₂, e₂⟩ := exists_homeoGroup_eqOn isOfType_body (M := marking) (N := N)
      isStandardChart_chart (hst hN) (mem_singleton _) (hc ▸ mem_singleton _) chart_holes (by
        simp only [pantsHoles, holeCircle, image_comp, Finset.mem_insert, Finset.mem_singleton,
          forall_eq_or_imp, forall_eq, i0, i2, j1, j2, ho, hr, and_self])
    obtain ⟨f, k, hkp, hkc, hk, hf, -, hfs, hks⟩ := exists_transport (τ := R.comp R) (τ' := R)
      hφ.1.1 h₁ h₂ hc hp (fun z ⟨s, hs, hz⟩ => by
        rw [e₁ s hs z hz]
        simp [hR]) (fun z ⟨s, hs, hz⟩ => by
        rw [e₂ s hs z hz]
        simp [hR])
    refine ⟨g₂, eq_imageMarking g₂ h₂, ?_⟩
    rw [hk]
    have fl : f left = chart outerPoint :=
      (by simpa [vo, vr] using hfs _ mo : f left = chart (outer : closedPants))
    have fr : f right = basePoint := by
      simpa [vl, vo, chart_ends.1] using (hfs _ ml).trans chart_ends.1
    have fo : f outer = basePoint := by simpa [vl, vr] using (hfs _ mr).trans chart_ends.2
    refine loopAction_left hkp hkc fl fr fo
      (fun t => hf _ (ho.subset (mem_image_of_mem φ (outerLoop_mem t))))
      (fun t => hf _ (hr.subset (mem_image_of_mem φ (rightLoop_mem t)))) ?_ ?_ ?_ ?_
    · rw [← rr, ← mapClass_symm, ← rl]
      exact congrArg mk (Path.ext (funext fun t => hfs _ (leftOuter_mem_seamPoints t)))
    · rw [← rm, ← rr]
      exact congrArg mk (Path.ext (funext fun t => hfs _ (rightOuter_mem_seamPoints t)))
    · rw [← mapClass_symm, ← rl]
      exact congrArg mk (Path.ext (funext fun t => hks _ (leftOuter_mem_seamPoints t)))
    · rw [← rr]
      exact congrArg mk (Path.ext (funext fun t => hks _ (rightOuter_mem_seamPoints t)))
  · obtain ⟨g₁, h₁, e₁⟩ := exists_homeoGroup_eqOn isOfType_body (M := marking) (N := marking)
      isStandardChart_chart (hst hφ) (mem_singleton _) (mem_singleton _) chart_holes (by
        simp only [pantsHoles, holeCircle, image_comp, Finset.mem_insert, Finset.mem_singleton,
          forall_eq_or_imp, forall_eq, j1, j2, ho, hl, and_self])
    obtain ⟨g₂, h₂, e₂⟩ := exists_homeoGroup_eqOn isOfType_body (M := marking) (N := N)
      isStandardChart_chart (hst (hst hN)) (mem_singleton _) (hc ▸ mem_singleton _) chart_holes (by
        simp only [pantsHoles, holeCircle, image_comp, Finset.mem_insert, Finset.mem_singleton,
          forall_eq_or_imp, forall_eq, i0, i1, j0, j1, j2, ho, hl, and_self])
    obtain ⟨f, k, hkp, hkc, hk, hf, hb, hfs, hks⟩ := exists_transport (τ := R) (τ' := R.comp R)
      hφ.1.1 h₁ h₂ hc hp (fun z ⟨s, hs, hz⟩ => by
        rw [e₁ s hs z hz]
        simp [hR]) (fun z ⟨s, hs, hz⟩ => by
        rw [e₂ s hs z hz]
        simp [hR])
    refine ⟨g₂, eq_imageMarking g₂ h₂, ?_⟩
    rw [hk]
    have fr : f right = chart outerPoint :=
      (by simpa [vo] using hfs _ mo : f right = chart (outer : closedPants))
    have fo : f outer = basePoint := by simpa [vl] using (hfs _ ml).trans chart_ends.1
    have fl : f left = basePoint := by simpa [vr] using (hfs _ mr).trans chart_ends.2
    refine loopAction_right hkp hkc fl fr fo
      (fun t => hf _ (ho.subset (mem_image_of_mem φ (outerLoop_mem t))))
      (fun t => hf _ (hl.subset (mem_image_of_mem φ (leftLoop_mem t))))
      (fun t => hb _ (hr.subset (mem_image_of_mem φ (rightLoop_mem t)))) ?_ ?_ ?_ ?_
    · rw [← rl]
      exact congrArg mk (Path.ext (funext fun t => hfs _ (leftOuter_mem_seamPoints t)))
    · rw [← rr]
      exact congrArg mk (Path.ext (funext fun t => hfs _ (rightOuter_mem_seamPoints t)))
    · rw [← rr, ← mapClass_symm, ← mapClass_symm, ← rl]
      exact congrArg mk (Path.ext (funext fun t => hks _ (leftOuter_mem_seamPoints t)))
    · rw [← mapClass_symm, ← rm, ← rr]
      exact congrArg mk (Path.ext (funext fun t => hks _ (rightOuter_mem_seamPoints t)))

end AdditionalLemmas.Lego
