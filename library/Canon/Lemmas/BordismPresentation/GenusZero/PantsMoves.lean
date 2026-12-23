/-
Standard and half twisted seams of the pair of pants under twists and fusions.
-/
import Canon.Surface.LegoGraph
import Canon.Lemmas.BordismPresentation.GenusZero.PantsParity

/-!
# Classes of the standard and of the half twisted seams

* `BordismPresentation.PantsMoves.not_isImage_halfTwisted`: no homeomorphism fixing the boundary
  carries the standard seams to their half twisted images.
* `BordismPresentation.PantsMoves.not_twist_or_fusion`: neither a twist nor a fusion joins the
  classes of two markings without curves which carry these seams.
* `BordismPresentation.PantsMoves.not_braiding_or_fusion`: neither a braiding nor a fusion joins
  two images of the standard seams under homeomorphisms which fix the boundary.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Surface.PantsModel

namespace BordismPresentation.PantsMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S}

/-- Markings of one class differ by a homeomorphism which fixes the boundary. -/
theorem exists_isImage_of_toClass_eq {M N : Marking X} (h : M.toClass = N.toClass) :
    ∃ k ∈ Homeomorph.fixing (I.boundary S), Marking.IsImage k M N := by
  obtain ⟨k, -, hk⟩ := Quotient.exact h
  exact ⟨k, k.2, hk⟩

/-- No homeomorphism fixing the boundary carries the standard seams to the half twisted ones. -/
theorem not_isImage_halfTwisted {k : Pants ≃ₜ Pants}
    (hk : k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants)) {M N : Marking eSurface}
    (hM : M.seams = (fun s => lift '' s) '' standardSeams)
    (hN : N.seams = (fun s => lift '' (halfTwist '' s)) '' standardSeams) :
    ¬ Marking.IsImage k M N := by
  rintro ⟨-, -, hs⟩
  refine PantsParity.not_image_halfTwist isPieceChart_lift (one_mem _) hk (k₀ := 1) ?_ ?_
  · simp [Homeomorph.one_def]
  · rw [← hN, hs, hM]

/-- Without curves the classes of the standard and of the half twisted seams are joined by
neither a twist nor a fusion, in either direction. -/
theorem not_twist_or_fusion {M₀ M₁ M M' : Marking eSurface} (hc₀ : M₀.curves = ∅)
    (hc₁ : M₁.curves = ∅) (hs₀ : M₀.seams = (fun s => lift '' s) '' standardSeams)
    (hs₁ : M₁.seams = (fun s => lift '' (halfTwist '' s)) '' standardSeams)
    (hM : M.toClass = M₀.toClass ∧ M'.toClass = M₁.toClass ∨
      M.toClass = M₁.toClass ∧ M'.toClass = M₀.toClass) :
    ¬ (M.IsTwistMove M' ∨ M.IsFusionMove M') := by
  have hc : M.curves = ∅ := by
    rcases hM with ⟨h, -⟩ | ⟨h, -⟩ <;> obtain ⟨k, -, hk, -, -⟩ := exists_isImage_of_toClass_eq h
    · exact image_eq_empty.1 (hk.symm.trans hc₀)
    · exact image_eq_empty.1 (hk.symm.trans hc₁)
  rintro (⟨c, h, -, -, hi⟩ | ⟨c, hcm, -⟩)
  · rcases hM with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;>
      obtain ⟨k₀, hk₀, i₀⟩ := exists_isImage_of_toClass_eq h₀ <;>
      obtain ⟨k₁, hk₁, i₁⟩ := exists_isImage_of_toClass_eq h₁
    · exact not_isImage_halfTwisted (mul_mem hk₁ (mul_mem h.2.2.1 (inv_mem hk₀))) hs₀ hs₁
        ((i₀.symm.trans hi).trans i₁)
    · exact not_isImage_halfTwisted (inv_mem (mul_mem hk₁ (mul_mem h.2.2.1 (inv_mem hk₀))))
        hs₀ hs₁ ((i₀.symm.trans hi).trans i₁).symm
  · simp [hc] at hcm

/-- Neither a braiding nor a fusion leads from one image of the standard seams under a
homeomorphism fixing the boundary to another. -/
theorem not_braiding_or_fusion {M₀ M M' : Marking eSurface} (hc₀ : M₀.curves = ∅)
    (hs₀ : M₀.seams = (fun s => lift '' s) '' standardSeams) {k₀ k₁ : Pants ≃ₜ Pants}
    (h₀ : k₀ ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants))
    (h₁ : k₁ ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants))
    (i₀ : Marking.IsImage k₀ M₀ M) (i₁ : Marking.IsImage k₁ M₀ M') :
    ¬ (M.IsBraidingMove M' ∨ M.IsFusionMove M') := by
  have hc : M.curves = ∅ := by rw [i₀.1, hc₀, image_empty]
  rintro (⟨φ, ⟨hφ, hst⟩, -, -, hs⟩ | ⟨c, hcm, -⟩)
  swap
  · simp [hc] at hcm
  have hc' : M'.curves = ∅ := by rw [i₁.1, hc₀, image_empty]
  have hp : M'.points = ∅ := by
    have h := M'.points_subset
    rwa [hc', sUnion_empty, subset_empty_iff] at h
  rw [hc', hp] at hφ
  have hU := eq_of_isCutComponent hφ.2.2.1
  have hall : seamsIn M'.seams (φ '' openHoledDisc 2 pantsHoles) = M'.seams := by
    refine subset_antisymm (fun _ h => h.1) fun A hA => ⟨hA, ?_⟩
    rw [i₁.2.2, hs₀] at hA
    obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := hA
    obtain ⟨hsub, z, hzs, hz⟩ := seams_subset isPantsSeams_standardSeams hs
    refine ⟨k₁ (lift z), mem_image_of_mem _ (mem_image_of_mem _ hzs), ?_⟩
    rw [hU, lift_image pants.inner_subset_carrier]
    by_contra hn
    have hb : k₁ (lift z) ∈ (𝓡∂ 2).boundary Pants := by
      rw [boundary_eq]
      exact ⟨(k₁ (lift z)).2, hn⟩
    have e : k₁ (lift z) = lift z := k₁.injective (h₁ _ hb)
    rw [e] at hn
    exact hn (show (lift z : ℂ) ∈ pants.inner from (val_lift (hsub hzs)).symm ▸ hz)
  rw [hall] at hst hs
  rw [sdiff_self, empty_union] at hs
  exact PantsParity.not_image_halfTwist hφ h₁ h₀
    (hst.symm.trans (i₁.2.2.trans (by rw [hs₀])))
    (hs.symm.trans (i₀.2.2.trans (by rw [hs₀])))

end BordismPresentation.PantsMoves
