import Canon.Bridge.Proofs.Hyperbolic.Structures
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain

/-!
# The volume of a complete hyperbolic structure in the two senses

The volume of a complete hyperbolic structure, the supremum over the sets on which the projection
is injective, is the measure of every fundamental domain of the corresponding group.

## Main results

* `Hyperbolic.CompleteStructure.volume_eq_hyperbolicMeasure`: the volume is that of any
  fundamental domain.
* `Hyperbolic.CompleteStructure.hasHyperbolicVolume`: a structure of finite volume gives the space
  a hyperbolic volume.
* `Hyperbolic.CompleteStructure.exists_volume_eq_of_hasHyperbolicVolume`: every hyperbolic volume
  of a space is the volume of a structure on it.
-/

noncomputable section

open MeasureTheory Set Topology

namespace Hyperbolic

open Canon.UpperHalfSpace3 (hyperbolicMeasure)

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- The volume of a complete hyperbolic structure is the measure of every fundamental domain of
the corresponding group. -/
theorem volume_eq_hyperbolicMeasure (S : CompleteStructure X) {s : Set Canon.UpperHalfSpace3}
    (hs : IsFundamentalDomain (otherGroup S.Γ) s hyperbolicMeasure) :
    S.volume = hyperbolicMeasure s := by
  have hU := S.isUniformizingGroup
  have := hU.countable
  refine le_antisymm (iSup₂_le fun B hB => ?_) ?_
  · obtain ⟨hm, hd⟩ := hB
    have hm' : MeasurableSet (UpperHalfSpace.toOther '' B) :=
      UpperHalfSpace.toOther.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hm
    rw [← UpperHalfSpace.hyperbolicMeasure_image_toOther hm]
    have hmp : ∀ δ : otherGroup S.Γ,
        MeasurableSet ((fun q => δ • q) '' (UpperHalfSpace.toOther '' B)) := fun δ =>
      δ.1.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hm'
    rw [hs.measure_eq_tsum (UpperHalfSpace.toOther '' B)]
    refine tsum_meas_le_meas_iUnion_of_disjoint₀ _ (fun δ => ?_) ?_ |>.trans (measure_mono
      (iUnion_subset fun δ => inter_subset_right))
    · exact (hmp δ).nullMeasurableSet.inter hs.nullMeasurableSet
    · intro δ δ' hne
      refine (Disjoint.inter_left _ (Disjoint.inter_right _ ?_)).aedisjoint
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
      obtain ⟨γ', rfl⟩ := (otherGroupEquiv S.Γ).surjective δ'
      show Disjoint ((fun q => otherGroupEquiv S.Γ γ • q) '' _)
        ((fun q => otherGroupEquiv S.Γ γ' • q) '' _)
      rw [image_otherGroupEquiv, image_otherGroupEquiv,
        disjoint_image_iff UpperHalfSpace.toOther.injective]
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      refine Set.disjoint_left.1 (hd (γ'⁻¹ * γ).1 (γ'⁻¹ * γ).2 fun h1 => hne
        (congrArg _ (inv_mul_eq_one.1 (Subtype.ext h1)).symm)) ⟨a, ha, rfl⟩ ?_
      convert hb using 1
      show γ'.1.symm (γ.1 a) = b
      rw [← hab, IsometryEquiv.symm_apply_apply]
  · obtain ⟨D, hDm, hD⟩ := hU.exists_measurableSet_existsUnique
    rw [hU.measure_eq hs (.mk' hDm.nullMeasurableSet hD)]
    have hpm : MeasurableSet (UpperHalfSpace.toOther ⁻¹' D) :=
      UpperHalfSpace.toOther.continuous.measurable hDm
    have hDeq : UpperHalfSpace.toOther '' (UpperHalfSpace.toOther ⁻¹' D) = D :=
      image_preimage_eq _ UpperHalfSpace.toOther.surjective
    conv_lhs => rw [← hDeq]
    rw [UpperHalfSpace.hyperbolicMeasure_image_toOther hpm]
    refine le_iSup₂_of_le _ ⟨hpm, fun g hg hne => ?_⟩ le_rfl
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hgp
    have h1 : otherGroupEquiv S.Γ ⟨g, hg⟩ = 1 := (hD (UpperHalfSpace.toOther p)).unique
      (by rw [otherGroupEquiv_smul]; exact hgp) (by rw [one_smul]; exact hp)
    exact hne (congrArg Subtype.val ((otherGroupEquiv S.Γ).injective (h1.trans (map_one _).symm)))

/-- A structure of finite volume gives the space a hyperbolic volume, with fundamental domains of
that measure. -/
theorem exists_isFundamentalDomain_ne_top (S : CompleteStructure X) (hS : S.volume < ⊤) :
    ∃ s, MeasurableSet s ∧ IsFundamentalDomain (otherGroup S.Γ) s hyperbolicMeasure ∧
      hyperbolicMeasure s ≠ ⊤ := by
  obtain ⟨s, hm, hs⟩ := S.isUniformizingGroup.exists_isFundamentalDomain
  exact ⟨s, hm, hs, (S.volume_eq_hyperbolicMeasure hs ▸ hS).ne⟩

/-- A structure of finite volume gives the space a hyperbolic volume. -/
theorem hasHyperbolicVolume (S : CompleteStructure X) (hS : S.volume < ⊤) :
    Canon.HasHyperbolicVolume X S.volume.toReal := by
  obtain ⟨s, -, hs, -⟩ := S.exists_isFundamentalDomain_ne_top hS
  refine ⟨ENNReal.toReal_nonneg, _, S.isUniformizingGroup, s, hs, ?_⟩
  rw [← S.volume_eq_hyperbolicMeasure hs, ENNReal.ofReal_toReal hS.ne]

/-- Every hyperbolic volume of a space is the volume of a complete hyperbolic structure on it. -/
theorem exists_volume_eq_of_hasHyperbolicVolume {v : ℝ} (h : Canon.HasHyperbolicVolume X v) :
    ∃ S : CompleteStructure X, S.volume = ENNReal.ofReal v := by
  obtain ⟨-, Δ, hΔ, s, hs, hsv⟩ := h
  obtain ⟨S, rfl⟩ := exists_otherGroup_eq hΔ
  exact ⟨S, (S.volume_eq_hyperbolicMeasure hs).trans hsv⟩

end CompleteStructure

end Hyperbolic

end
