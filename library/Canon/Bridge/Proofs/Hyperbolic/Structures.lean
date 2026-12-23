import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Topology
import Canon.Other.Proofs.Manifold.Hyperbolic.Basic

/-!
# Complete hyperbolic structures and uniformizing groups

A complete hyperbolic structure on a space gives a uniformizing group of isometries of the second
model, and every uniformizing group comes from a structure.

## Main results

* `Hyperbolic.CompleteStructure.isUniformizingGroup`: the group of a structure uniformizes.
* `Hyperbolic.CompleteStructure.exists_otherGroup_eq`: every uniformizing group is the group of a
  structure.
* `Hyperbolic.isHyperbolicThreeManifold_iff`: a space is a hyperbolic 3-manifold exactly when it
  has a complete hyperbolic structure.
-/

noncomputable section

open Set Metric Topology

namespace Hyperbolic

/-- The two groups move the corresponding points alike. -/
theorem image_otherGroupEquiv {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (γ : Γ)
    (A : Set UpperHalfSpace) :
    (fun q => otherGroupEquiv Γ γ • q) '' (UpperHalfSpace.toOther '' A) =
      UpperHalfSpace.toOther '' (γ.1 '' A) := by
  rw [image_image, image_image]
  exact image_congr fun p _ => otherGroupEquiv_smul γ p

namespace CompleteStructure

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The orbit space of the corresponding group is homeomorphic to the space. -/
def otherHomeomorph (S : CompleteStructure X) :
    X ≃ₜ MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3 :=
  S.homeomorph.trans (otherQuotientHomeomorph S.Γ)

/-- The homeomorphism to the orbit space, on the projection of a point. -/
@[simp]
theorem otherHomeomorph_proj (S : CompleteStructure X) (p : UpperHalfSpace) :
    S.otherHomeomorph (S.proj p) =
      Quotient.mk (MulAction.orbitRel (otherGroup S.Γ) Canon.UpperHalfSpace3)
        (UpperHalfSpace.toOther p) := by
  simp [otherHomeomorph, proj]

/-- The group of a complete hyperbolic structure uniformizes the space. -/
theorem isUniformizingGroup (S : CompleteStructure X) :
    Canon.IsUniformizingGroup (otherGroup S.Γ) X where
  nonempty_homeomorph := ⟨S.otherHomeomorph⟩
  eq_one_of_smul_eq δ q h := by
    obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
    obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
    rw [otherGroupEquiv_smul] at h
    rw [show γ = 1 from Subtype.ext (S.free γ γ.2 p (UpperHalfSpace.toOther.injective h)), map_one]
  properlyDiscontinuous := by
    refine ⟨fun {K L} hK hL => ?_⟩
    obtain ⟨r, hr⟩ := ((hK.union hL).image
      UpperHalfSpace.toOther.symm.continuous).isBounded.subset_closedBall
        (UpperHalfSpace.toOther.symm default)
    have hfin := ((S.properlyDiscontinuous (UpperHalfSpace.toOther.symm default) r).preimage
      (Subtype.val_injective (p := fun g => g ∈ S.Γ)).injOn).image (otherGroupEquiv S.Γ)
    refine hfin.subset fun δ hδ => ?_
    obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
    obtain ⟨_, ⟨q, hq, rfl⟩, hL'⟩ := hδ
    obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
    refine mem_image_of_mem _ ⟨γ.2, γ.1 p, ⟨p, hr ⟨_, Or.inl hq, ?_⟩, rfl⟩, hr ⟨_, Or.inr hL', ?_⟩⟩
    · exact UpperHalfSpace.toOther.symm_apply_apply p
    · change UpperHalfSpace.toOther.symm (otherGroupEquiv S.Γ γ • _) = _
      rw [otherGroupEquiv_smul, IsometryEquiv.symm_apply_apply]

/-- Every uniformizing group is the group of a complete hyperbolic structure. -/
theorem exists_otherGroup_eq
    {Δ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)}
    (h : Canon.IsUniformizingGroup Δ X) :
    ∃ S : CompleteStructure X, otherGroup S.Γ = Δ := by
  obtain ⟨Γ, rfl⟩ : ∃ Γ, otherGroup Γ = Δ :=
    ⟨_, Subgroup.map_comap_eq_self_of_surjective isometryGroupEquiv.surjective Δ⟩
  obtain ⟨φ⟩ := h.nonempty_homeomorph
  have := h.properlyDiscontinuous
  refine ⟨⟨Γ, fun g hg p hp => ?_, fun c r => ?_,
    φ.trans (otherQuotientHomeomorph Γ).symm⟩, rfl⟩
  · exact congrArg Subtype.val ((otherGroupEquiv Γ).injective
      ((h.eq_one_of_smul_eq (otherGroupEquiv Γ ⟨g, hg⟩) (UpperHalfSpace.toOther p)
        (by rw [otherGroupEquiv_smul]; exact congrArg _ hp)).trans (map_one _).symm))
  · have hc := (isCompact_closedBall c r).image UpperHalfSpace.toOther.continuous
    refine ((finite_disjoint_inter_image (Γ := otherGroup Γ) hc hc).preimage
      (otherGroupEquiv Γ).injective.injOn |>.image Subtype.val).subset fun g hg => ?_
    refine ⟨⟨g, hg.1⟩, ?_, rfl⟩
    show ((fun q => otherGroupEquiv Γ ⟨g, hg.1⟩ • q) '' _ ∩ _).Nonempty
    rw [image_otherGroupEquiv, ← image_inter UpperHalfSpace.toOther.injective]
    exact hg.2.image _

end CompleteStructure

/-- A space is a hyperbolic 3-manifold in the sense of uniformizing groups exactly when it has a
complete hyperbolic structure. -/
theorem isHyperbolicThreeManifold_iff {X : Type*} [TopologicalSpace X] :
    Canon.IsHyperbolicThreeManifold X ↔ Nonempty (CompleteStructure X) :=
  ⟨fun ⟨_, h⟩ => (CompleteStructure.exists_otherGroup_eq h).nonempty,
    fun ⟨S⟩ => ⟨_, S.isUniformizingGroup⟩⟩

/-- Homeomorphic spaces both have complete hyperbolic structures or neither. -/
theorem nonempty_completeStructure_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : Nonempty (CompleteStructure X) ↔ Nonempty (CompleteStructure Y) :=
  ⟨fun ⟨S⟩ => ⟨S.transport e.symm⟩, fun ⟨S⟩ => ⟨S.transport e⟩⟩

end Hyperbolic

end
