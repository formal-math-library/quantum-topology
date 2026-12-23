/-
The two pieces of a gluing of surface bordisms in the other part of the library.
-/
import Canon.Bridge.Proofs.Bordism.Gluing
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.GluingInclusions
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism

/-!
# The pieces of a gluing

The two maps of a gluing of bordisms of this library, read in the other part of the library, are smooth
immersions that preserve the orientations, cover the glued bordism, meet in the image of the
middle surface and make the two collars of that surface one seam.

## Main definitions

* `BordismB.IsGluing.otherLeft`, `BordismB.IsGluing.otherRight`: the maps read in the other
  part of the library.

## Main results

* `BordismB.IsGluing.otherPieces`: their properties.
* `BordismB.IsGluing.exists_otherSeam`: the seam.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB.IsGluing

variable {S T U : ClosedOrientedManifold 2} {W₁ : BordismB S T} {W₂ : BordismB T U}
  {X : BordismB S U}

/-- The map of the first piece, read in the other part of the library. -/
def otherLeft (W₁ : BordismB S T) (X : BordismB S U) (j₁ : W₁.carrier → X.carrier)
    (w : W₁.toOther.carrier) : X.toOther.carrier :=
  X.toOtherPoint (j₁ (W₁.toOtherPoint.symm w))

/-- The map of the second piece, read in the other part of the library. -/
def otherRight (W₂ : BordismB T U) (X : BordismB S U) (j₂ : W₂.carrier → X.carrier)
    (w : W₂.toOther.carrier) : X.toOther.carrier :=
  X.toOtherPoint (j₂ (W₂.toOtherPoint.symm w))

/-- What the maps of the pieces of a gluing satisfy. -/
structure OtherPieces (W₁ : BordismB S T) (W₂ : BordismB T U) (X : BordismB S U)
    (i₁ : W₁.toOther.carrier → X.toOther.carrier)
    (i₂ : W₂.toOther.carrier → X.toOther.carrier) : Prop where
  smooth_left : ContMDiff (Canon.collarModel 2) (Canon.collarModel 2) ∞ i₁
  smooth_right : ContMDiff (Canon.collarModel 2) (Canon.collarModel 2) ∞ i₂
  injective_left : Injective i₁
  injective_right : Injective i₂
  orientation_left :
    Canon.IsOrientationPreserving W₁.toOther.orientation X.toOther.orientation i₁
  orientation_right :
    Canon.IsOrientationPreserving W₂.toOther.orientation X.toOther.orientation i₂
  cover : range i₁ ∪ range i₂ = univ
  meet : range i₁ ∩ range i₂ = i₁ '' W₁.toOther.outBoundary
  middle : ∀ y, i₁ (W₁.toOther.outFace y) = i₂ (W₂.toOther.inFace y)
  inFace : ∀ x, i₁ (W₁.toOther.inFace x) = X.toOther.inFace x
  outFace : ∀ z, i₂ (W₂.toOther.outFace z) = X.toOther.outFace z

variable {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  (h : IsGluing W₁ W₂ X j₁ j₂)
include h

/-- The maps of the pieces are the inclusions into the composite followed by the comparison. -/
theorem otherLeft_eq :
    otherLeft W₁ X j₁ = h.otherDesc ∘ (W₁.toOther.gluing W₂.toOther).inl := rfl

/-- The same on the second piece. -/
theorem otherRight_eq :
    otherRight W₂ X j₂ = h.otherDesc ∘ (W₁.toOther.gluing W₂.toOther).inr := rfl

/-- **The pieces of a gluing, read in the other part of the library.** -/
theorem otherPieces :
    OtherPieces W₁ W₂ X (otherLeft W₁ X j₁) (otherRight W₂ X j₂) := by
  obtain ⟨φ, hφo, hφI, hφO, hφl, hφr⟩ := h.exists_toOtherDiffeomorph
  set Γ := W₁.toOther.gluing W₂.toOther
  have el : otherLeft W₁ X j₁ = φ ∘ Γ.inl := funext fun w => by
    obtain ⟨w, rfl⟩ := W₁.toOtherPoint.surjective w
    exact (congrArg (fun v => X.toOtherPoint (j₁ v)) (W₁.toOtherPoint.symm_apply_apply w)).trans
      (hφl w).symm
  have er : otherRight W₂ X j₂ = φ ∘ Γ.inr := funext fun w => by
    obtain ⟨w, rfl⟩ := W₂.toOtherPoint.surjective w
    exact (congrArg (fun v => X.toOtherPoint (j₂ v)) (W₂.toOtherPoint.symm_apply_apply w)).trans
      (hφr w).symm
  rw [el, er]
  refine ⟨φ.contMDiff.comp (W₁.toOther.contMDiff_gluing_inl W₂.toOther),
    φ.contMDiff.comp (W₁.toOther.contMDiff_gluing_inr W₂.toOther),
    φ.injective.comp Γ.inl_injective, φ.injective.comp Γ.inr_injective,
    fun w => ?_, fun w => ?_, ?_, ?_,
    fun y => congrArg φ (Γ.inl_collar_zero y), fun x => ?_, fun z => ?_⟩
  · exact Canon.PreservesOrientationAt.comp (hφo _)
      (W₁.toOther.isOrientationPreserving_gluing_inl W₂.toOther w)
      (φ.mdifferentiable (by simp) _)
      ((W₁.toOther.contMDiff_gluing_inl W₂.toOther).mdifferentiable (by simp) _)
  · exact Canon.PreservesOrientationAt.comp (hφo _)
      (W₁.toOther.isOrientationPreserving_gluing_inr W₂.toOther w)
      (φ.mdifferentiable (by simp) _)
      ((W₁.toOther.contMDiff_gluing_inr W₂.toOther).mdifferentiable (by simp) _)
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨p, rfl⟩ := φ.surjective x
    rcases Γ.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩
    exacts [Or.inl ⟨w, rfl⟩, Or.inr ⟨w, rfl⟩]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨p, rfl⟩, q, hq⟩
      obtain ⟨y, rfl, -⟩ := Γ.inl_eq_inr_iff.1 (φ.injective hq.symm)
      exact ⟨_, ⟨y, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨⟨_, rfl⟩, _, (congrArg φ (Γ.inl_collar_zero y)).symm⟩
  · exact (hφI x).self_of_nhds
  · exact (hφO z).self_of_nhds

/-- **The seam.**  The collars of the middle surface make up one local diffeomorphism of its
product with the line. -/
theorem exists_otherSeam :
    ∃ σ : T.carrier × ℝ → X.toOther.carrier,
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (Canon.collarModel 2) ∞ σ ∧
      (∀ y z, otherLeft W₁ X j₁ (W₁.toOther.outCollar (y, z)) =
        σ (y, -Canon.Manifold.halfLineCoord z)) ∧
      ∀ y z, otherRight W₂ X j₂ (W₂.toOther.inCollar (y, z)) =
        σ (y, Canon.Manifold.halfLineCoord z) := by
  set Γ := W₁.toOther.gluing W₂.toOther
  refine ⟨h.otherDesc ∘ Γ.seam, fun q => (Γ.isLocalDiffeomorph_seam q).comp _ _
    (h.isLocalDiffeomorph_otherDesc _), fun y z => ?_, fun y z => ?_⟩
  · rw [h.otherLeft_eq]
    exact congrArg h.otherDesc (Γ.inl_collar₁ y z)
  · rw [h.otherRight_eq]
    exact congrArg h.otherDesc (Γ.inr_collar₂ y z)

end BordismB.IsGluing

end
