/-
Smooth or piecewise linear ambient isotopy of links agrees with ambient isotopy.
-/
import Canon.Bridge.Proofs.Knot.PolygonIsotopy
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.LinkAmbientOrient
import Canon.Lemmas.Links3.Proofs.Knot.LinkIsotopy
import Canon.Lemmas.PiecewiseLinear.BoxChart

/-!
# Ambient isotopy of smooth links and of piecewise linear knots

`Knot.AmbientIsotopic` asks for an isotopy by homeomorphisms.  For smooth links of the 3-sphere or
of Euclidean 3-space there is then a smooth isotopy, up to the numbering and the directions of the
components, and for piecewise linear knots of the 3-sphere there is a piecewise linear one.

## Main results

* `Knot.Link.ambientIsotopic_carrier_iff_sphere`: smooth links of the 3-sphere.
* `Knot.Link.ambientIsotopic_carrier_iff`: smooth links of Euclidean 3-space.
* `Knot.plAmbientIsotopic_iff_ambientIsotopic`: piecewise linear knots.
-/

noncomputable section

open scoped Manifold
open Metric Set

namespace Knot

namespace Link

variable {n : ℕ}

/-- **Ambient isotopy of smooth links of the 3-sphere is smooth isotopy**: the images of two smooth
links with equally many components are ambient isotopic exactly when the links are smoothly isotopic
up to the numbering and the directions of the components. -/
theorem ambientIsotopic_carrier_iff_sphere
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} :
    AmbientIsotopic L.carrier L'.carrier ↔ L.UnorientedEquivalent L' := by
  refine ⟨fun h => ?_, UnorientedEquivalent.ambientIsotopic_carrier⟩
  obtain ⟨ε, g, σ, θ, hg, hθ, h⟩ := exists_reorient_orientedLinkAmbientIsotopic
    (fun i => (L.contMDiff i).continuous) L.periodic (fun _ _ _ _ e => L.injective e) L' h
  have h' : (L'.reorient ε).Equivalent L :=
    Checks.OrientedLinkEquivalence.orientedLinkEquivalent_iff_equivalent.1
      ⟨g, σ, θ, preservesSphereOrientation_of_isotopicB_refl hg, hθ, h⟩
  exact ((unorientedEquivalent_reorient L' ε).trans h'.unorientedEquivalent).symm

/-- **Ambient isotopy of smooth links of Euclidean 3-space is smooth isotopy**, up to the numbering
and the directions of the components. -/
theorem ambientIsotopic_carrier_iff {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    AmbientIsotopic L.carrier L'.carrier ↔ L.UnorientedEquivalent L' := by
  constructor
  · intro h
    obtain ⟨ε, h⟩ := exists_reorient_orientedLinkAmbientIsotopic
      (fun i => (L.contMDiff i).continuous) L.periodic (fun _ _ _ _ e => L.injective e) L' h
    exact ((unorientedEquivalent_reorient L' ε).trans
      (Published3.Links.orientedLinkAmbientIsotopic_iff_equivalent.1 h).unorientedEquivalent).symm
  · rintro ⟨σ, ε, h⟩
    have h' := (Published3.Links.orientedLinkAmbientIsotopic_iff_equivalent.2
      h.equivalent).ambientIsotopic
    change AmbientIsotopic ((L.reindex σ).reorient ε).carrier L'.carrier at h'
    rwa [carrier_reorient, carrier_reindex] at h'

end Link

/-- **Ambient isotopy of piecewise linear knots** of the 3-sphere is piecewise linear ambient
isotopy. -/
theorem plAmbientIsotopic_iff_ambientIsotopic
    {K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h₁ : IsPiecewiseLinearKnot K₁)
    (h₂ : IsPiecewiseLinearKnot K₂) : PLAmbientIsotopic K₁ K₂ ↔ AmbientIsotopic K₁ K₂ := by
  constructor
  · rintro ⟨h, ⟨hc, -⟩, hh, h0, h1⟩
    have h0' : (hh 0).homeomorph.symm '' K₁ = K₁ := by
      rw [Homeomorph.image_symm]
      exact (preimage_eq_iff_eq_image (hh 0).bijective).2 h0.symm
    refine ⟨fun t => (hh 0).homeomorph.symm.trans ((hh t).homeomorph), ?_, ?_, ?_⟩
    · exact hc.comp (((hh 0).homeomorph.symm.continuous.comp continuous_snd).prodMk continuous_fst)
    · exact (hh 0).homeomorph.symm_trans_self
    · change (fun x => h ((hh 0).homeomorph.symm x, 1)) '' K₁ = K₂
      rw [← h1]
      conv_rhs => rw [← h0', image_image]
  · intro h
    obtain ⟨R, G, -, hread, htransfer⟩ := exists_piecewiseLinear_boxChart h₁ h₂
    obtain ⟨n₁, v₁, hi₁, hR₁, rfl⟩ := hread K₁ (Or.inl rfl)
    obtain ⟨n₂, v₂, hi₂, hR₂, rfl⟩ := hread K₂ (Or.inr rfl)
    refine htransfer _ _ ?_ (boxIsotopic_of_ambientIsotopic_stereoInv hi₁ hi₂ hR₁ hR₂ ?_)
    · rintro _ ⟨⟨i, s⟩, ⟨-, hs0, hs1⟩, rfl⟩
      exact mem_closedBall_zero_iff.2
        ((PiecewiseLinear.norm_polygonPath_le v₁ i ⟨hs0, hs1.le⟩).trans hR₁.le)
    · have hs := h.image G.symm
      simpa only [image_image, Homeomorph.symm_apply_apply] using hs

end Knot
