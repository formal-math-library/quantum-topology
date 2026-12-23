/-
The oriented knot complement theorem of Gordon and Luecke: proof.
-/
import Canon.Knot.GordonLuecke.Oriented.Statements
import Canon.Bridge.Proofs.Knot.OrientedComplement
import Canon.Bridge.Proofs.Knot.PolygonIsotopy
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.PiecewiseLinear.BoxChart

/-!
# Proof of the oriented knot complement theorem

The two knots are topologically ambient isotopic by the theorem for tame knots.  One chart of
the sphere reads both as polygons in a box of 3-space; there the isotopy is made piecewise linear.
-/

open Set Metric

namespace Knot

/-- Piecewise linear knots in the 3-sphere whose complements are homeomorphic by a map that
preserves orientation are piecewise linearly ambient isotopic.

Route: the knots are tame (`Knot.IsPiecewiseLinearKnot.isTame`), hence topologically ambient
isotopic by `Canon.areAmbientIsotopic_of_orientationPreserving_homeomorph_compl_proved`, which
follows the published reduction to the surgery theorem. If the knots are not both trivial, their
exteriors are homeomorphic
(`Canon.GordonLuecke.isUnknotInSphere_or_exists_homeomorph_knotExterior`); by the surgery theorem
(`Canon.areHomeoEquivalent_standardCircle_of_surgery_homeomorph_sphere_proved`) meridians go to
meridians, so the homeomorphism extends to the sphere, and there it is isotopic to the identity,
because it preserves orientation (`Canon.areIsotopic_refl_of_isOrientationPreservingAt`). In all,
this is `Knot.ambientIsotopic_of_orientationPreserving_homeomorph_compl`. Departure: that
topological isotopy of piecewise linear knots gives a piecewise linear one is proved here through
polygons: `Knot.exists_piecewiseLinear_boxChart` reads both knots in a box,
`Knot.exists_link_forall_path_polygonPath` rounds them to smooth knots,
`Knot.Link.isotopicB_or_reverse_of_ambientIsotopic_carrier_toSphere` makes these smoothly isotopic,
and `Knot.boxIsotopic_of_ambientIsotopic_stereoInv` turns the paths of inscribed polygons into
piecewise linear isotopies by `PiecewiseLinear.boxIsotopic_of_continuousOn`. -/
theorem plAmbientIsotopic_of_orientationPreserving_homeomorph_compl_proved
    (K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h₁ : IsPiecewiseLinearKnot K₁) (h₂ : IsPiecewiseLinearKnot K₂)
    (h : ∃ f : ↥K₁ᶜ ≃ₜ ↥K₂ᶜ, Sphere.IsOrientationPreserving f) :
    PLAmbientIsotopic K₁ K₂ := by
  obtain ⟨f, hf⟩ := h
  have htop := ambientIsotopic_of_orientationPreserving_homeomorph_compl h₁ h₂ hf
  obtain ⟨R, G, -, hread, htransfer⟩ := exists_piecewiseLinear_boxChart h₁ h₂
  obtain ⟨n₁, v₁, hi₁, hR₁, e₁⟩ := hread K₁ (Or.inl rfl)
  obtain ⟨n₂, v₂, hi₂, hR₂, e₂⟩ := hread K₂ (Or.inr rfl)
  have key : ∀ P : Set (Fin 3 → ℝ), G.symm '' ((fun X => G (stereoInv (WithLp.toLp 2 X))) '' P) =
      stereoInv '' (WithLp.toLp 2 '' P) := fun P => by
    simp only [image_image, Homeomorph.symm_apply_apply]
  have hs := htop.image G.symm
  rw [← e₁, ← e₂, key, key] at hs
  rw [← e₁, ← e₂]
  refine htransfer _ _ ?_ (boxIsotopic_of_ambientIsotopic_stereoInv hi₁ hi₂ hR₁ hR₂ hs)
  rintro _ ⟨⟨i, s⟩, ⟨-, hs0, hs1⟩, rfl⟩
  exact mem_closedBall_zero_iff.2
    ((PiecewiseLinear.norm_polygonPath_le v₁ i ⟨hs0, hs1.le⟩).trans hR₁.le)

end Knot
