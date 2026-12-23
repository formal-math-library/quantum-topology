/-
The closed model surface of the other part of the library is the standard surface.
-/
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.PointedModel

/-!
# The closed model surface is homeomorphic to the standard surface

`Canon.HandlebodyProfile.Surface g`, the rounded boundary of the standard handlebody, is
homeomorphic to `Surface.standard g`.

## Main results

* `Surface.nonempty_homeomorph_closedModel_standard`: the homeomorphism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- The closed model surface of genus `g` is homeomorphic to the standard surface of genus `g`. -/
theorem nonempty_homeomorph_closedModel_standard (g : ℕ) :
    Nonempty (Canon.HandlebodyProfile.Surface g ≃ₜ standard g) := by
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  obtain ⟨e, hed, heb, -⟩ := Canon.exists_bijective_standardSurface
    (standardOrientation g).toOther (isSurfaceOfType_standard g) (Homeomorph.refl (standard g))
  exact ⟨(hed.diffeomorphOfBijective heb).toHomeomorph.symm⟩

end Surface
