/-
Lemmas only: the inclusion of a thickened surface in another one.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Thickening
import Canon.Lemmas.Manifold.Orientation.OpensMap

/-!
# Parts of thickened surfaces

## Main definition

* `BareCurves.includeSurface h`: the inclusion of a thickened surface in another one.

## Main result

* `BareCurves.preserves_includeSurface`: it preserves the orientation.

This file contains a definition for lemmas only.
-/

open Manifold SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {F G : Set ℂ} (h : thickening F ≤ thickening G)

/-- The inclusion of thickened surfaces. -/
def includeSurface (m : thickening F) : thickening G :=
  ⟨m, h m.2⟩

/-- The inclusion of thickened surfaces preserves the orientation. -/
theorem preserves_includeSurface : ContMDiff (𝓡 3) (𝓡 3) ∞ (includeSurface h) ∧
    (thickeningOrientation F).Preserves (thickeningOrientation G) (includeSurface h) :=
  ⟨contMDiff_opens_iff.2 contMDiff_subtype_val, Orientation.preserves_restrictOpens_of_eq
    contMDiff_id (fun _ => Orientation.preservesAt_id _ _) fun _ => rfl⟩

end BareCurves
