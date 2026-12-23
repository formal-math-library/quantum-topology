/-
The blocks of planar patterns have planar shadows.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.Shapes
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Profile

/-!
# Planar patterns have planar shadows

## Main results

* `Geometry.SimplicialComplex.ShadowPicture.BlockPattern.IsPlanarOn.hasPlanarShadows`: the arcs of
  a planar pattern have embedded strips that are apart.
-/

open Canon.CraneYetter
open Canon (groundPoint)

noncomputable section

namespace Geometry.SimplicialComplex.ShadowPicture

/-- The strips of the arcs of a planar pattern are embedded and apart. -/
theorem BlockPattern.IsPlanarOn.hasPlanarShadows {P : BlockPattern} {J : Finset (Fin 10)}
    (h : P.IsPlanarOn (J : Set (Fin 10))) : HasPlanarShadows P.arcs J := by
  intro i hi j hj q q' hq hq' e
  obtain ⟨h1, h2, h3⟩ := h.groundPoint_ribbonTube_inj hi hj (p := (q.1, (q.2 : ℂ)))
    (p' := (q'.1, (q'.2 : ℂ))) (by simpa using hq) (by simpa using hq') e
  exact ⟨h1, Prod.ext h2 (by simpa using h3)⟩

end Geometry.SimplicialComplex.ShadowPicture

end
