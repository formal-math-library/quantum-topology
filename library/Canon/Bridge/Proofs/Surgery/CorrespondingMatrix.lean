/-
Linking matrices of corresponding framed links of the two parts of the library.
-/
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Knot.IntFramed

/-!
# Linking matrices of corresponding framed links

An integer framed link `Knot.IntFramedLink` of space corresponds to a framed link
`Canon.SpatialFramedLink` when, for a numbering of the components, it is the link of period one
read by `t ↦ t / 2π` with the framing numbers.

## Main results

* `Knot.IntFramedLink.linkingMatrix_eq_submatrix`: corresponding framed links have the same
  linking matrix in the numbering.
-/

open scoped Manifold ContDiff

namespace Knot.IntFramedLink

variable {k : ℕ} {L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
  {F : Canon.SpatialFramedLink} {e : Fin k ≃ Fin F.numComponents}

/-- Corresponding framed links have the same linking matrix in the numbering. -/
theorem linkingMatrix_eq_submatrix (hl : L.toLink = Link.ofPeriodOne F.toLink e)
    (hf : ∀ i, L.framing i = F.framingNumber (e i)) :
    L.toSphere.toLink.linkingMatrix L.framing = F.linkingMatrix.submatrix e e := by
  have hf' : L.framing = fun i => F.framingNumber (e i) := funext hf
  rw [show L.toSphere.toLink = L.toLink.toSphere from rfl, hl, hf',
    Link.linkingMatrix_toSphere_ofPeriodOne]

end Knot.IntFramedLink
