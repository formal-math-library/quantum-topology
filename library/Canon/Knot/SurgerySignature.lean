/-
The signature of a framed link in the 3-sphere as a surgery presentation.
-/
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.LinearAlgebra.Matrix.Inertia

/-!
# The signature of a surgery presentation

A framed link `L` in the 3-sphere describes a 4-manifold, its trace: the 4-ball with one 2-handle
for every component.  The second real homology of the trace has one generator for every
component, and in this basis its intersection form is the linking matrix of `L`.  The signature
`s(L)` of the presentation is therefore computed from the linking matrix.

## Main definitions

* `Knot.IntFramedLink.surgerySignature L`: the integer `s(L)`.
-/

open scoped Manifold

namespace Knot.IntFramedLink

/-- The signature `s(L)` of a framed link `L` in the 3-sphere, regarded as a surgery
presentation: the signature of the intersection form of the trace `W` of the surgery, the 4-ball
with 2-handles attached along `L`.  It is given here by the linking matrix, the real symmetric
matrix with the framings on the diagonal and the linking numbers of the components off it, as the
number of positive minus the number of negative eigenvalues.  That this is the signature of `W` is
`Kirby.IsTwoHandlebody.isSignature_iff_eq_surgerySignature`, and that the linking matrix is the
intersection form on the second homology of `W` is
`Kirby.IsTwoHandlebody.exists_linearEquiv_isIntersectionNumber`.  The signature is `0` for the empty
link, and it may be `0` for a link whose matrix is not zero.

For a framed link `L` of `ℝ³` one uses `L.toSphere`.

See more: standard textbooks
See more: lyubashenko-invariants-mcg p.55
Convention: the intersection form on the second real homology of the trace is written in the basis given by the handle cores capped off with Seifert surfaces, where it is the linking matrix; links are smooth, framings are self-linking numbers, and the sphere is oriented so that stereographic projection from ℝ³ keeps linking numbers, the trace being oriented as the 4-ball. -/
noncomputable def surgerySignature {n : ℕ}
    (L : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : ℤ :=
  ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature

end Knot.IntFramedLink
