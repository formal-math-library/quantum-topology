/-
The `L²` inner product of infinitesimal deformations of a singular connection on the 3-sphere.
-/
import Canon.InstantonFloer.Orbifold
import Canon.InstantonFloer.Perturbation
import Mathlib.Algebra.Lie.TraceForm

/-!
# The `L²` inner product on the tangent spaces of the space of singular connections

On the 3-sphere with the orbifold metric of a link, a tangent vector at a singular connection is a
1-form with values in `su(2)`, here the imaginary quaternions with the commutator as bracket.  Two
of them are paired by integrating minus the Killing form of `∗b` wedged with `b'`.

## Main definition

* `InstantonFloer.l2InnerProduct`: the pairing `⟨b, b'⟩ = ∫ -tr(∗b ∧ b')`.
-/

open scoped Quaternion
open SingularInstanton

noncomputable section

namespace InstantonFloer

attribute [local instance] LieRing.ofAssociativeRing

/-- The `L²` inner product of two 1-forms `b`, `b'` on the 3-sphere with values in the Lie algebra
`su(2)` of imaginary quaternions, for the Riemannian metric with Gram matrix `G` in the
left-invariant frame: `⟨b, b'⟩ = ∫ -tr(∗b ∧ b')`, where `∗` is the Hodge star of the metric and
`tr` is the Killing form.  With `∗b` given by its components `(∗b)_a` on `(e_{a+1}, e_{a+2})`, the
integrand is `-∑ₐ tr((∗b)_a, b'_a)` times the volume form of the round sphere.  It does not
depend on a base connection.  For the orbifold metric of a link it is the inner product of
tangent vectors of the space of singular connections.

See more: kronheimer-mrowka-unknot-detector p.27
See more: kronheimer-mrowka-unknot-detector p.27
Convention: the closed manifold is the 3-sphere, bundle trivialised off the link; `G` is any field of Gram matrices; the Killing form is that of all quaternions, on imaginary ones the form of `su(2)`; written for all pairs of forms, `0` if the integrand is not integrable, square-integrable being the source's. -/
def l2InnerProduct (G : Gram) (b b' : Form) : ℝ :=
  sphereIntegral fun x => -∑ a, killingForm ℝ ℍ[ℝ] (starOne G b a x) (b' a x)

end InstantonFloer
