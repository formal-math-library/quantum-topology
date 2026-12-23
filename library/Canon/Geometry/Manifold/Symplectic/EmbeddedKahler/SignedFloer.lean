/-
Lagrangian Floer cohomology over a commutative ring in Kähler submanifolds of a Hermitian space.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.FloerData
import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# Lagrangian Floer cohomology with signs

With a coherent system of orientations the rigid strips have signs, and the Floer complex is
defined over every commutative ring.  The orientations are those of
`Canon.HeegaardFloer.Holomorphic.Orientation`, compatible with gluing of strips and with spheres.
For simply connected spin Lagrangian submanifolds, as in Seidel–Smith, they are those of the
spin structures up to signs of the generators, which do not change the cohomology.

## Main definitions

* `EmbeddedKahler.FloerData.differentialOver`, `EmbeddedKahler.FloerData.cohomologyOver`.
-/

open HeegaardFloer

noncomputable section

namespace EmbeddedKahler.FloerData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {Y : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}
  (D : FloerData Y η L₀ θ₀ L₁ θ₁) (R : Type) [CommRing R]
  (o : CoherentOrientation {D.J} D.firstSet D.secondSet)

/-- The Floer differential over the ring `R`: a generator `y` goes to the sum of the generators
`x` weighted by the signed number of rigid strips from `x` at `-∞` to `y` at `+∞`.  For submanifolds
with spin structures one coherent system gives the signs of the spin structures
(`SpinFloer.exists_forall_differentialOver_eq`), and so does every system up to signs of the
generators, if they are simply connected (`SpinFloer.exists_differentialOver_eq`).  So the choice of
`o` is harmless: for simply connected submanifolds two of them differ by signs of the generators
(`FurtherNotions.KahlerFloer.exists_signs`). That the sums and counts are finite is not required of the
data: it is proved for all of them, in `FurtherNotions.KahlerFloer.finite_generator` and
`FurtherNotions.KahlerFloer.finite_rigidStrips`.

See more: seidel-smith-link-invariant-symplectic p.30
Convention: wider: signs from any coherent system, an argument; it trivialises the orientation group of each generator, so that the signs are numbers; only rigid strips have signs, other orbits are not counted, and the sums and counts are finite, as the submanifolds are compact and exact. -/
def differentialOver : (D.Generator →₀ R) →ₗ[R] (D.Generator →₀ R) :=
  Finsupp.linearCombination R fun y => ∑ᶠ x : D.Generator,
    Finsupp.single x (o.signedCount D.J x y (fun _ => True) : R)

/-- The Floer cohomology in degree `k` with coefficients in the ring `R`, for the coherent
orientations `o`.  For simply connected submanifolds it does not depend on `o`
(`FurtherNotions.KahlerFloer.nonempty_cohomologyOver_equiv`), and if they have spin structures, it is
the cohomology with the signs of the spin structures (`SpinFloer.nonempty_cohomologyOver_equiv`).
In dimension two and more, simply connected submanifolds have spin structures if their tangent
bundles become trivial when two directions are added, as for products of spheres
(`SpinFloer.exists_caps`).  For simply connected, stably framed submanifolds the differential
squares to zero (`FurtherNotions.KahlerFloer.differentialOver_comp_self`), so this is the cohomology of
a cochain complex.  For products of two-spheres in a fibre of the adjoint quotient, as in the
source, it does not depend on the data, and it stays the same when the fibre and the two products
move along a path (`SeidelSmith.sameSigned_of_areJoined`).

See more: seidel-smith-link-invariant-symplectic p.30
Convention: wider: signs from any coherent system, an argument; where both submanifolds are simply connected and spin, as the source's spheres, all are those of the spin structures up to generator signs; the quotient is by boundaries that are cocycles; independence of data is not built in. -/
def cohomologyOver (k : ℤ) : Type :=
  gradedCohomology (D.differentialOver R o)
    (fun i => Finsupp.supported R R {x | D.HasDegree x i}) k
deriving AddCommGroup, Module R

end EmbeddedKahler.FloerData
