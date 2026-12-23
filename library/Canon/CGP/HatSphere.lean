/-
The decorated spheres `Ŝ_k` together with their orientation-reversing diffeomorphism.
-/
import Canon.CGP.Sphere

/-!
# The decorated spheres `Ŝ_k` with their flips

Blanchet, Costantino, Geer and Patureau-Mirand fix, together with each decorated sphere `Ŝ_k`,
an orientation-reversing diffeomorphism `f` of the sphere which exchanges its two marked points
coloured by `V_0` and, for `k ≠ 0`, fixes its marked point coloured by `σ^k`.  Such a map carries
the sphere `Ŝ_k` with the opposite orientation to the sphere `Ŝ_{-k}`, which is how the state
spaces of the two are paired.

## Main definitions

* `CGP.DecoratedSurface.IsHatSphere k S f`: `S` is the decorated sphere `Ŝ_k` and `f` is an
  orientation-reversing diffeomorphism of it of this kind.
-/

open scoped Manifold ContDiff
open BordismB QuantumGroup.UnrolledSl2

namespace CGP

namespace DecoratedSurface

variable {r : ℕ} [NeZero r]

/-- The pair `(S, f)` is the **decorated sphere `Ŝ_k` with its diffeomorphism `f`**, for an
integer `k`: the decorated surface `S` at level `r` is the sphere `Ŝ_k` (`CGP.sphere r k`), the
sphere `S²` with the zero Lagrangian subspace whose marked points are a point coloured by `V_0`
with the sign `+`, for `k ≠ 0` a point coloured by `σ^k` with the sign `+`, and a point coloured
by `V_0` with the sign `-`; and `f` is a diffeomorphism of the sphere onto itself which

* reverses the orientation,
* exchanges the two marked points coloured by `V_0`: it carries each of them to the other,
* for `k ≠ 0`, fixes the marked point coloured by `σ^k`.

See more: bcgp-non-semisimple-tqft p.26
See more: bcgp-non-semisimple-tqft p.16
Convention: any level `r ≥ 1` is allowed, the source's being `r ≥ 2`, odd or twice odd; the places of the marked points, their framings and the base point of `Ŝ_k` are those of `CGP.sphere`; `f` is any map with the three properties, the source fixing one without naming it; on the base point and framings it is free. -/
def IsHatSphere (k : ℤ) (S : DecoratedSurface r)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) : Prop :=
  S = sphere r k ∧ S.surface.orientation.Reverses S.surface.orientation f ∧
    (∀ p ∈ S.marks, p.colour = typicalModule r 0 →
      ∃ q ∈ S.marks, q ≠ p ∧ q.colour = typicalModule r 0 ∧ f p.pt = q.pt) ∧
    (k ≠ 0 → ∀ p ∈ S.marks, p.colour = sigmaModule r k → f p.pt = p.pt)

end DecoratedSurface

end CGP
