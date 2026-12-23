/-
The standard surgery link of Seifert type as a framed link in the 3-sphere.
-/
import Canon.Braid.Closure
import Canon.Export.Invariant.SeifertSurgeryBraid
import Canon.Knot.IntFramed
import Canon.Knot.Sphere

/-!
# The standard surgery link of Seifert type

A central unknot framed by an integer, one linear chain of framed unknots for each leg and, for
each handle of the base, a pair of `0`-framed unknots forming Borromean rings with the central one.

## Main definition

* `Export.IsSeifertSurgeryLink cs g b L`: `L` is that framed link for the legs `cs`, the genus `g`
  and the framing `b` of the centre.
-/

open scoped Manifold

namespace Export

/-- The framed link `L` in the 3-sphere is the *standard surgery link of Seifert type* of the legs
`cs`, the genus `g` and the central framing `b`: its component `p` carries the framing of the
strand `p`, which is `b` on the central unknot, the integers of the legs along the chains and `0`
on the handles, and, up to isotopy, the link is the closure of the surgery braid, the component
`p` through the slot `p`. So the chain of each leg starts at a positive clasp with the centre and
continues by positive clasps, and each handle is a Borromean pair with the centre.

See more: standard textbooks
Convention: the components are numbered, the centre first, then the legs in order, then the handles, and oriented along the braid; the 3-space sits in the sphere by inverse stereographic projection. The framings are `Export.seifertSurgeryFraming`, not the blackboard ones of the braid. -/
def IsSeifertSurgeryLink (cs : List (List ℤ)) (g : ℕ) (b : ℤ)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (1 + cs.flatten.length + 2 * g)) : Prop :=
  L.framing = seifertSurgeryFraming cs g b ∧
    ∃ (w : List (Fin (1 + cs.flatten.length + 2 * g - 1) × Bool))
      (L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        (1 + cs.flatten.length + 2 * g)),
      Braid.BraidGroup.mk _ (FreeGroup.mk w) = seifertSurgeryBraid cs g ∧
        Braid.IsClosedBraidFrom w id L₀ ∧ L.toLink.IsotopicB L₀.toSphere

end Export
