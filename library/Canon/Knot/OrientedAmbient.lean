/-
Ambient isotopy of oriented knots.
-/
import Canon.Topology.Isotopy
import Mathlib.Analysis.Complex.Circle

/-!
# Ambient isotopy of oriented knots

An oriented knot in a space `M` is given by a parametrisation `γ : Circle → M`; the orientation
is the direction in which `γ` runs through its image when the circle is run counterclockwise.
Two oriented knots are ambient isotopic when a homeomorphism of `M`, isotopic to the identity,
carries the first onto the second and the orientation of the first to that of the second.

## Main definitions

* `Knot.OrientedAmbientIsotopic γ γ'`: the relation of ambient isotopy of oriented knots.
-/

namespace Knot

variable {M : Type*} [TopologicalSpace M]

/-- Two parametrised knots `γ γ' : S¹ → M` in a space `M` are *ambient isotopic as oriented
knots* if there are a homeomorphism `g` of `M` isotopic to the identity (the end of a continuous
family of homeomorphisms of `M` starting at the identity) and a homeomorphism `θ` of the circle
homotopic to the identity such that `g ∘ γ = γ' ∘ θ`.  Thus `g` maps the image of `γ` onto the
image of `γ'`, and it carries the direction of `γ` to the direction of `γ'`, since `θ` preserves
the orientation of the circle.

See more: purcell-hyperbolic-knot-theory p.14
See more: hass-lagarias-pippenger-complexity p.7
Convention: an oriented knot is given by a parametrisation by the unit circle, run counterclockwise; two parametrisations differing by a homeomorphism of the circle homotopic to the identity define the same oriented knot. -/
def OrientedAmbientIsotopic (γ γ' : Circle → M) : Prop :=
  ∃ (g : M ≃ₜ M) (θ : Circle ≃ₜ Circle), (Homeomorph.refl M).IsotopicB g ∧
    (θ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle) ∧ ∀ z, g (γ z) = γ' (θ z)

end Knot
