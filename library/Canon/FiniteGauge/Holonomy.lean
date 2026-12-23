/-
The holonomy of a principal bundle with discrete structure group at a point of a fibre.
-/
import Canon.FiniteGauge.PrincipalBundle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The holonomy of a principal bundle with discrete structure group

A principal `Γ`-bundle `P` over a space `X`, with a point `e` of its fibre over `x`, has a
holonomy (or monodromy) homomorphism from the fundamental group of `X` at `x` to `Γ`: a loop at
`x` lifts to a path in the total space starting at `e`, and the end point of the lift is `e`
moved by an element of `Γ`.  Over a connected base this is the map which identifies the
isomorphism classes of bundles with the homomorphisms up to conjugation.

## Main definitions

* `FiniteGauge.PrincipalBundleB.holonomy P e`: the holonomy of `P` at the point `e`.
-/

universe u v

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The holonomy, or monodromy, homomorphism of the principal `Γ`-bundle `P` at a point `e` of
its fibre over the point `x` of the base: a homomorphism from the fundamental group of the base
at `x` to the structure group `Γ`.  A loop at `x` has exactly one lift to the total space that
starts at `e`; this lift ends in the fibre over `x`, hence at `e` moved by exactly one element
`h` of `Γ`, and the homomorphism sends the class of the loop to `h`.  The group `Γ` is any group,
with the discrete topology, and the base is any space.  The value is Mathlib's
`IsQuotientCoveringMap.fundamentalGroupToMulOpposite` for the action of `Γᵐᵒᵖ` on the total
space, whose values lie in `Γᵐᵒᵖᵐᵒᵖ`, read in `Γ`.

See more: standard textbooks
See more: freed-quinn-finite-gauge-group p.4
See more: freed-quinn-finite-gauge-group p.5
Convention: taken at a point `e` of the fibre over the base point, the choice behind the source's "up to conjugation"; the structure group acts on the right and `e · h` is the end of the lift from `e`; a homomorphism for Mathlib's product of classes of loops, which runs its right factor first. -/
noncomputable def holonomy (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x}) :
    FundamentalGroup X x →* Γ :=
  (MulEquiv.opOp Γ).symm.toMonoidHom.comp
    (P.isQuotientCoveringMap.fundamentalGroupToMulOpposite e)

end PrincipalBundleB

end FiniteGauge
