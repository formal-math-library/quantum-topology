/-
The deck transformations of the elements of the peripheral subgroups.
-/
import Canon.Hyperbolic.EnhancedHom
import Mathlib.Topology.Homotopy.Lifting

/-!
# Peripheral deck transformations

The deck group of the universal cover of a punctured surface is the fundamental group, seen from any
point of the cover.  The elements of the peripheral subgroups do not depend on that point.

## Main definitions

* `Hyperbolic.IsPeripheralDeck hp g`: the deck transformation `g` is that of an element of a
  peripheral subgroup of the fundamental group.
-/

namespace Hyperbolic

/-- The deck transformation `g` of the universal cover `p : E → S` is *peripheral*: seen from some
point `e` of `E`, it is the deck transformation of an element of a peripheral subgroup of
`π₁(S, p e)`. -/
def IsPeripheralDeck {S : Type*} [TopologicalSpace S] {E : Type*} [TopologicalSpace E]
    {G : Type*} [Group G] [MulAction G E] {p : E → S} (hp : IsQuotientCoveringMap p G) (g : G) :
    Prop :=
  ∃ (e : E) (π : Subgroup (FundamentalGroup S (p e))), IsPeripheralSubgroup (p e) π ∧
    ∃ γ ∈ π, hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩ γ = MulOpposite.op g

end Hyperbolic
