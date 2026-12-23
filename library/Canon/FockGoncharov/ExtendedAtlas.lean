import Canon.FockGoncharov.DecorationInvolution

/-!
# The `A`-atlas with the charts moved by the involutions of the holes

The involutions of the holes act on the moduli space of twisted decorated `SL₂`-local systems by
positive birational transformations, which need not be cluster transformations, so they need not
carry the charts of the trivalent ribbon graphs to charts of ribbon graphs. Adding their images
gives the positive atlas of this space for which the canonical functions of laminations with any
orientations of the holes are good Laurent polynomials.

## Main definitions

* `FockGoncharov.extendedAAtlas`: the charts of the ribbon graphs and their images under the
  action of the involutions of the holes.
-/

namespace FockGoncharov

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The atlas of the moduli space of twisted decorated `SL₂`-local systems on the surface of `Γ`
which has, besides the chart of every trivalent ribbon graph of the surface, the image of that
chart under every element of the group `(ℤ/2ℤ)ⁿ` of involutions of the holes. The chart `(σ, w)`
is the chart `aAtlas Γ w`, reached from `Γ` by the flips of `w`, composed with the involution
`decorationInvolution Γ σ`; the charts `(∅, w)` are the charts of the ribbon graphs.

These are the charts of the positive space which the source attaches to a positive scheme with
an action of a group by positive birational transformations, here the `A`-space with the action
of `(ℤ/2ℤ)ⁿ`: one chart for each morphism of its coordinate groupoid into the object of `Γ`, all
read in the coordinates of that object.

See more: fock-goncharov-moduli-local-systems p.55
See more: fock-goncharov-moduli-local-systems p.196
Convention: the positive space of p.55, Example 2, given by its charts in the function field of the chart of Γ, one for each morphism into that chart: a group element σ (p.196) after a flip sequence from Γ, so charts repeat. -/
noncomputable def extendedAAtlas (c : Finset Γ.Hole × List E) (e : E) :
    FractionRing (MvPolynomial E ℤ) :=
  decorationInvolution Γ c.1 (aAtlas Γ c.2 e)

end FockGoncharov
