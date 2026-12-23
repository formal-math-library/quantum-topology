/-
Fox colourings of a link of the 3-sphere, as homomorphisms from the group of the link to a
dihedral group.
-/
import Canon.Knot.PeripheralPair
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Fox `p`-colourings of a link

The group of a link `L` of the 3-sphere is the fundamental group of the complement of `L`.  A Fox
`p`-colouring of `L` is a homomorphism from this group to the dihedral group `D_p` of order `2p`
that sends every meridian of `L` to a reflection; the number of these homomorphisms is written
`Col_p(L)` in the problem list on invariants of knots and 3-manifolds.

## Main definitions

* `Knot.Link.IsFoxColouring L p ρ`: the homomorphism `ρ` from the group of `L` to `D_p` sends
  every meridian of `L` to a reflection.
* `Knot.Link.foxColourings L p x`: the set of these homomorphisms, for the group at the base
  point `x`; `Col_p(L)` is the number of its elements.
-/

open scoped Manifold
open Metric

namespace Knot

namespace Link

variable {n : ℕ}

/-- A homomorphism `ρ` from the group of a link `L` of the 3-sphere, at a base point `x` of the
complement, to the dihedral group `D_p` of order `2p` is a Fox `p`-colouring of `L` when it sends
every meridian of every component of `L` to a reflection.  The homomorphisms that send all the
meridians to one and the same reflection, the constant colourings, are included.

See more: ohtsuki-problems-invariants p.160
See more: ohtsuki-problems-invariants p.160
Convention: the description by homomorphisms of the link group, which the source gives next to the one by quandle homomorphisms, is the definition; the base point of the complement is an argument; for `p = 0` the group `D_p` is the infinite dihedral group. -/
def IsFoxColouring (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (p : ℕ)
    {x : L.complement} (ρ : FundamentalGroup L.complement x →* DihedralGroup p) : Prop :=
  ∀ (i : Fin n) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
    ρ g ∈ Set.range (DihedralGroup.sr : ZMod p → DihedralGroup p)

/-- The set of the Fox `p`-colourings of a link `L` of the 3-sphere: the homomorphisms from the
group of `L`, at the base point `x` of the complement, to the dihedral group `D_p` of order `2p`
that are Fox `p`-colourings of `L`, that is, send every meridian of `L` to a reflection.  The
constant colourings belong to the set, and the number `Col_p(L)` of `p`-colourings of `L` is the
number of its elements.

See more: ohtsuki-problems-invariants p.160
See more: ohtsuki-problems-invariants p.160
Convention: the description by homomorphisms of the link group, which the source gives as equivalent to the one by quandle homomorphisms, is the definition; the base point of the complement is an argument; for `p = 0` the group `D_p` is the infinite dihedral group. -/
def foxColourings (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (p : ℕ)
    (x : L.complement) : Set (FundamentalGroup L.complement x →* DihedralGroup p) :=
  {ρ | L.IsFoxColouring p ρ}

end Link

end Knot
