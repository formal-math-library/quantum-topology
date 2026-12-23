/-
Wedges of Moore spectra.
-/
import Canon.Topology.MooreSpace
import Canon.Topology.StableSpace

/-!
# Wedges of Moore spectra

A Moore spectrum is a formal suspension of a Moore space, and a wedge of Moore spectra is a sum of
such spectra, each with a degree of its own.  When the degrees are bounded below, the wedge is
again a formal suspension of a pointed space: the summand of degree `d + n` is the formal `d`-fold
suspension of the `n`-fold reduced suspension of its Moore space.  Being such a wedge is a property of
the stable homotopy type.

## Main definition

* `FurtherTheorems.MooreWedge.IsWedgeOfMooreSpectra W`: the formal suspension `W` is stably homotopy
  equivalent to a wedge of Moore spectra.
-/

open CategoryTheory Limits Topology

namespace FurtherTheorems.MooreWedge

/-- The formal suspension `W` is a *wedge of Moore spectra*, up to stable homotopy equivalence: there
are pointed Moore spaces `M j`, natural numbers `n j` and an integer `d` such that `W` is stably
homotopy equivalent to the formal `d`-fold suspension of the wedge of the `n j`-fold reduced
suspensions of the spaces `M j`.  The wedge is the coproduct of pointed spaces, and its summand with
the index `j` gives the Moore spectrum `Σ^(d + n j) (M j)`.  Equivalently `W` is a formal suspension
of a wedge of Moore spaces
(`FurtherTheorems.MooreWedge.isWedgeOfMooreSpectra_iff_exists_isMooreSpace`).

See more: lipshitz-sarkar-steenrod-square p.2
See more: lipshitz-sarkar-steenrod-square p.30
Convention: a spectrum is a pointed space with an integer, `Topology.FormalSuspension`, and a Moore spectrum is a formal suspension of a Moore space; a wedge has any number of summands, with degrees that are bounded below. -/
def IsWedgeOfMooreSpectra (W : FormalSuspension.{0}) : Prop :=
  ∃ (J : Type) (M : J → PointedTopCat.{0}) (n : J → ℕ) (d : ℤ),
    (∀ j, ∃ (G : Type) (_ : AddCommGroup G) (m : ℕ), IsMooreSpace G m (M j).right) ∧
      W.StablyEquivalent ⟨∐ fun j => (PointedTopCat.iteratedSuspension (n j)).obj (M j), d⟩

end FurtherTheorems.MooreWedge
