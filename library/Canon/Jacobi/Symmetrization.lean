import Canon.Jacobi.Reorderings
import Canon.Jacobi.TangleLift
import Canon.Lemmas.Jacobi.SymmetrizationAll

/-!
# The symmetrization map from coloured legs to legs on strands

The free legs of each colour of a list of colours of a Jacobi diagram are placed on a strand of
their own, in all possible orders, and the results are averaged; the other components of the
skeleton and the other colours stay as they are. For one colour this is the symmetrization map
at that colour; for all the colours of the open diagrams with `m` colours it is the map to the
space of diagrams on `m` strands.
-/

noncomputable section

namespace Jacobi

/-- The symmetrization map along a list `l` of distinct labels, the analogue for diagrams of the
Poincaré–Birkhoff–Witt map. For one label `x` it is the map `χ_x : A(∗_x ∪ X) → A(↑_x ∪ X)`: the
legs labelled `x` are free in the source space (`κ x` is an asterisk) and lie on an oriented
interval in the target space (`κ' x` is an interval), and the collection `X` of the other
components, the sites `t ≠ x` with their kinds `κ' t = κ t`, is not touched. The map sends a
diagram to the average, over all ways of ordering the legs of every label `s` of `l`, of the
diagram with the legs labelled `s` placed in that order along the interval of `s`: the sum of
these diagrams (`Jacobi.TangleDiagram.reorderings`), divided by their number, that is, multiplied
by the inverses of the factorials of the numbers of legs of the labels of `l`. For several labels
it is the composite of the maps `χ_x` at the labels of the list, taken in any order.

See more: bar-natan-le-thurston-wheels p.9
See more: cdm-vassiliev-book p.157

Convention: the sources' label `x` is an entry of the list `l`; their collection `X` of other components is the sites outside the list, which keep kinds and legs; a label of the list becomes an oriented interval, not a circle; for several labels it is the composite of the one-label maps, for none the identity. -/
def symmetrization (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (l : List S)
    (κ κ' : S → SiteKind) (hl : l.Nodup)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ' :=
  TangleSpace.lift
    (fun D => (l.map fun s => ((D.numLegs s).factorial : k)⁻¹).prod •
      ((D.reorderings l).map (TangleSpace.of k κ')).sum)
    (TangleSpace.reorderingSum_iso hl h hκ fun n => (n.factorial : k)⁻¹)
    (TangleSpace.reorderingSum_swapSlots hl h hκ fun n => (n.factorial : k)⁻¹)
    (TangleSpace.reorderingSum_ihx hl h hκ fun n => (n.factorial : k)⁻¹)
    (TangleSpace.reorderingSum_stu hl h hκ fun n => (n.factorial : k)⁻¹)
    (TangleSpace.reorderingSum_link hl h hκ fun n => (n.factorial : k)⁻¹)

end Jacobi

end
