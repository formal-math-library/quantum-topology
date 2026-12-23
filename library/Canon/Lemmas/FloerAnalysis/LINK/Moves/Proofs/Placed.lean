/-
Numbered diagrams placed on a side together with the shadows of a link.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlaced
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Steps
import Canon.Lemmas.Knot.Circle

/-!
# Diagrams placed with the shadows of a link

A numbered diagram is placed for a link on a side when it is placed there off the link, the link
crosses the surface exactly at the numbered points, on the named components, and each of its arcs
in a closed side is homotopic rel ends, off the other arcs, to a path on the surface which misses
the circles of that side.  The lower arc at the basepoint of a pair starts at the further point of
the pair.  As only paths and homotopies enter, the property does not see the choice of shadows.

This is bookkeeping of the proof that the diagrams of a link are joined.

## Main definitions

* `FloerAnalysis.Link.offOthers L c`: the complement of the components other than `c`.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor P L comp U e`: placed diagrams.
* `FloerAnalysis.Link.LinkPointed.IsShadowedWithin P L comp U e W`: homotopies inside `W`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ}

/-- The points off all components other than `c`. -/
def offOthers (L : Knot.Link (𝓡 3) M.carrier r) (c : Fin r) : Set M.carrier :=
  {x | ∀ j, j ≠ c → x ∉ range (L.toCircle j)}

namespace LinkPointed

/-- The numbered diagram `P` is placed at `U` by `e` for the link `L`, the pair `i` on the
component `comp i`. -/
structure IsPlacedFor (P : LinkPointed k) (L : Knot.Link (𝓡 3) M.carrier r)
    (comp : Fin k → Fin r) (U : Set M.carrier) (e : P.D.Surface → M.carrier) : Prop
    extends MOV.IsPlaced P.D L.carrier U e where
  isSide : IsSide U
  crossesOut : ∀ i, CrossesOut (L.toCircle (comp i)) U (e (P.w i))
  crossesIn : ∀ i, CrossesIn (L.toCircle (comp i)) U (e (P.z i))
  inter_eq : L.carrier ∩ frontier U = e '' (range P.w ∪ range P.z)
  z_injective : Function.Injective P.z
  lower_arc : ∀ i, ∃ θ θ' : ℝ, θ < θ' ∧ L.toCircle (comp i) (Circle.exp θ) = e (P.z i) ∧
    L.toCircle (comp i) (Circle.exp θ') = e (P.w i) ∧
    (∀ s ∈ Ioo θ θ', L.toCircle (comp i) (Circle.exp s) ∈ U) ∧
    BP.HasShadow (L.toCircle (comp i)) (closure U ∩ offOthers L (comp i)) e
      (⋃ j, range (P.D.lower j)) θ θ'
  upper_arc : ∀ i, ∃ θ θ' : ℝ, θ < θ' ∧
    L.toCircle (comp i) (Circle.exp θ') ∈ e '' range P.z ∧
    L.toCircle (comp i) (Circle.exp θ) = e (P.w i) ∧
    (∀ s ∈ Ioo θ θ', L.toCircle (comp i) (Circle.exp s) ∉ closure U) ∧
    BP.HasShadow (L.toCircle (comp i)) (Uᶜ ∩ offOthers L (comp i)) e
      (⋃ j, range (P.D.upper j)) θ θ'

/-- Each arc in a closed side has a shadow off the circles of that side by a homotopy inside
`W`. -/
def IsShadowedWithin (P : LinkPointed k) (L : Knot.Link (𝓡 3) M.carrier r) (comp : Fin k → Fin r)
    (U : Set M.carrier) (e : P.D.Surface → M.carrier) (W : Set M.carrier) : Prop :=
  (∀ i, ∃ θ θ' : ℝ, θ < θ' ∧ L.toCircle (comp i) (Circle.exp θ) = e (P.z i) ∧
    L.toCircle (comp i) (Circle.exp θ') = e (P.w i) ∧
    (∀ s ∈ Ioo θ θ', L.toCircle (comp i) (Circle.exp s) ∈ U) ∧
    BP.HasShadow (L.toCircle (comp i)) (closure U ∩ offOthers L (comp i) ∩ W) e
      (⋃ j, range (P.D.lower j)) θ θ') ∧
  ∀ i, ∃ θ θ' : ℝ, θ < θ' ∧ L.toCircle (comp i) (Circle.exp θ') ∈ e '' range P.z ∧
    L.toCircle (comp i) (Circle.exp θ) = e (P.w i) ∧
    (∀ s ∈ Ioo θ θ', L.toCircle (comp i) (Circle.exp s) ∉ closure U) ∧
    BP.HasShadow (L.toCircle (comp i)) (Uᶜ ∩ offOthers L (comp i) ∩ W) e
      (⋃ j, range (P.D.upper j)) θ θ'

end LinkPointed

end FloerAnalysis.Link

end
