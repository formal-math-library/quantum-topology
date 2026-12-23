import Canon.GaussDiagram.SubdiagramMap
import Canon.WKnot.ArrowDiagram

/-!
# Gauss diagram formulas: the pairing of Gauss diagrams

The pairing `⟨A, G⟩` of two Gauss diagrams is the coefficient of `A` in the sum `I(G)` of all
subdiagrams of `G`, extended linearly in `A`. An arrow diagram, that is a Gauss diagram without
signs, pairs with `G` by counting the subdiagrams of that shape, each with the product of its
signs.

## Main definitions

* `BasedGaussDiagram.pairing`: the pairing with a formal sum of Gauss diagrams.
* `BasedGaussDiagram.toArrowDiagram`: the arrow diagram left when the signs are forgotten.
* `BasedGaussDiagram.arrowPairing`: the pairing with a formal sum of arrow diagrams.
-/

namespace BasedGaussDiagram

/-- The pairing `⟨A, G⟩` of a formal sum `A` of based Gauss diagrams with a based Gauss diagram
`G`: for a single diagram `A` it is the coefficient of `A` in `I(G)`, the sum of all subdiagrams
of `G`, and it is linear in `A`.

See more: cdm-vassiliev-book p.384 -/
noncomputable def pairing (A : ZGD) (G : BasedGaussDiagram) : ℤ :=
  A.sum fun B c => c * subdiagramMap (Finsupp.single G 1) B

/-- The arrow diagram of a based Gauss diagram `D`, the unsigned Gauss diagram left when the
signs are forgotten: the ends of the arrows in their order along the line, each marked as tail
or head.

See more: cdm-vassiliev-book p.398
Convention: unsigned based Gauss diagrams are recorded as `WKnot.ArrowDiagram`, the word of the arrow ends with the arrows numbered in the order of their tails, so equality is isomorphism. -/
def toArrowDiagram (D : BasedGaussDiagram) : WKnot.ArrowDiagram :=
  WKnot.ArrowDiagram.ofWord <| List.ofFn fun i =>
    if D.isHead i then Sum.inr (D.headOf i) else Sum.inl (D.headOf i)

/-- The pairing `⟨A, G⟩` of a formal sum `A` of arrow diagrams with a based Gauss diagram `G`:
for a single arrow diagram `A` it is the sum of `∏ x ∈ S, ε x` over the sets `S` of arrows of `G`
whose subdiagram, with its signs forgotten, is `A`; it is linear in `A`. For a single `A` this
is the sum of the pairings of the signed versions of `A`, each weighted by the product of its
signs.

See more: cdm-vassiliev-book p.398
Convention: the linear extension is in the first argument, with integer coefficients; a set of arrows is the set of their heads, as in `BasedGaussDiagram.subdiagramMap`. -/
noncomputable def arrowPairing (A : WKnot.ArrowDiagram →₀ ℤ) (G : BasedGaussDiagram) : ℤ :=
  A.sum fun B c =>
    c * ∑ S ∈ G.heads.powerset.filter (fun S => (G.restrict S).toArrowDiagram = B),
      ∏ x ∈ S, (G.sign x : ℤ)

end BasedGaussDiagram
