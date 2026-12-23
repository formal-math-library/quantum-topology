import Canon.Tangle.PlanarDiagram
import Canon.Lemmas.Tangle.SideBySide

/-!
# Planarity of two tangle diagrams side by side

The sum of two tangle diagrams with four ends (`Canon/Diagram/TangleSum.lean`) places the second
diagram on the right of the first one and joins the two right ends of the first to the two left
ends of the second.  This file proves that the arcs so obtained are drawn in the strip, in the
form in which the code `TangleB.PD` of a tangle diagram asks for it: the condition
`TangleB.PD.IsPlanar` on a pairing of the darts of the sum
(`TangleB.PD.isPlanar_of_sideBySide`).  The statement does not name a construction of the
pairing, so that it can be used where the sum of tangle diagrams is defined.  It is
`TangleB.RawPD.isPlanar_of_sideBySide` for the raw codes of the two diagrams.
-/

open Diagram

namespace TangleB

namespace PD

/-- **Two tangle diagrams side by side.**  Let `S` and `T` be codes of tangle diagrams with four
ends, and let `edge` pair the darts of `n` crossings and four end points, which are sent
injectively by `ι` to darts of `S` and `T`: the four ends at each crossing to the four ends at
one crossing of `S` or of `T`, the ends SW and NW to those of `S`, the ends NE and SE to those of
`T`.  If `edge` pairs the darts as the arcs of `S` and `T` do when the end NE of `S` is joined to
the end NW of `T` and the end SE of `S` to the end SW of `T`, then `edge` is the pairing of a
diagram drawn in the strip. -/
theorem isPlanar_of_sideBySide (S T : PD 2 2) {n : ℕ}
    {edge : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    (h1 : ∀ d, edge (edge d) = d) (h2 : ∀ d, edge d ≠ d)
    (ι : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → S.Dart ⊕ T.Dart) (hι : Function.Injective ι)
    (hc : ∀ c : Fin n, (∃ c', ∀ i, ι (Sum.inl (c, i)) = Sum.inl (Sum.inl (c', i))) ∨
      ∃ c', ∀ i, ι (Sum.inl (c, i)) = Sum.inr (Sum.inl (c', i)))
    (hSW : ι (Sum.inr (Sum.inl 0)) = Sum.inl (Sum.inr (Sum.inl 0)))
    (hSE : ι (Sum.inr (Sum.inl 1)) = Sum.inr (Sum.inr (Sum.inl 1)))
    (hNW : ι (Sum.inr (Sum.inr 0)) = Sum.inl (Sum.inr (Sum.inr 0)))
    (hNE : ι (Sum.inr (Sum.inr 1)) = Sum.inr (Sum.inr (Sum.inr 1)))
    (he : ∀ d, ι (edge d) = detach (detach (Sum.map S.edge T.edge)
      (Sum.inl (Sum.inr (Sum.inr 1))) (Sum.inr (Sum.inr (Sum.inr 0))))
      (Sum.inl (Sum.inr (Sum.inl 1))) (Sum.inr (Sum.inr (Sum.inl 0))) (ι d)) :
    PD.IsPlanar edge :=
  (RawPD.isPlanar_iff ⟨n, edge, h1, h2, fun _ => false, 0⟩).1
    (RawPD.isPlanar_of_sideBySide (S := S.toRaw) (T := T.toRaw)
      (X := ⟨n, edge, h1, h2, fun _ => false, 0⟩) S.isPlanar_toRaw T.isPlanar_toRaw ι hι hc hSW
      hSE hNW hNE he)

end PD

end TangleB
