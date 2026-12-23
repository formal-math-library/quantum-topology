import Canon.Diagram.Basic

/-!
# Diagrams glued from two diagrams along cut arcs

Two relations between codes of link diagrams, stated by a bijection of darts.

* `Diagram.PD.IsCutSum E₁ E₂ E' x₁ x₂ Φ`: the diagram `E'` is made of the diagrams `E₁` and
  `E₂`, each cut along `k` arcs, the two halves of the `i`-th cut arc of `E₁` being joined to the
  two halves of the `i`-th cut arc of `E₂`.
* `Diagram.PD.IsConnectedSum D K D' o oK o' d₁ d₂ ψ`: the oriented diagram `D'` is the connected
  sum of the oriented diagrams `D` and `K` along one arc of each.

The cable of a connected sum is made in the first way of the cables of the two summands
(`Diagram.PD.IsConnectedSum.exists_isCutSum` in `Canon.Lemmas.Diagram.CableSum`), and a diagram
with a curl is the connected sum of the diagram without it and the diagram with one crossing
(`Diagram.PD.AddsCurl.exists_isConnectedSum` in `Canon.Lemmas.Diagram.CurlSum`).
-/

namespace Diagram

namespace PD

open Sum

/-- The diagram `E'` is made of the diagrams `E₁` and `E₂`, cut along the arcs at the darts
`x₁ i` and `x₂ i` and glued: `Φ` matches the darts of `E₁` and of `E₂` with those of `E'`,
compatibly with the two smoothings; the arcs that are not cut are arcs of `E'`; and in `E'` an
arc joins the dart `x₁ i` of `E₁` to the far end of the arc at `x₂ i` of `E₂`, and another arc
the far end of the arc at `x₁ i` to `x₂ i`. -/
structure IsCutSum {k : ℕ} (E₁ E₂ E' : PD) (x₁ : Fin k → E₁.Dart) (x₂ : Fin k → E₂.Dart)
    (Φ : E₁.Dart ⊕ E₂.Dart ≃ E'.Dart) : Prop where
  loops : E'.loops = E₁.loops + E₂.loops
  smooth_false : ∀ u, E'.smooth (fun _ => false) (Φ u) =
    Φ (Sum.map (E₁.smooth fun _ => false) (E₂.smooth fun _ => false) u)
  smooth_true : ∀ u, E'.smooth (fun _ => true) (Φ u) =
    Φ (Sum.map (E₁.smooth fun _ => true) (E₂.smooth fun _ => true) u)
  edge_inl : ∀ d, (∀ i, x₁ i ≠ d) → (∀ i, E₁.edge (x₁ i) ≠ d) →
    E'.edge (Φ (inl d)) = Φ (inl (E₁.edge d))
  edge_inr : ∀ d, (∀ i, x₂ i ≠ d) → (∀ i, E₂.edge (x₂ i) ≠ d) →
    E'.edge (Φ (inr d)) = Φ (inr (E₂.edge d))
  edge_x : ∀ i, E'.edge (Φ (inl (x₁ i))) = Φ (inr (E₂.edge (x₂ i)))
  edge_edge_x : ∀ i, E'.edge (Φ (inl (E₁.edge (x₁ i)))) = Φ (inr (x₂ i))

/-- The oriented diagram `D'` is the connected sum of the oriented diagrams `D` and `K` along
the arcs at the darts `d₁` and `d₂`: `ψ` matches the darts of `D` and of `K` with those of
`D'`, compatibly with the two smoothings, the over and under strands and the directions; the
arcs of `D` and of `K` other than the two that are cut are arcs of `D'`; and in `D'` an arc
joins `d₁` to the far end of the arc at `d₂`, and another arc the far end of the arc at `d₁` to
`d₂`. -/
structure IsConnectedSum (D K D' : PD) (o : D.Orientation) (oK : K.Orientation)
    (o' : D'.Orientation) (d₁ : D.Dart) (d₂ : K.Dart) (ψ : D.Dart ⊕ K.Dart ≃ D'.Dart) : Prop where
  loops : D'.loops = D.loops + K.loops
  smooth_false : ∀ u, D'.smooth (fun _ => false) (ψ u) =
    ψ (Sum.map (D.smooth fun _ => false) (K.smooth fun _ => false) u)
  smooth_true : ∀ u, D'.smooth (fun _ => true) (ψ u) =
    ψ (Sum.map (D.smooth fun _ => true) (K.smooth fun _ => true) u)
  isOver : ∀ u, D'.isOver (ψ u) = Sum.elim D.isOver K.isOver u
  out : ∀ u, o'.out (ψ u) = Sum.elim o.out oK.out u
  edge_inl : ∀ d, d ≠ d₁ → d ≠ D.edge d₁ → D'.edge (ψ (inl d)) = ψ (inl (D.edge d))
  edge_inr : ∀ d, d ≠ d₂ → d ≠ K.edge d₂ → D'.edge (ψ (inr d)) = ψ (inr (K.edge d))
  edge_left : D'.edge (ψ (inl d₁)) = ψ (inr (K.edge d₂))
  edge_right : D'.edge (ψ (inl (D.edge d₁))) = ψ (inr d₂)

end PD

end Diagram
