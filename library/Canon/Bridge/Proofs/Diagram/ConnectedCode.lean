/-
Connected codes translate to connected diagrams with fixed slots.
-/
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Diagram.Reduced

/-!
# Connected codes

A code is connected when its crossings hang together, or when it is one crossingless component.
This passes to the diagram with fixed slots into which the code translates.

## Main result

* `Diagram.PD.IsConnected.toLinkDiagram`
-/

namespace Diagram.PD

variable {P : PD}

/-- A connected code translates to a connected diagram with fixed slots. -/
theorem IsConnected.toLinkDiagram (h : P.IsConnected) (o : P.Orientation) :
    (P.toLinkDiagram o).toUnorientedDiagram.IsConnected := by
  set U := (P.toLinkDiagram o).toUnorientedDiagram
  have hturn : U.turn.Injective := fun a b hab => by
    simpa [Canon.UnorientedDiagram.turn, Prod.ext_iff] using hab
  show Canon.numClassesUnder U.edge U.turn + P.loops = 1
  rw [Canon.numClassesUnder_eq_card_quotient U.edge.injective hturn]
  rcases h with ⟨hc, hl⟩ | ⟨hl, hconn⟩
  · have : IsEmpty (Fin U.numCrossings × Fin 4) := ⟨fun x => by
      have h1 : x.1.val < P.numCrossings := x.1.isLt
      omega⟩
    rw [hl, Nat.card_of_isEmpty]
  · rw [hl, add_zero]
    -- the slots of one crossing lie in one piece
    have hstep : ∀ x, Canon.generatedSetoid U.edge U.turn x (U.turn x) :=
      fun x => .rel _ _ (Or.inr rfl)
    have around : ∀ (c : Fin U.numCrossings) (i j : Fin 4),
        Canon.generatedSetoid U.edge U.turn (c, i) (c, j) := by
      intro c
      have h0 : ∀ j : Fin 4, Canon.generatedSetoid U.edge U.turn (c, 0) (c, j) := by
        intro j
        fin_cases j
        · exact .refl _
        · exact hstep (c, 0)
        · exact .trans _ _ _ (hstep (c, 0)) (hstep (c, 1))
        · exact .trans _ _ _ (.trans _ _ _ (hstep (c, 0)) (hstep (c, 1))) (hstep (c, 2))
      exact fun i j => .trans _ _ _ (.symm _ _ (h0 i)) (h0 j)
    have hadj : ∀ c i, Canon.generatedSetoid U.edge U.turn (c, 0) ((P.edge (c, i)).1, 0) := by
      intro c i
      obtain ⟨⟨c', s⟩, hx⟩ := (P.slotDart o).surjective (c, i)
      obtain rfl : c' = c := congrArg Prod.fst hx
      have he : (U.edge (c', s)).1 = (P.edge (c', i)).1 := by
        rw [← hx]
        show (P.slotDart o ((P.toLinkDiagram o).edge (c', s))).1 = _
        exact congrArg Prod.fst (P.slotDart_toLinkDiagram_edge o (c', s))
      have h1 : Canon.generatedSetoid U.edge U.turn (c', s) (U.edge (c', s)) :=
        .rel _ _ (Or.inl rfl)
      have h2 := around (U.edge (c', s)).1 (U.edge (c', s)).2 0
      rw [Prod.mk.eta, he] at h2
      exact .trans _ _ _ (.trans _ _ _ (around c' 0 s) h1) h2
    have hone : ∀ c c', Canon.generatedSetoid U.edge U.turn (c, 0) (c', 0) := by
      intro c c'
      obtain ⟨w⟩ := hconn.preconnected c c'
      induction w with
      | nil => exact .refl _
      | @cons a b d hab _ ih =>
        refine .trans _ _ _ ?_ ih
        obtain ⟨-, ⟨i, hi⟩ | ⟨i, hi⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hab
        · have := hadj a i
          rwa [hi] at this
        · have := hadj b i
          rw [hi] at this
          exact .symm _ _ this
    obtain ⟨c₀⟩ := hconn.nonempty
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨Quotient.mk _ (c₀, 0)⟩⟩
    rintro ⟨a⟩ ⟨b⟩
    exact Quotient.sound (.trans _ _ _ (around a.1 a.2 0)
      (.trans _ _ _ (hone a.1 b.1) (around b.1 0 b.2)))

end Diagram.PD
