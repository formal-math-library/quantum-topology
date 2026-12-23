/-
Exchanging the two crossings of the Hopf link.
-/
import Canon.Lemmas.BarNatan.HopfChains
import Canon.Lemmas.ClarkMorrisonWalker.ColourSum
import Canon.Lemmas.ClarkMorrisonWalker.RelabelTransport

/-!
# The product of a relabelling of the Hopf link is not its negative

Where both crossings of the Hopf link are resolved in the disoriented way the smoothing is cut into
four intervals that run between the two crossings.  The product on it is not its negative over the
field with seventeen elements at `ω = 1`.

## Main results

* `ClarkMorrisonWalker.HopfSwap.isRelabelling`: the exchange is a relabelling.
* `ClarkMorrisonWalker.HopfSwap.id_ne_neg`: the product is not its negative there.
-/

open BarNatan CategoryTheory Sum Diagram

namespace ClarkMorrisonWalker.HopfSwap

/-- The exchange of the two crossings of the Hopf link. -/
abbrev exchange : Fin (hopfLink true).numCrossings ≃ Fin (hopfLink true).numCrossings :=
  Equiv.swap (0 : Fin 2) (1 : Fin 2)

/-- The turns of the darts that make the exchange an isomorphism. -/
abbrev turns : Fin (hopfLink true).numCrossings → Fin 4 := ![3, 1]

/-- The exchange, with the turns, is a relabelling. -/
theorem isRelabelling :
    (hopfLink true).IsRelabelling (hopfLink true) exchange turns (Equiv.refl _) := by
  unfold OrientedTangleDiagram.IsRelabelling
  decide +kernel

/-- Where both crossings are disoriented there is no circle without marks, and an interval keeps
its side and ends at the other crossing. -/
theorem shape (a : (hopfLink true).toCode.1.State)
    (ha : ∀ c, (hopfLink true).toCode.1.IsDisorientedAt (hopfLink true).toCode.2 a c) :
    Fintype.card ((hopfLink true).toCode.1.UnmarkedCircle (hopfLink true).toCode.2 a) = 0 ∧
      Fintype.card {c // (hopfLink true).toCode.1.IsDisorientedAt (hopfLink true).toCode.2 a c} = 2 ∧
      ∀ x y : {c // (hopfLink true).toCode.1.IsDisorientedAt (hopfLink true).toCode.2 a c} × Bool,
        ((hopfLink true).toCode.1.stateInterval (hopfLink true).toCode.2 a x).2 = x.2 ∧
          (x.1 = y.1 ∨
            ((hopfLink true).toCode.1.stateInterval (hopfLink true).toCode.2 a x).1 = y.1) := by
  revert a
  decide +kernel

/-- The product there is not its negative. -/
theorem id_ne_neg (a : (hopfLink true).toCode.1.State)
    (ha : ∀ c, (hopfLink true).toCode.1.IsDisorientedAt (hopfLink true).toCode.2 a c) :
    (𝟙 (DisCob.of ((hopfLink true).toCode.1.disorientedSmoothing (hopfLink true).toCode.2 a)) :
      (DisCob.of _ : DisCob Seventeen 1) ⟶ _) ≠ -𝟙 _ := by
  obtain ⟨h₀, h₂, hi⟩ := shape a ha
  let S := (hopfLink true).toCode.1.disorientedSmoothing (hopfLink true).toCode.2 a
  have : IsEmpty S.Circle := (Fintype.card_eq_zero_iff.1 h₀ :)
  have hpos : 0 < Fintype.card {c // (hopfLink true).toCode.1.IsDisorientedAt
      (hopfLink true).toCode.2 a c} := by rw [h₂]; norm_num
  have : Nonempty S.Source := (Fintype.card_pos_iff.1 hpos :)
  refine ColourSum.id_ne_neg_id S (Equiv.refl _) (fun x => (hi x x).1)
    (fun c c' b => (hi (c, b) (c', b)).2) ?_
  exact (Nat.card_eq_fintype_card (α := {c // (hopfLink true).toCode.1.IsDisorientedAt
    (hopfLink true).toCode.2 a c})).trans h₂

end ClarkMorrisonWalker.HopfSwap
