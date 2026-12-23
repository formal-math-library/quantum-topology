/-
Proof: universal projectors are unique up to homotopy, without an axiom of idempotence.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Uniqueness
import Canon.FurtherTheorems.UniversalProjector.Statements

/-!
# Uniqueness of universal projectors: proof

The product of two universal projectors is homotopy equivalent to either factor, since the
turnbacks of one are killed by the other.
-/

open CategoryTheory BarNatan

namespace FurtherTheorems.UniversalProjector

/-- **Homotopy uniqueness without the idempotence axiom.**

Route: the proposition on the composition of two projectors, here on equally many strands, is
`BarNatan.nonempty_homotopyEquiv_stack_of_cap` and `BarNatan.nonempty_homotopyEquiv_stack_of_cup`,
put together in `BarNatan.nonempty_homotopyEquiv_of_cap_cup`; the lemma on the collapse of a complex
of contractible complexes is `BarNatan.nonempty_homotopyEquiv_stackComplex_top` and
`BarNatan.nonempty_homotopyEquiv_stackComplex_bot`; that every tangle with a turnback makes a
projector contractible is `BarNatan.isContractibleOn_stackTop_of_bottomArc` and
`BarNatan.isContractibleOn_stackBot_of_topArc`.  Departures: none; as in the source, idempotence is
the case of two equal projectors and is not used. -/
theorem homotopyEquiv_of_isCategorifiedProjector_proved {R : Type} [CommRing R] {n : ℕ}
    (C D : ChainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ)
    (hC : IsCategorifiedProjector (Or.inr rfl) C) (hD : IsCategorifiedProjector (Or.inr rfl) D) :
    Nonempty (HomotopyEquiv C D) :=
  hC.nonempty_homotopyEquiv hD

end FurtherTheorems.UniversalProjector
