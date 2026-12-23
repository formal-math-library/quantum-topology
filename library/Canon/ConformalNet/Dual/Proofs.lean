/-
Finite conformal nets are fully dualisable: proof.
-/
import Canon.ConformalNet.Dual.Statements
import Canon.Lemmas.ConformalNet.Dual.Adjunctions
import Canon.Lemmas.ConformalNet.Dual.Zigzag
import Canon.Lemmas.ConformalNet.Reverse
import Canon.Lemmas.FurtherNotions.ConformalNets.SemisimpleDefects
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFiniteNet

/-!
# Finite conformal nets are fully dualisable: proof

The duality with the opposite net holds for every conformal net. For a finite one the evaluation
and the coevaluation over one tensor product are semisimple and adjoint to one another on both
sides.
-/

noncomputable section

namespace ConformalNet

open FurtherNotions.ConformalNets FieldTheoryResults.ConformalNets

/-- **Finite conformal nets are fully dualisable**, proved.

Route: that the opposite net is dual is `Net.IsConformal.isDuality`; the lemma that the source cites
to read the two composites as the net on longer intervals is proved on the gluing of vacuum circles
(`Net.CircleRep.IsVacuum.exists_zigzagRep`), and its remark on weak units is
`Net.IsConformal.exists_isInvertible_stretched`. The source then shows that the evaluation and the
coevaluation are finite and quotes that finite defects have adjoints. Departures: with `T' = T` and
the factors of the tensor product exchanged, the coevaluation and the evaluation are each other's
adjoints (`Net.IsConformal.exists_adjunctions`), so the two infinite chains of adjunctions alternate
between them. In place of the general
correspondence of dualisable sectors with finite index, the counit is the vacuum circle folded over
both defects and dualisable by finiteness (`Net.IsEvaluation.isDualizable_counitSector`), and the
unit is the representation of the boundary algebra on the standard space of one arc, whose image is
what commutes with the blocks of irreducible summands (`BicolouredNet.isDualizable_unit`). The
triangle identity on the evaluation cuts a copy of the vacuum out of the annulus by minimal
projections over these blocks (`Net.IsEvaluation.satisfiesTriangle_of_corner`); that on the
coevaluation follows by the mirror exchanging the colours
(`BicolouredNet.satisfiesTriangle'_of_mirror`), and those of the other adjunction by turning upside
down (`BicolouredNet.satisfiesTriangle'_turned`). The source supposes all defects semisimple; here
the central projections of the net cut the evaluation and the coevaluation into irreducible defects
(`FurtherNotions.ConformalNets.isSemisimple_defect_of_isFinite`). The tensor product is finite by
`FieldTheoryResults.ConformalNets.isFinite_tensorProduct`. -/
theorem Net.isFullyDualizable_of_isFinite_proved (A : Net) (hA : A.IsConformal) (h : A.IsFinite) :
    A.IsFullyDualizableObject ∧ A.IsFullyDualizable := by
  obtain ⟨T, τ, r, s, a₁, a₂, hT, hr, hs, hrD, hsD, h₁, h₂⟩ := hA.exists_adjunctions h
  have hr' := isSemisimple_of_isEvaluation h hT.toSatisfiesAxioms hr hrD
  have hs' := isSemisimple_of_isCoevaluation h hT.toSatisfiesAxioms hs hsD
  let T₀ : FiniteNet := ⟨T, hT, isFinite_tensorProduct τ hA h hA.reverse h.reverse⟩
  exact ⟨⟨⟨hA, h⟩, ⟨A.reverse, hA.reverse, h.reverse⟩, T₀, T₀, τ, τ.swap, r, s, hA.isDuality hr hs,
    ⟨fun _ => r, fun _ => s, fun _ => a₁, fun _ => a₂, rfl, fun _ => ⟨⟨hr', hs'⟩, h₁, h₂⟩⟩,
    fun _ => s, fun _ => r, fun _ => a₂, fun _ => a₁, rfl, fun _ => ⟨⟨hs', hr'⟩, h₂, h₁⟩⟩,
    T, T, τ, τ.swap, r, s, s, r, a₁, a₂, a₂, a₁, hr, hs, hrD, hsD, hsD, hrD, h₁, h₂, h₂, h₁⟩

end ConformalNet
