/-
The square of the boundary operator of a BF-like theory: the proof.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Proofs.Solution
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.PointSquare
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.TripleContraction.Square
import Canon.Lemmas.FieldTheoryResults.BVBFV.BoundarySquareZero
import Canon.FurtherTheorems.BVBFVGluing.Statements

/-!
# The boundary operator of a BF-like theory squares to zero: proof

The square vanishes on the states of a theory with test coordinates added, which separate the
functionals of the composite boundary fields.  For `d = 1` an interaction with a triple contraction
shows that the faces of two vertices are a condition of their own.

## Main results

* `FurtherTheorems.BVBFVGluing.boundaryOperator_squaresToZero_proved`.
* `FurtherTheorems.BVBFVGluing.exists_not_boundaryOperatorSquaresToZero`: in dimension one the faces of
  two vertices matter.
-/

set_option maxSynthPendingDepth 3

namespace FurtherTheorems.BVBFVGluing

open BVBFV QuantisationTheory.BVBFV

/-- **The boundary operator of a BF-like theory squares to zero.**

Route: departs from the source, which applies Stokes' theorem to the configurations that collapse at
a point of the boundary.  Here `Ω²` kills the states with arbitrary test coordinates added, and
these separate the functionals of the composite boundary fields.  The first claim is the modified
quantum master equation of these states (`coeff_masterOperator_add_derivation_eq_zero`), which comes
from Stokes' theorem on `M`
(`configurationIntegral_differentialIntegrand_eq_sum_graphFaceValue`) and from the cancellation of
the faces in the interior (`interiorFaceSum_eq_zero`).  As in the source the faces where more than
two vertices collapse are a hypothesis; for those of two vertices this is
`hiddenFacesVanish_of_beyondTwo`.  The two steps are joined in
`boundaryOperator_boundaryOperator_eq_zero` for `d ≥ 2` and in
`boundaryOperator_boundaryOperator_of_dim_zero` for `d = 1`, where a collapse can leave a constant
at a point of the boundary.  For quantum mechanics the degrees decide, as in the source. -/
theorem boundaryOperator_squaresToZero_proved :
    (∀ {n : ℕ} (P : PolarisedManifold n) {ι : Type} [Fintype ι] [DecidableEq ι]
      (gf : GaugeFixing P) (c : ResidualBases gf) (V : Interaction n P.M ι), V.SatisfiesCME →
      V.IsUnimodular → HiddenFacesVanishBeyondTwo V c.gaugeData →
      (n = 0 → TwoVertexFacesVanish V c.gaugeData) → BoundaryOperatorSquaresToZero V c) ∧
    ∀ {F : GradedSpace.{0}} {R : Type} [CommRing R] [Algebra ℝ R]
      (Ω : (List F.Point → R) → List F.Point → R), (∀ i, F.degree i = 0) → IsOfDegree 1 Ω →
      ∀ f ∈ formalFunctionals F R, Ω f = 0 := by
  refine ⟨fun {n} P {ι} _ _ gf c V hV hu hf h2 F hF hFw => ?_, fun {F} R _ _ Ω hW hΩ f hf => ?_⟩
  · have hhidden := StatementNotions.BVBFV.hiddenFacesVanish_of_beyondTwo c hV hf
      fun h => h.elim h2 fun h => absurd hu h.2
    by_cases hn : n = 0
    · exact boundaryOperator_boundaryOperator_of_dim_zero (FieldTheoryResults.BVBFV.ResidualSpace.ofBases c)
        hn hV hu hhidden hF hFw
    · exact FieldTheoryResults.BVBFV.boundaryOperator_boundaryOperator_eq_zero c hn hV hu hhidden hF hFw
  · have hdeg (l : List F.Point) : F.listDegree l = 0 := List.sum_eq_zero fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      exact hW x.1
    exact funext fun l => hΩ 0 f hf (fun l hl => absurd (hdeg l) hl) l (by simp [hdeg])

/-- In dimension one the faces where two vertices collapse are a condition of their own: some
interaction has all the other properties, and its boundary operator does not square to zero.  The
operator of `TripleContraction.interaction` is computed on one field
(`TripleContraction.exists_collapseTerm_eq`). -/
theorem exists_not_boundaryOperatorSquaresToZero :
    ∃ (P : PolarisedManifold 0) (gf : GaugeFixing P) (c : ResidualBases gf) (k : ℕ)
      (V : Interaction 0 P.M (Fin k)),
      V.SatisfiesCME ∧ V.IsUnimodular ∧ HiddenFacesVanishBeyondTwo V c.gaugeData ∧
        ¬ BoundaryOperatorSquaresToZero V c :=
  ⟨_, _, TwoVertexNeeded.coordinates, 7, TripleContraction.interaction,
    TripleContraction.satisfiesCME_interaction, TripleContraction.isUnimodular_interaction,
    TripleContraction.hiddenFacesVanishBeyondTwo_interaction,
    TripleContraction.not_boundaryOperatorSquaresToZero⟩

end FurtherTheorems.BVBFVGluing
