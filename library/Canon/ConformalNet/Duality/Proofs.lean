/-
Fully dualisable conformal nets are finite: proof.
-/
import Canon.ConformalNet.Duality.Statements
import Canon.Lemmas.ConformalNet.Duality.SummandIndex
import Canon.Lemmas.ConformalNet.ProperlyInfinite

/-!
# Fully dualisable conformal nets are finite: proof

The centre of one algebra is finite-dimensional, so the net is a finite sum of irreducible
summands, and none of them is killed on the counit sector of the evaluation defect. On that
sector the complete inequality of the triangle equation gives each summand a finite index for the
outer thirds of an interval inside the relative commutant of the middle one.
-/

noncomputable section

namespace ConformalNet

/-- **Fully dualisable conformal nets are finite**, proved.

Route: the unit of the evaluation defect gives finitely many irreducible summands
(`Net.IsEvaluation.exists_centralFamily`), and the triangle identity shows that none of them is
zero on the counit (`BicolouredNet.Adjunction.counit_left_preimage_ne_zero`). In place of the
circle of the published proof, one interval is represented on the counit sector
(`Saddle.exists_rep`), with Haag duality proved from the axioms
(`Net.IsConformal.exists_rep_double`), and the μ-index is finite by the outer thirds of an interval
(`Net.IsConformal.muIndex_ne_top_of_thirds`). In place of finite dualisable bimodules and the
invertibility of the saddle, the triangle equation gives an expectation with the complete
inequality (`VonNeumannAlgebra.Bimodule.IsTriangle.exists_expectation_rightImage`), and so a
finite index of Kosaki (`Subfactor.exists_finite_index_expectation_of_rep`); this needs the
algebras of an irreducible summand to be scalar or infinite, which is proved from the axioms
(`Net.IsConformal.scalar_or_exists_isometry`). So neither the cited lemma on fusing with vacuum
sectors nor the correspondence of completely additive functors with bimodules is needed. Of the
hypothesis only the adjunction `r ⊣ r'` is used, with the dualisability of its counit, as in the
published theorem, and with that of its unit, which the published theorem does not ask for and
which gives the finite decomposition here. -/
theorem Net.isFinite_of_isFullyDualizable_proved (A : Net) (hA : A.IsConformal)
    (h : A.IsFullyDualizable) : A.IsFinite := by
  obtain ⟨T, T', τ, τ', r, s, r', s', a₁, a₂, b₁, b₂, he, -, hr, -, -, -, ⟨hu, hc⟩, -⟩ := h
  obtain ⟨n, P, hirr, hP0, ho, hone⟩ := Net.IsEvaluation.exists_centralFamily hA he hr a₁ hu
  have := hA.separable Saddle.whole
  exact ⟨n, fun i => (P i).summand, fun i => ⟨(P i).isConformal_summand hA, hirr i,
    (P i).muIndex_summand_ne_top hA (hirr i) he hr a₁ hc (hP0 i Saddle.middle)
      (Net.IsConformal.scalar_or_exists_isometry ((P i).isConformal_summand hA) (hirr i) _ _)⟩,
    A.isDirectSum_summand P ho hone⟩

end ConformalNet
