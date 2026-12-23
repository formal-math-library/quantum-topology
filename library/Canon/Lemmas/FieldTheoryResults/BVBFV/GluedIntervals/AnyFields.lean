/-
The state of a segment on any residual fields, pushed forward to no fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.MixedPropagator
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.OffDiagonal
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterEquationFree
import Canon.Lemmas.FieldTheoryResults.BVBFV.CohomologicalPushforward
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedIntervals.SegmentStates

/-!
# The segment on any residual fields

The segment with one `A`-end has no cohomology and one propagator.  So without interaction the state
on any residual fields is pushed forward to one series of boundary fields, the state of the segment
without residual fields.

## Main results

* `FieldTheoryResults.BVBFV.GluedIntervals.feynmanState_segment`
* `FieldTheoryResults.BVBFV.GluedIntervals.isPushforward_componentSubspace_eq`
-/

open Set Module
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV IntervalModel IntervalPropagator QuantisationTheory.BVBFV
  QuantisationTheory.BVBFV.SegmentGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.GluedIntervals

/-- The empty bases are the only ones of the segment. -/
instance : Subsingleton (ResidualBases mixedGauge) := ⟨fun c c' => by
  have hr : ∀ c : ResidualBases mixedGauge, c.rank = 0 := fun c => funext fun p => by
    by_contra h
    exact (c.basisA p).ne_zero ⟨0, Nat.pos_of_ne_zero h⟩
      (@Subsingleton.elim _ (subsingleton_left (p : ℕ)).1 _ _)
  obtain ⟨r, a, b, h⟩ := c
  obtain ⟨r', a', b', h'⟩ := c'
  obtain rfl : r = 0 := hr ⟨r, a, b, h⟩
  obtain rfl : r' = 0 := hr ⟨r', a', b', h'⟩
  obtain rfl : a = a' := funext fun p => Basis.eq_of_apply_eq fun i => i.elim0
  obtain rfl : b = b' := funext fun p => Basis.eq_of_apply_eq fun i => i.elim0
  rfl⟩

variable (c₀ : ResidualBases mixedGauge) {gf : GaugeFixing (interval leftEnd)}
  (c : ResidualBases gf)

/-- **The sum over graphs of the segment is the same for all gauge fixings.** -/
theorem feynmanState_segment :
    feynmanState (FreeModel.freeFamily 0 Unit (interval leftEnd)) c.gaugeData
      (interval leftEnd).orientation (interval leftEnd).boundaryOrientation =
        segmentSeries c₀ c := by
  have := isEmpty_res c
  obtain rfl : c₀ = transportedBases c mixedGauge := Subsingleton.elim _ _
  funext l
  refine (feynmanState_congr_offDiagonal (P := interval leftEnd) (G := c.gaugeData) rfl
    mixedGauge.propagator (fun z hz => (propagator_eq_step gf z hz).symm) l).symm.trans ?_
  have hl : l.map sameField = l := by
    refine (List.map_congr_left fun x _ => ?_).trans (List.map_id l)
    obtain ⟨x | a, v⟩ := x
    · exact isEmptyElim x.2.2
    · rfl
  refine Eq.trans ?_ (congrArg (segmentState (transportedBases c mixedGauge)) hl.symm)
  have h : ∀ χ χ', feynmanState (FreeModel.freeFamily 0 Unit (interval leftEnd))
      (c.gaugeData.withForms mixedGauge.propagator c.gaugeData.chi c.gaugeData.chiDual)
      (interval leftEnd).orientation (interval leftEnd).boundaryOrientation =
        feynmanState (FreeModel.freeFamily 0 Unit (interval leftEnd))
          (c.gaugeData.withForms mixedGauge.propagator χ χ')
          (interval leftEnd).orientation (interval leftEnd).boundaryOrientation := fun χ χ' => by
    rw [show χ = c.gaugeData.chi from funext fun r => isEmptyElim r,
      show χ' = c.gaugeData.chiDual from funext fun r => isEmptyElim r]
  exact congrFun (h (transportedBases c mixedGauge).gaugeData.chi
    (transportedBases c mixedGauge).gaugeData.chiDual) l

variable {W : ResidualSpace (interval leftEnd)}
  {V : BFLikeTheory 0 (interval leftEnd).M (1 : Unit → ℤ)}
  (hV : V.toInteraction = FreeModel.freeFamily 0 Unit (interval leftEnd))

include hV in
/-- Without interaction there are no loops. -/
theorem isUnimodular_free : V.toInteraction.IsUnimodular := by
  have : IsEmpty V.toInteraction.Monomial := by
    rw [hV]
    exact inferInstanceAs (IsEmpty Empty)
  exact MasterEquationFree.isUnimodular _

include hV in
/-- **The state on any residual fields is pushed forward to the same series** of boundary fields. -/
theorem isPushforward_componentSubspace_eq {R K Ψ Φ} (hΨ : W.IsState V Ψ)
    (hΦ : W.IsPushforward (ResidualSpace.ofBases c) R (componentSubspace Unit K) Ψ Φ) :
    Φ = segmentSeries c₀ c := by
  obtain ⟨f, z, e, -, ht, rfl⟩ :=
    StatementNotions.BVBFV.exists_feynmanState_of_isPushforward (isUnimodular_free hV) hΨ hΦ
  have h1 := (isTorsionFactor_segment_iff c).1 ((isTorsionFactor_ofBases_iff Unit).2 ht)
  rw [constantCoefficient, C_hbarMonomial_eq_one h1, one_smul, hV]
  exact feynmanState_segment c₀ (transportedBases c f)

include hV in
/-- Such a pushforward exists. -/
theorem exists_isPushforward_segment (W : ResidualSpace (interval leftEnd)) : ∃ R K Ψ,
    W.IsState V Ψ ∧ W.IsPushforward (ResidualSpace.ofBases c₀) R (componentSubspace Unit K) Ψ
      (segmentSeries c₀ c₀) := by
  obtain ⟨κ, hκ⟩ := exists_isTorsionFactor (fun k b => by
    obtain rfl : k = IntervalEdge.bettiOne := funext fun p => by
      simpa using Fintype.card_congr ((b p).indexEquiv (IntervalWitness.acyclicClasses p))
    obtain rfl : b = IntervalWitness.acyclicClasses :=
      funext fun p => Basis.eq_of_apply_eq fun j => j.elim0
    exact ⟨1, IntervalWitness.isRelativeTorsion_acyclic⟩) W mixedGauge Unit
  obtain ⟨R, K, Ψ, Φ, hΨ, hΦ⟩ :=
    StatementNotions.BVBFV.exists_isPushforward_componentSubspace (isUnimodular_free hV) hκ c₀
  exact ⟨R, K, Ψ, hΨ, isPushforward_componentSubspace_eq c₀ c₀ hV hΨ hΦ ▸ hΦ⟩

end FieldTheoryResults.BVBFV.GluedIntervals

end
