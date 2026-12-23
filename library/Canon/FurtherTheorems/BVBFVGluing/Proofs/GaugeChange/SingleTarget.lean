/-
The states in two gauge fixings are equivalent if no monomial has two `B`-fields.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.BasesChange
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.SingleTarget
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.ClusterTimeSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.Proofs.Admissible
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Proofs.GaugeFixings
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.UpToSign
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualProbe

/-!
# Interactions with at most one `B`-field per monomial

The faces where vertices of a graph with a marked edge collapse in the interior are a factor times
the state, since those that see the state in another way vanish by degrees.  So the states in two
gauge fixings are equivalent.

## Main results

* `FurtherTheorems.BVBFVGluing.areEquivalentUpToSign_of_single_target`
-/

open scoped Manifold ContDiff
open Manifold FieldTheoryResults.BV FieldTheoryResults.BVBFV BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

section Marked

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction n P.M ι} {G : GaugeData n P.M P.N} {lam : P.PairForm q}

omit [DecidableEq ι] in
/-- **The faces inside with the mark** for at most one field `B` per monomial. -/
theorem markedInteriorSum_of_single_target
    (hB : ∀ t, ∀ a b : Fin (V.arity t),
      (V.field t a).isRight = true → (V.field t b).isRight = true → a = b)
    (hG : IsStokesGaugeData P G) (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n) (K : ℕ)
    (l : List (G.variables ι).Point) :
    markedInteriorSum V G lam K l = PowerSeries.coeff K (closedClusterSeries V G lam *
      feynmanState V G P.orientation P.boundaryOrientation l) := by
  classical
  refine markedInteriorSum_eq_coeff_mul hG hlam hq K l fun S => ?_
  refine Eq.trans (Finset.sum_congr rfl fun τ _ => Finset.sum_congr (by congr!) fun _ _ => rfl)
    (sum_markedFaceValue_eq_zero_of_clusters (allowClosed := False) hG hlam hq
      (fun p hp => ?_) K l S)
  obtain ⟨μ, hμr, hμ⟩ := exists_clusterEdgeLimit hlam hp
  obtain ⟨α, hαr, hα⟩ := exists_clusterEdgeLimit hG.smooth_eta hp
  exact ⟨μ, α, hμ, hα, fun j r w d a _ => markedClusterTotal_eq_zero_of_single_target hq
    hG.incl_eq hG.smooth_eta hlam hμr hαr hμ hα hp hB w a⟩

end Marked

variable {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : PolarisedManifold (m + 1)}
  {gf gf' : GaugeFixing P} {c : ResidualBases gf} {c' : ResidualBases gf'}
  {V : Interaction (m + 1) P.M ι}

/-- **The states in two gauge fixings are equivalent** for at most one field `B` per monomial. -/
theorem areEquivalentUpToSign_of_single_target
    (hB : ∀ t, ∀ a b : Fin (V.arity t),
      (V.field t a).isRight = true → (V.field t b).isRight = true → a = b)
    (hcme : V.SatisfiesCME) (hU : V.IsUnimodular)
    {Ψ Ψ' : List (c.gaugeData.variables ι).Point → StateRing}
    (hΨ : IsNormalisedFeynmanState V c c Ψ) (hΨ' : IsNormalisedFeynmanState V c c' Ψ') :
    AreEquivalentUpToSign c gf' V Set.univ Ψ Ψ' := by
  obtain ⟨D⟩ := nonempty_spaceChange (isSameComplex_transportedBases c gf')
  have hL : IsSmoothOnTwoPoints P D.exactPrimitive :=
    isSmoothOnTwoPointsIn_univ_iff.1 D.isAdmissible_exactPrimitive.smooth
  have hG := fun r : ℕ => isStokesGaugeData (D.exactSpace (r : ℝ))
  have hzero : ∀ {G : GaugeData (m + 1) P.M P.N}, G.incl = P.incl → IsSmoothOnTwoPoints P G.eta →
      HiddenFacesVanish V G := fun hincl heta =>
    hiddenFacesVanish_of_single_target (Nat.le_add_left 1 m) hincl heta hcme hU hB
  obtain ⟨Z, z, -, -, -, hu, hz, -, ξ, hξ, hξs, hξd, he⟩ :=
    exists_conjugation_transportedBases c gf' D hcme hU
      (fun t => hzero rfl (D.exactSpace t).smooth_propagator)
      (fun μ hμ χ χd => hzero rfl (isSmoothOnTwoPointsIn_univ_iff.1
        ((isSmoothOnTwoPointsIn_univ_iff.2 (D.exactSpace 1).smooth_propagator).add
          (isSmoothOnTwoPointsIn_univ_iff.2 (isSmoothOnTwoPoints_of_isSmoothForm hμ)))))
      (fun r K l => markedInteriorSum_of_single_target hB (hG r) hL rfl K l)
      (fun r T _ d inA hd β hβ _ => ⟨_, fun K l => markedInteriorSum_of_single_target hB
        (isStokesGaugeData_withTests (D.exactSpace (r : ℝ)) hβ) hL rfl K l⟩)
  exact areEquivalentUpToSign_of_sums
    (areEquivalentUpToSign_of_unit hu hz hξ hξs hξd he fun a _ => Set.mem_univ _) hΨ hΨ'

end FurtherTheorems.BVBFVGluing

end
