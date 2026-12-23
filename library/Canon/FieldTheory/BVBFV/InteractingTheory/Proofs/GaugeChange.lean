/-
A change of gauge fixing in BF theory changes the state by an equivalence.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.ConjugationFunction
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.FramingFunction
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.BFHiddenFaces
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.MasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Unimodular
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.ClusterTimeSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.Proofs.Admissible
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Proofs.GaugeFixings
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.UnitValue
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualProbe

/-!
# A change of gauge fixing in BF theory

In BF theory of a unimodular algebra the states of two gauge fixings are equivalent, and the
equivalence keeps the functionals of the boundary fields `𝔸` and their values at zero.

## Main results

* `StatementNotions.BVBFV.exists_areEquivalentThrough_bf`
-/

open Manifold
open scoped Manifold ContDiff
open BVBFV FurtherNotions.BVBFVTests FieldTheoryResults.BV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- In BF theory no propagator has hidden faces. -/
theorem hasSmoothShifts_bf {P : PolarisedManifold (m + 1)} (g : GaugeFixing P)
    (b : Module.Basis ι ℝ 𝔤) : HasSmoothShifts (Interaction.bf (m + 1) P.M b) g :=
  fun _ _ _ _ hμ => hiddenFacesVanish_bf (isSmoothOnTwoPointsIn_univ_iff.1
    ((isSmoothOnTwoPointsIn_univ_iff.2 g.isPropagator.1).add
      (isSmoothOnTwoPointsIn_univ_iff.2 (isSmoothOnTwoPoints_of_isSmoothForm hμ)))) b

/-- **The states of BF theory in two gauge fixings are equivalent** through one operator in all
coordinates.  It is the identity on closed manifolds, and keeps the functionals of the boundary
fields `𝔸` and their values at zero. -/
theorem exists_areEquivalentThrough_bf {P : PolarisedManifold (m + 1)} (g g' : GaugeFixing P)
    (b : Module.Basis ι ℝ 𝔤) (htr : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) :
    let A := {f : List (compositeSpace (m + 1) P.N ι Empty P.aPart Empty.elim).Point → StateRing |
      ∀ l, f l ≠ 0 → ∀ x ∈ l, ∃ a, x.1 = Sum.inr (true, a)}
    ∃ u : FunctionalMap P ι,
      (IsEmpty P.N → u = id) ∧ (∀ f ∈ A, u f ∈ A ∧ u f [] = f []) ∧ ∀ c : ResidualBases g,
        AreEquivalentThrough c g' (Interaction.bf (m + 1) P.M b) u
          (sumOverGraphs (Interaction.bf (m + 1) P.M b) c g)
          (sumOverGraphs (Interaction.bf (m + 1) P.M b) c g') := by
  classical
  intro A
  obtain ⟨c⟩ := nonempty_residualBases g
  obtain ⟨D⟩ := nonempty_spaceChange (isSameComplex_transportedBases c g')
  have hL : IsSmoothOnTwoPoints P D.exactPrimitive :=
    isSmoothOnTwoPointsIn_univ_iff.1 D.isAdmissible_exactPrimitive.smooth
  have hG := fun r : ℕ => isStokesGaugeData (D.exactSpace (r : ℝ))
  obtain ⟨Z, z, hZ, hmem, hval, hu, hz, hz₁, ξ, hξ, hξs, hξd, he⟩ :=
    exists_conjugation_transportedBases c g' D (satisfiesCME_bf b) (isUnimodular_bf b htr)
      (fun t => hiddenFacesVanish_bf (D.exactSpace t).smooth_propagator b)
      (fun μ hμ χ χd => hiddenFacesVanish_bf (isSmoothOnTwoPointsIn_univ_iff.1
        ((isSmoothOnTwoPointsIn_univ_iff.2 (D.exactSpace 1).smooth_propagator).add
          (isSmoothOnTwoPointsIn_univ_iff.2 (isSmoothOnTwoPoints_of_isSmoothForm hμ)))) b)
      (fun r K l => markedInteriorSum_bf b (hG r) hL rfl K l)
      (fun r T _ d inA hd β hβ _ => ⟨_, fun K l => markedInteriorSum_bf b
        (isStokesGaugeData_withTests (D.exactSpace (r : ℝ)) hβ) hL rfl K l⟩)
  obtain ⟨a, ha, h⟩ := exists_areEquivalentThrough_of_unit
    (Ψ := sumOverGraphs (Interaction.bf (m + 1) P.M b) c g)
    (Ψ' := sumOverGraphs (Interaction.bf (m + 1) P.M b) c g') hu hz ⟨hξ, hξs⟩ hξd he
  rw [hz₁ fun r => closedClusterSeries_bf b (hG r) hL rfl, mul_one] at ha
  subst ha
  -- off the functionals symmetric in the letters the operator is to be the identity
  have hs := isSymmetricFunctional_sumOverGraphs (V := Interaction.bf (m + 1) P.M b) c g
  let S := symmetricFunctionals ι (c.gaugeData.boundaryData g'.propagator)
  let u : (List ((c.gaugeData.boundaryData g'.propagator).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData g'.propagator).variables ι).Point → StateRing :=
    fun F => if F ∈ S then pathExponential Z F else F
  have hu' := AreEquivalentThrough.congr (v := u) hs
    (fun F hF => isSymmetricFunctional_boundaryOperator (ResidualSpace.ofBases c) m.succ_ne_zero
      (satisfiesCME_bf b) (isUnimodular_bf b htr)
      (hiddenFacesVanish_bf (ResidualSpace.ofBases c).smooth_propagator b) (g := F) hF)
    (fun F hF => (if_pos hF).trans (one_smul StateRing _).symm) h
  have hB : ∀ f : List (compositeSpace (m + 1) P.N ι Empty P.aPart Empty.elim).Point → StateRing,
      f ∈ A ↔ ∀ l, (∃ x ∈ l, ∃ J, CompositeIndex.block? x.1 = some (false, J)) → f l = 0 :=
    fun f => by
      refine ⟨fun hf l ⟨x, hx, J, hJ⟩ => by_contra fun hl => ?_, fun hf l hl x hx => ?_⟩
      · obtain ⟨a, ha⟩ := hf l hl x hx
        simp [ha, CompositeIndex.block?] at hJ
      · obtain ⟨⟨_, _, r⟩ | ⟨_ | _, a⟩, α⟩ := x
        · exact r.elim
        · exact (hl (hf l ⟨_, hx, _, rfl⟩)).elim
        · exact ⟨a, rfl⟩
  have hA : ∀ f ∈ A, u f ∈ A ∧ u f [] = f [] := fun f hf => by
    by_cases hS : f ∈ S
    · rw [show u f = pathExponential Z f from if_pos hS]
      exact (pathExponential_bf b D.exactPrimitive P.boundaryOrientation
        (fun r => (D.exactSpace (r : ℝ)).propagator) hZ hmem hval hS.1 hS.2 ((hB f).1 hf)).imp_left
          (hB _).2
    · rw [show u f = f from if_neg hS]
      exact ⟨hf, rfl⟩
  rcases isEmpty_or_nonempty P.N with _ | hN
  · have h1 : u one [] = 1 := (hA one fun l hl x hx => by
      cases l <;> simp [one] at hl hx).2
    have h := hu'.id_of_isEmpty hs
    rw [h1, one_smul] at h
    exact ⟨id, fun _ => rfl, fun f hf => ⟨hf, rfl⟩, fun c' =>
      AreEquivalentThrough.of_bases m.succ_ne_zero c' h⟩
  · exact ⟨u, fun h => (not_isEmpty_iff.2 hN h).elim, hA, fun c' =>
      AreEquivalentThrough.of_bases m.succ_ne_zero c' hu'⟩

end StatementNotions.BVBFV
