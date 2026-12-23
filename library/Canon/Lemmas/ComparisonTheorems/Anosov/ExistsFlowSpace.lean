/-
Every hyperbolic group has a flow space.
-/
import Canon.Lemmas.ComparisonTheorems.Anosov.LineEnds
import Canon.Lemmas.ComparisonTheorems.FlowSpace.Suspension
import Canon.FurtherNotions.FlowSpace

/-!
# The flow space of a hyperbolic group

Every hyperbolic group has a flow space: the pairs of distinct points of the boundary with a height
along the geodesic lines that join them.
-/

universe u

open ComparisonTheorems.FlowSpace FockGoncharov Topology

namespace ComparisonTheorems.Anosov

/-- Every word-hyperbolic group has a flow space. -/
theorem exists_flowSpace {G : Type u} [Group G] (hG : Group.IsWordHyperbolic G) {S : Set G}
    (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) :
    ∃ (U : Type u) (_ : MetricSpace U) (_ : MulAction G U), Nonempty (FlowSpace S U) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨_, _, _⟩ := metrizableSpace_groupBoundary hG hS hgen
  have : SecondCountableTopology (GroupBoundary S) :=
    let _ := TopologicalSpace.metrizableSpaceMetric (GroupBoundary S)
    inferInstance
  have : SecondCountableTopology {p : GroupBoundary S × GroupBoundary S // p.1 ≠ p.2} :=
    IsInducing.subtypeVal.secondCountableTopology
  obtain ⟨U, hm, ha, φ, π, hproper, hiso, hpd, hK, hφ, hπ, hquot, hruns⟩ :=
    (isEndMap_lineEnds hG hS hgen).exists_suspension (isProperLength_wordLength hS hgen)
  refine ⟨U, hm, ha, ⟨⟨φ, π, hproper, hiso, hpd, hK, hφ, fun u => ?_, fun u => ?_, hπ, hquot⟩⟩⟩ <;>
    obtain ⟨γ, hγ⟩ := (isEndMap_lineEnds hG hS hgen).surjective (π u)
  · exact ⟨lineBackRay γ, congr(($hγ).1.1), (hruns γ u hγ.symm).2⟩
  · exact ⟨lineRay γ, congr(($hγ).1.2), (hruns γ u hγ.symm).1⟩

end ComparisonTheorems.Anosov
