/-
The theta graph is connected.
-/
import Canon.Lemmas.JacobiDiagram.ThetaClass
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Closed

/-!
# The theta graph is connected

## Main result

* `ComplementaryLemmas.ThetaGraph.hasOneComponent`: the dashed graph of the theta graph has one component.
-/

open JacobiDiagram (HalfEdge thetaGraph)

namespace ComplementaryLemmas.ThetaGraph

/-- Every half-edge of the theta graph is joined to the slot `0` of its vertex `0`, both ways. -/
theorem reach : ∀ e ∈ thetaGraph.ends, Relation.ReflTransGen thetaGraph.Adj e (.inner 0 0) ∧
    Relation.ReflTransGen thetaGraph.Adj (.inner 0 0) e := by
  intro e he
  obtain ⟨k, rfl | rfl⟩ := (JacobiDiagram.mem_ends_thetaGraph e).1 he
  · exact ⟨.single (Or.inr ⟨0, k, 0, rfl, rfl⟩), .single (Or.inr ⟨0, 0, k, rfl, rfl⟩)⟩
  · exact ⟨.tail (.single (Or.inr ⟨1, k, 0, rfl, rfl⟩)) (Or.inl rfl),
      .tail (.single (Or.inl rfl)) (Or.inr ⟨1, 0, k, rfl, rfl⟩)⟩

/-- The theta graph is connected. -/
theorem hasOneComponent : thetaGraph.HasOneComponent := by
  have hc : thetaGraph.components =
      {{b | Relation.ReflTransGen thetaGraph.Adj (.inner 0 0) b}} := by
    ext S
    simp only [JacobiDiagram.components, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact Set.ext fun b => ⟨fun hb => (reach e he).2.trans hb, fun hb => (reach e he).1.trans hb⟩
    · rintro rfl; exact ⟨.inner 0 0, by decide, rfl⟩
  rw [JacobiDiagram.HasOneComponent, hc, Set.ncard_singleton]

end ComplementaryLemmas.ThetaGraph
