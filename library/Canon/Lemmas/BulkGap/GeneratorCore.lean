/-
Cores of the generator of a unitary group.
-/
import Canon.Lemmas.Analysis.UnitaryGroup.GeneratorGraph

/-!
# Cores of the generator of a unitary group

A subspace of the domain of the generator of a unitary group is a core when the part of the graph
over it is dense in the graph.

* `ComparisonTheorems.BulkGap.hasCore_generator`: the criterion.
-/

open Complex Filter Topology

namespace ComparisonTheorems.BulkGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H}

/-- Let `S` be a set of pairs in the graph of the generator of a unitary group.  If `S` is dense in
the graph, the first entries of `S` span a core of the generator. -/
theorem hasCore_generator (hU : UnitaryGroup U) {S : Set (H × H)}
    (hS : S ⊆ (UnitaryGroup.generator U).graph)
    (hcore : ((UnitaryGroup.generator U).graph : Set (H × H)) ⊆ closure S) :
    (UnitaryGroup.generator U).HasCore (Submodule.span ℂ (Prod.fst '' S)) := by
  have hle : Submodule.span ℂ (Prod.fst '' S) ≤ (UnitaryGroup.generator U).domain :=
    Submodule.span_le.2 (by
      rintro _ ⟨p, hp, rfl⟩
      exact LinearPMap.mem_domain_of_mem_graph (hS hp))
  refine ⟨hle, (hU.closure_eq_generator (fun x => ?_) fun x z hxz => ?_).2⟩
  · exact UnitaryGroup.hasDerivAt_generator (U := U) ⟨x, hle x.2.1⟩
  · obtain ⟨u, hu, hlim⟩ :=
      mem_closure_iff_seq_limit.1 (hcore ((UnitaryGroup.mem_graph_generator x z).2 hxz))
    have hmem : ∀ n, (u n).1 ∈ Submodule.span ℂ (Prod.fst '' S) := fun n =>
      Submodule.subset_span ⟨u n, hu n, rfl⟩
    refine ⟨fun n => ⟨(u n).1, hmem n, hle (hmem n)⟩, (continuous_fst.tendsto _).comp hlim,
      ((continuous_snd.tendsto _).comp hlim).congr fun n => ?_⟩
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1 (hS (hu n))
    exact hy2.symm.trans (congrArg (UnitaryGroup.generator U) (Subtype.ext hy1))

end ComparisonTheorems.BulkGap
