/-
The half-edges of a Feynman graph.
-/
import Canon.FieldTheory.BVBFV.GraphOrder

/-!
# The half-edges of a Feynman graph

Each half-edge of a Feynman graph is a half of one edge or a leaf.

## Main results

* `BVBFV.FeynmanGraph.halfEdges_perm`: the half-edges are those of the edges and the leaves.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV.FeynmanGraph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {s : ι → ℤ} {V : BFLikeTheory n M s} {k m : ℕ}
  {J : Fin m → Bool × List ι}

/-- The half-edges are listed once. -/
theorem nodup_halfEdges (Γ : FeynmanGraph V k J) : Γ.halfEdges.Nodup := by
  have hat : ∀ a, (halfEdgesAt V Γ.monomial J a).Nodup := by
    rintro (v | b)
    · exact (List.nodup_finRange _).map fun p p' h => eq_of_heq (Sigma.mk.inj_iff.1
        (Sum.inl.inj h)).2
    · exact (List.nodup_finRange _).map fun p p' h => eq_of_heq (Sigma.mk.inj_iff.1
        (Sum.inr.inj h)).2
  have hv : ∀ a, ∀ h ∈ halfEdgesAt V Γ.monomial J a, h.vertex = a := by
    rintro (v | b) h hh <;> obtain ⟨p, -, rfl⟩ := List.mem_map.1 hh <;> rfl
  refine List.nodup_flatMap.2 ⟨fun a _ => hat a, ?_⟩
  refine List.Pairwise.imp (R := (· ≠ ·)) (fun {a a'} hne h hh hh' => hne ((hv a h hh).symm.trans
    (hv a' h hh'))) ?_
  refine List.Nodup.append ((List.nodup_finRange _).map Sum.inl_injective)
    ((List.nodup_finRange _).map Sum.inr_injective) fun a ha ha' => ?_
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨b, -, hb⟩ := List.mem_map.1 ha'
  exact Sum.inr_ne_inl hb

/-- All half-edges are listed. -/
theorem mem_halfEdges (Γ : FeynmanGraph V k J) (h : HalfEdge V Γ.monomial J) : h ∈ Γ.halfEdges := by
  refine List.mem_flatMap.2 ⟨h.vertex, ?_, ?_⟩ <;> rcases h with ⟨v, p⟩ | ⟨b, p⟩ <;>
    simp [HalfEdge.vertex, halfEdgesAt]

/-- The halves of an edge. -/
theorem partner_of_mem_edges {Γ : FeynmanGraph V k J}
    {e : HalfEdge V Γ.monomial J × HalfEdge V Γ.monomial J} (he : e ∈ Γ.edges) :
    Γ.partner e.1 = some e.2 ∧ e.1.field.isLeft = true := by
  obtain ⟨h, -, hh⟩ := List.mem_filterMap.1 he
  split_ifs at hh with hl
  obtain ⟨h', hp, rfl⟩ := Option.map_eq_some_iff.1 hh
  exact ⟨hp, hl⟩

/-- **Each half-edge is a half of one edge or a leaf.** -/
theorem halfEdges_perm (Γ : FeynmanGraph V k J) :
    Γ.halfEdges.Perm ((Γ.edges.flatMap fun e => [e.1, e.2]) ++ Γ.leaves) := by
  have hright : ∀ {e}, e ∈ Γ.edges → e.2.field.isLeft = false := fun he => by
    obtain ⟨hp, hl⟩ := partner_of_mem_edges he
    rw [Γ.field_partner hp, Sum.isLeft_swap]
    exact Sum.isRight_eq_false.2 hl
  refine (List.perm_ext_iff_of_nodup Γ.nodup_halfEdges (List.Nodup.append (List.nodup_flatMap.2
    ⟨fun e he => ?_, ?_⟩) (Γ.nodup_halfEdges.filter _) fun h hh hh' => ?_)).2
    fun h => iff_of_true (Γ.mem_halfEdges h) (List.mem_append.2 ?_)
  · simpa using fun h =>
      Γ.vertex_partner (partner_of_mem_edges he).1 (congrArg HalfEdge.vertex h.symm)
  · have hp : Γ.edges.Pairwise fun e e' => e.1 ≠ e'.1 :=
      List.pairwise_filterMap.2 (Γ.nodup_halfEdges.imp fun {h h'} hne e he e' he' => by
        split_ifs at he he'
        obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 he
        obtain ⟨g', -, rfl⟩ := Option.map_eq_some_iff.1 he'
        exact hne)
    refine hp.imp_of_mem fun {e e'} he he' hne h hh hh' => ?_
    have h1 := partner_of_mem_edges he
    have h2 := partner_of_mem_edges he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh hh'
    rcases hh with rfl | rfl <;> rcases hh' with h3 | h3
    · exact hne h3
    · exact Bool.false_ne_true ((hright he').symm.trans (h3 ▸ h1.2))
    · exact Bool.false_ne_true ((hright he).symm.trans (h3 ▸ h2.2))
    · refine hne (Option.some.inj ((Γ.partner_partner h1.1).symm.trans ?_))
      rw [h3]
      exact Γ.partner_partner h2.1
  · obtain ⟨e, he, hh⟩ := List.mem_flatMap.1 hh
    have h1 := (partner_of_mem_edges he).1
    have h0 := Option.isNone_iff_eq_none.1 (List.mem_filter.1 hh').2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact Option.some_ne_none _ (h1.symm.trans h0)
    · exact Option.some_ne_none _ ((Γ.partner_partner h1).symm.trans h0)
  · cases hp : Γ.partner h with
    | none => exact Or.inr (List.mem_filter.2 ⟨Γ.mem_halfEdges h, by rw [hp]; rfl⟩)
    | some h' =>
      refine Or.inl (List.mem_flatMap.2 ?_)
      cases hl : h.field.isLeft with
      | true =>
        exact ⟨(h, h'), List.mem_filterMap.2 ⟨h, Γ.mem_halfEdges h, by simp [hl, hp]⟩,
          List.mem_cons_self⟩
      | false =>
        refine ⟨(h', h), List.mem_filterMap.2 ⟨h', Γ.mem_halfEdges h', ?_⟩, by simp⟩
        simpa [Γ.field_partner hp, Γ.partner_partner hp] using hl

/-- The number of half-edges at the boundary. -/
theorem countP_isRight_halfEdges (Γ : FeynmanGraph V k J) :
    Γ.halfEdges.countP (·.isRight) = ∑ b, (J b).2.length := by
  simp only [halfEdges, List.countP_flatMap, List.map_append, List.map_map, List.sum_append,
    Fin.sum_univ_def]
  refine Eq.trans (congrArg₂ (· + ·) (List.sum_eq_zero fun a ha => ?_)
    (congrArg List.sum (List.map_congr_left fun b _ => ?_))) (Nat.zero_add _)
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    simp [halfEdgesAt, List.countP_map, Function.comp_def]
  · simp [halfEdgesAt, List.countP_map, Function.comp_def]

end BVBFV.FeynmanGraph
