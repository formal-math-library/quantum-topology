import Canon.GroupTheory.Coxeter.Graph.Sanity

open scoped Pointwise
namespace CoxeterSystem.GraphSanity
open CoxeterMatrix DihedralGroup

/-- Outside the source's finite `S̃`: on the infinite vertex
type `ℕ`, the Coxeter graph of the simply-laced matrix of the complete graph joins `0` and `1`.
Catalogue: rt-def-coxeter-graph. -/
theorem graph_ofSimpleGraph_top_nat_adj :
    (CoxeterMatrix.ofSimpleGraph (⊤ : SimpleGraph ℕ)).graph.Adj 0 1 := by
  rw [graph_ofSimpleGraph]
  simp

/-- Outside the source's finite `S̃`: an infinite vertex set
`I` (the even numbers) in `ℕ`; in the full subgraph `[I]` of the complete graph's Coxeter graph
the vertices `0` and `2` are joined.
Catalogue: rt-def-coxeter-graph. -/
theorem fullSubgraph_even_nat_adj :
    ((CoxeterMatrix.ofSimpleGraph (⊤ : SimpleGraph ℕ)).fullSubgraph {n | Even n}).Adj
      ⟨0, Even.zero⟩ ⟨2, even_two⟩ := by
  rw [fullSubgraph_eq_induce, graph_ofSimpleGraph]
  simp

/-- Outside the source's setting, where `I` is a nonempty `τ`-orbit: over an empty `I` the supremum
`maxEntry` is `0`.
Catalogue: rt-def-coxeter-matrix-like-integer-m-i-i. -/
theorem maxEntry_empty_left {B : Type*} (M : CoxeterMatrix B) (I' : Set B) :
    M.maxEntry ∅ I' = 0 := by
  simp [CoxeterMatrix.maxEntry]

/-- Outside the source's setting, where `W_{I ∪ I'}` is finite, so `µ < ∞`: in the infinite
dihedral group (`m_{01} = ∞`) the largest entry on `{0} × {1}`
is `⊤`.
Catalogue: rt-def-coxeter-matrix-like-integer-m-i-i. -/
theorem maxEntry_infiniteDihedral :
    CoxeterMatrix.infiniteDihedral.maxEntry {0} {1} = ⊤ := by
  simp [CoxeterMatrix.maxEntry, CoxeterMatrix.entryENat, CoxeterMatrix.infiniteDihedral]

/-- The last clause of the source's definition, in the source's setting: in `A₂` with `τ = 1` the
`τ`-orbits are the singletons; `µ = 3 ≥ 3` and
`m = m' = 1 ≤ 2`, so `M_{{0},{1}} = µ = 3`.
Catalogue: rt-def-coxeter-matrix-like-integer-m-i-i. -/
theorem foldedEntry_A_two {W : Type*} [Group W] [Finite W]
    (cs : CoxeterSystem (CoxeterMatrix.A 2) W) : cs.foldedEntry {0} {1} = 3 := by
  have hm : (CoxeterMatrix.A 2).maxEntry {0} {0} = 1 := by
    simp [CoxeterMatrix.maxEntry, CoxeterMatrix.entryENat, CoxeterMatrix.A]
  have hm' : (CoxeterMatrix.A 2).maxEntry {1} {1} = 1 := by
    simp [CoxeterMatrix.maxEntry, CoxeterMatrix.entryENat, CoxeterMatrix.A]
  have hμ : (CoxeterMatrix.A 2).maxEntry {0} {1} = 3 := by
    simp [CoxeterMatrix.maxEntry, CoxeterMatrix.entryENat, CoxeterMatrix.A]
  have hne : ({0} : Set (Fin 2)) ≠ {1} := by simp
  have hfin : Finite (cs.parabolicSubgroup ({0} ∪ {1})) := inferInstance
  have hp : max ({0} : Set (Fin 2)).ncard ({1} : Set (Fin 2)).ncard /
      min ({0} : Set (Fin 2)).ncard ({1} : Set (Fin 2)).ncard = 1 := by
    rw [Set.ncard_singleton, Set.ncard_singleton]
    decide
  simp only [CoxeterSystem.foldedEntry]
  rw [if_neg hne, if_neg (not_not.mpr hfin), hμ, hm, hm', hp]
  norm_num

/-- Outside the source's setting, the default branch sets a value that no clause of the source's
definition sets: in `A₄` the sets `{0, 1}`, `{2, 3}` are not
orbits of a diagram automorphism (the flip's orbits are `{0, 3}`, `{1, 2}`); `µ = 3`,
`p = 1`, `(m, m') = (3, 3)`, and `M_{{0,1},{2,3}}` is `µ = 3`.
Catalogue: rt-def-coxeter-matrix-like-integer-m-i-i. -/
theorem foldedEntry_A_four_off_regime {W : Type*} [Group W] [Finite W]
    (cs : CoxeterSystem (CoxeterMatrix.A 4) W) : cs.foldedEntry {0, 1} {2, 3} = 3 := by
  have hm : (CoxeterMatrix.A 4).maxEntry {0, 1} {0, 1} = 3 := maxEntry_eq _ _ _ _ (by
      intro i hi i' hi'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hi'
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;>
        simp [CoxeterMatrix.entryENat, CoxeterMatrix.A])
    ⟨0, by simp, 1, by simp, by simp [CoxeterMatrix.entryENat, CoxeterMatrix.A]⟩
  have hm' : (CoxeterMatrix.A 4).maxEntry {2, 3} {2, 3} = 3 := maxEntry_eq _ _ _ _ (by
      intro i hi i' hi'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hi'
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;>
        simp [CoxeterMatrix.entryENat, CoxeterMatrix.A])
    ⟨2, by simp, 3, by simp, by simp [CoxeterMatrix.entryENat, CoxeterMatrix.A]⟩
  have hμ : (CoxeterMatrix.A 4).maxEntry {0, 1} {2, 3} = 3 := maxEntry_eq _ _ _ _ (by
      intro i hi i' hi'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hi'
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;>
        simp [CoxeterMatrix.entryENat, CoxeterMatrix.A] <;> norm_num)
    ⟨1, by simp, 2, by simp, by simp [CoxeterMatrix.entryENat, CoxeterMatrix.A]⟩
  have hne : ({0, 1} : Set (Fin 4)) ≠ {2, 3} := by
    intro h
    have := congrArg (fun s : Set (Fin 4) ↦ (0 : Fin 4) ∈ s) h
    simp at this
  have hfin : Finite (cs.parabolicSubgroup ({0, 1} ∪ {2, 3})) := inferInstance
  have hp : max ({0, 1} : Set (Fin 4)).ncard ({2, 3} : Set (Fin 4)).ncard /
      min ({0, 1} : Set (Fin 4)).ncard ({2, 3} : Set (Fin 4)).ncard = 1 := by
    rw [Set.ncard_pair (by decide), Set.ncard_pair (by decide)]
    decide
  simp only [CoxeterSystem.foldedEntry]
  rw [if_neg hne, if_neg (not_not.mpr hfin), hμ, hm, hm', hp]
  norm_num

end CoxeterSystem.GraphSanity
