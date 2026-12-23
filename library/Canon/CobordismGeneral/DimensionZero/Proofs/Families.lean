import Canon.CobordismGeneral.DimensionZero.Proofs.Sections

/-!
# Bordisms of dimension zero from sections

Finitely many graphs of continuous maps into `ℝ^∞`, pairwise disjoint, form a family of
zero-dimensional bordisms, and a family has exactly one framing, the empty one. So a simplex of
the framed bordisms of dimension zero is its tuple of parts, and every part is the union of the
graphs that lie in it.

## Main definitions

* `CobordismGeneral.DimensionZero.ofSects`: the simplex whose parts are given graphs.
* `CobordismGeneral.DimensionZero.sects`: the finite set of the graphs in a simplex.

## Main results

* `CobordismGeneral.DimensionZero.simplex_ext`: a simplex is its tuple of parts.
* `CobordismGeneral.DimensionZero.exists_part_of_mem_sects`: each graph has one label.
-/

open CategoryTheory Set Filter Topology Canon.Bordism

noncomputable section

namespace CobordismGeneral.DimensionZero

variable {l m : ℕ} {k : Fin 0 → ℕ} {a : SimplexCategory}

/-- The first coordinates and no time, as a chart of the graph of a map with values in them. -/
theorem isFibrewiseSubmanifold_graph (s : Sect l) {N : ℕ}
    (hN : ∀ t j, N ≤ j → s.toFun t j = 0) :
    IsFibrewiseSubmanifold 0 (inclPoint (n := 0) N ⁻¹' s.graph) := by
  let σ : (⊥ : Submodule ℝ ((Fin N → ℝ) × (Fin 0 → ℝ))) × Canon.TopologicalSimplex l →
      (Fin N → ℝ) × (Fin 0 → ℝ) :=
    fun x => (fun j => s.toFun x.2 j, fun i => i.elim0)
  have hσc : Continuous σ := by fun_prop
  have hσ : IsSmoothAlongFibres σ univ := by
    refine ⟨fun q _ => (contDiffAt_const : ContDiffAt ℝ _
      (fun _ : (⊥ : Submodule ℝ ((Fin N → ℝ) × (Fin 0 → ℝ))) =>
        ((fun j => s.toFun q.2 j, fun i => i.elim0) : (Fin N → ℝ) × (Fin 0 → ℝ))) q.1),
      fun i => ?_⟩
    cases i with
    | zero =>
      simp only [iteratedFDeriv_zero_eq_comp]
      exact ((continuousMultilinearCurryFin0 ℝ
        (⊥ : Submodule ℝ ((Fin N → ℝ) × (Fin 0 → ℝ)))
        ((Fin N → ℝ) × (Fin 0 → ℝ))).symm.continuous.comp hσc).continuousOn
    | succ i =>
      refine continuousOn_const (c := 0) |>.congr fun q _ => ?_
      simp [σ, iteratedFDeriv_succ_const]
  have hsec : ∀ x ∈ (univ : Set ((⊥ : Submodule ℝ ((Fin N → ℝ) × (Fin 0 → ℝ))) ×
      Canon.TopologicalSimplex l)), (0 : ((Fin N → ℝ) × (Fin 0 → ℝ)) →L[ℝ]
        (⊥ : Submodule ℝ ((Fin N → ℝ) × (Fin 0 → ℝ)))) (σ x) = x.1 :=
    fun x _ => Subsingleton.elim _ _
  intro p _
  refine ⟨graphChart ⊥ 0 (fun x => Subsingleton.elim _ _) univ isOpen_univ σ hσ hsec, ⊥,
    trivial, finrank_bot ℝ _, fun _ _ => rfl, isSmoothAlongFibres_graphChart.1,
    isSmoothAlongFibres_graphChart.2, fun q _ => ?_⟩
  refine Iff.trans ?_ (graphChart_mem_iff (mem_univ _)).symm
  rw [mem_preimage, Sect.mem_graph]
  constructor
  · intro h
    refine Prod.ext (funext fun j => ?_) (funext fun i => i.elim0)
    exact (congrFun h j).trans (dif_pos j.2)
  · intro h
    funext j
    by_cases hj : j < N
    · simpa [inclPoint, σ, hj] using congrFun (congrArg Prod.fst h) ⟨j, hj⟩
    · simpa [inclPoint, hj] using hN q.2 j (not_lt.1 hj)

/-- **The graph of a map is a family of bordisms.** -/
theorem isBordismFamily_graph (s : Sect l) (I : IntervalGrid k l) :
    IsBordismFamily I s.graph := by
  have : CompactSpace (Canon.TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  have hc : IsCompact s.graph :=
    isCompact_range (continuous_pos s.toFun.continuous continuous_id)
  obtain ⟨N, hN⟩ := s.exists_bound
  exact
    { mem_box := fun p _ i => i.elim0
      exists_chart := ⟨N, fun p hp j hj => Sect.mem_graph.1 hp ▸ hN p.2 j hj,
        isFibrewiseSubmanifold_graph s hN⟩
      isClosed := fun p hp _ => hc.isClosed.closure_subset hp
      proper := fun K hK _ => hc.inter_right (hK.isClosed.preimage continuous_timeParam)
      bounded := by
        refine Bornology.forall_isBounded_image_eval_iff.1 fun j => ?_
        rw [image_image]
        exact (hc.image (by fun_prop)).isBounded
      submersive := fun _ _ i => i.elim0 }

/-- The members of a family of zero-dimensional bordisms have no tangent vectors. -/
theorem verticalTangent_eq_bot {I : IntervalGrid k l} {M : Set (Point 0 l)}
    (hM : IsBordismFamily I M) {p : Point 0 l} : verticalTangent M p = ⊥ := by
  refine Submodule.span_eq_bot.2 fun v hv => ?_
  refine tangentConeAt_subset_zero (fun h => ?_) hv
  have hf : (fibre M p.2).Finite :=
    ((finite_family_fibre hM p.2).image fun q => q.1.1).subset
      fun e he => ⟨⟨(e, p.2), he⟩, rfl, rfl⟩
  obtain ⟨y, hy, hne⟩ := accPt_iff_nhds.1 h (fibre M p.2 \ {p.1})ᶜ
    ((hf.subset sdiff_le).isClosed.isOpen_compl.mem_nhds fun hc => hc.2 rfl)
  exact hy.1 ⟨hy.2, hne⟩

/-- **A simplex of framed zero-dimensional bordisms is its tuple of parts.** -/
theorem simplex_ext {σ τ : StructuredFamily (framingStructure 0) m k a}
    (h : σ.family.part = τ.family.part) : σ = τ := by
  obtain ⟨σ, φ⟩ := σ
  obtain ⟨τ, ψ⟩ := τ
  obtain rfl : σ = τ := BordismFamily.ext (funext fun i => i.elim0) h
  exact congrArg (Sigma.mk σ) (Framing.ext (funext fun p => funext fun i => i.elim0))

/-- The simplex whose parts are given graphs, pairwise disjoint. -/
def ofSects (k : Fin 0 → ℕ) {r : ℕ} (s : Fin r → Sect a.len)
    (h : ∀ i j t, (s i).toFun t = (s j).toFun t → i = j) :
    StructuredFamily (framingStructure 0) r k a :=
  ⟨{ intervals := fun i => i.elim0
     part := fun i => (s i).graph
     isBordismFamily := fun i => isBordismFamily_graph (s i) _
     disjoint := fun i j hij => Set.disjoint_left.2 fun p hi hj =>
       hij (h i j p.2 ((Sect.mem_graph.1 hi).trans (Sect.mem_graph.1 hj).symm)) },
   show Framing _ from
    { vec := fun _ i => i.elim0
      continuous_vec := continuous_pi fun i => i.elim0
      linearIndependent := fun _ => linearIndependent_empty_type
      span_eq := fun p => by
        rw [range_eq_empty, Submodule.span_empty,
          verticalTangent_eq_bot (BordismFamily.isBordismFamily_total _)] }⟩

section Graphs

variable (σ : StructuredFamily (framingStructure 0) m k a)

/-- The maps whose graphs lie in a simplex. -/
def sects : Finset (Sect a.len) :=
  (finite_liesIn σ.family.isBordismFamily_total).toFinset

variable {σ}

/-- The maps of a simplex are those with graph in it. -/
theorem mem_sects {s : Sect a.len} : s ∈ sects σ ↔ s.LiesIn σ.family.total :=
  Set.Finite.mem_toFinset _

/-- Maps of a simplex which meet are equal. -/
theorem sects_eq_of_eq {s s' : Sect a.len} (hs : s ∈ sects σ) (hs' : s' ∈ sects σ)
    {t : Canon.TopologicalSimplex a.len} (h : s.toFun t = s'.toFun t) : s = s' :=
  liesIn_eq σ.family.isBordismFamily_total (mem_sects.1 hs) (mem_sects.1 hs') h

/-- **Each graph of a simplex has one label.** -/
theorem exists_part_of_mem_sects {s : Sect a.len} (hs : s ∈ sects σ) :
    ∃! β, s.LiesIn (σ.family.part β) := by
  let t₀ : Canon.TopologicalSimplex a.len := stdSimplex.vertex 0
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (mem_sects.1 hs t₀)
  obtain ⟨s', ⟨hs', e⟩, -⟩ := existsUnique_liesIn (σ.family.isBordismFamily β) hβ
  obtain rfl : s' = s := liesIn_eq σ.family.isBordismFamily_total
    (fun t => mem_iUnion.2 ⟨β, hs' t⟩) (mem_sects.1 hs) (t := t₀) e
  exact ⟨β, hs', fun γ hγ => by_contra fun hne =>
    Set.disjoint_left.1 (σ.family.disjoint hne) (hγ t₀) hβ⟩

/-- A point of a part lies on a graph of that part. -/
theorem exists_sect_of_mem_part {β : Fin m} {p : Point 0 a.len} (hp : p ∈ σ.family.part β) :
    ∃ s ∈ sects σ, s.LiesIn (σ.family.part β) ∧ p ∈ s.graph := by
  obtain ⟨s, ⟨hs, e⟩, -⟩ := existsUnique_liesIn (σ.family.isBordismFamily β) hp
  exact ⟨s, mem_sects.2 fun t => mem_iUnion.2 ⟨β, hs t⟩, hs, Sect.mem_graph.2 e⟩

/-- The part of a label is the union of the graphs in it. -/
theorem mem_part_iff {β : Fin m} {p : Point 0 a.len} :
    p ∈ σ.family.part β ↔ ∃ s ∈ sects σ, s.LiesIn (σ.family.part β) ∧ p ∈ s.graph :=
  ⟨exists_sect_of_mem_part, fun ⟨_, _, hs, ⟨t, ht⟩⟩ => ht ▸ hs t⟩

end Graphs

end CobordismGeneral.DimensionZero
