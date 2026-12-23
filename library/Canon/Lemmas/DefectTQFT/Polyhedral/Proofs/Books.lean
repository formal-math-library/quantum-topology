/-
Triangulations of spaces that look like books.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.BookSides
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.Filtration

/-!
# Triangulating books

A compact filtered space of dimension at most three that looks like a book near each point is
triangulated from one dimension to the next, since its steps are attached along half spaces.

## Main result

* `Canon.exists_triangulation_of_books`
-/

open Set Filter Topology OrientedStratified CutOpen

namespace Canon

section Sides

variable {X : Type} [TopologicalSpace X] {E : Set X} {F : ℕ → Set X}

omit [TopologicalSpace X] in
theorem disjointed_eq_stratumOf (j : ℕ) : disjointed F j = stratumOf F j := by
  rw [disjointed_eq_inter_compl]
  ext x
  simp [stratumOf]

omit [TopologicalSpace X] in
theorem preimage_union (hF : Monotone F) (k : ℕ) : (inclusion subset_union_left : F (k + 1) →
    ↥(F (k + 1) ∪ E)) ⁻¹' {x | (x : X) ∈ F k ∪ E} = base E F (k + 1) :=
  Set.ext fun _ => or_comm.trans (or_congr Iff.rfl ⟨fun h => ⟨k, k.lt_succ_self, h⟩,
    fun ⟨_, hj, h⟩ => hF (Nat.lt_succ_iff.1 hj) h⟩)

/-- Spaces with sides are attached step by step along half spaces. -/
theorem hasStrataSides (hE : IsClosed E) (hF : ∀ k, IsClosed (F k)) (hm : Monotone F)
    (h : ∀ x, IsSidedAt E F x) (k : ℕ) : HasStrataSides F E k := by
  let f : F (k + 1) → ↥(F (k + 1) ∪ E) := inclusion subset_union_left
  have hf : IsEmbedding f := .inclusion _
  have hA : IsClosed {x : ↥(F (k + 1) ∪ E) | (x : X) ∈ F k ∪ E} :=
    ((hF k).union hE).preimage continuous_subtype_val
  have hfA : {x : ↥(F (k + 1) ∪ E) | (x : X) ∈ F k ∪ E}ᶜ ⊆ range f :=
    fun x hx => ⟨⟨x, x.2.resolve_right fun h => hx (Or.inr h)⟩, rfl⟩
  have hb := preimage_union (E := E) hm k
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · change HasSidesAt _ _ _ _
    by_cases hxF : (x : X) ∈ F (k + 1)
    · refine HasSidesAt.map_of_isEmbedding (x := ⟨x, hxF⟩) hf hA hfA ?_ ?_
      · rintro (j | j)
        · rcases le_or_gt j (k + 1) with hj | hj
          · exact Or.inl fun y hy => ⟨⟨y, hm hj (disjointed_subset F j hy.1)⟩, rfl⟩
          · refine Or.inr (disjoint_left.2 fun y hy ⟨z, hz⟩ => ?_)
            rw [sideStratum, disjointed_eq_stratumOf] at hy
            exact hy.1.2 _ hj (hz ▸ z.2)
        · exact Or.inl fun y hy => ⟨⟨y, hm (by omega) (disjointed_subset F j hy.1)⟩, rfl⟩
      · rw [hb]
        refine (((h x).hasSidesAt k hxF (hb.subset hx)).comp_homeomorph
          (halfSpaceHomeomorph k)).of_strata ?_
        rintro (j | j)
        · refine ⟨(true, j), Set.ext fun y => ?_⟩
          rw [← preimage_comp, sideStratum, disjointed_eq_stratumOf]
          exact ⟨fun hy => ⟨Or.inl hy.2, iff_of_true hy.2 rfl, hy.1⟩,
            fun hy => ⟨hy.2.2, hy.2.1.2 rfl⟩⟩
        · refine ⟨(false, j), Set.ext fun y => ?_⟩
          rw [← preimage_comp, sideStratum, disjointed_eq_stratumOf]
          exact ⟨fun hy => ⟨Or.inr ⟨j, by omega, hy.1.1⟩, by simpa using hy.2, hy.1⟩,
            fun hy => ⟨hy.2.2, by simpa using hy.2.1⟩⟩
    · exact hasSidesAt_of_mem_nhds (mem_of_superset (((hF (k + 1)).isOpen_compl.preimage
        continuous_subtype_val).mem_nhds hxF) fun y hy => Or.inr (y.2.resolve_left hy))
  · obtain ⟨x, rfl⟩ := hfA hx
    obtain ⟨φ, hφ, ⟨v, hv⟩, hφb⟩ := (h x).exists_chart (k + 1) x.2 fun h => hx (hb.superset h)
    obtain rfl : φ v = x := hv
    have he := isOpenEmbedding_comp_of_notMem hf hA hfA hφ fun y h => hφb y (hb.subset h)
    exact ⟨(he.toOpenPartialHomeomorph _).symm, v, trivial, rfl⟩

end Sides

/-- **Triangulating books.** Let a compact space with a closed filtration look like a book, with
pages, near each of its points, or at its ends like the product of a book with the half line.  Then
each triangulation of the ends with its open simplices in strata is refined by one of the space. -/
theorem exists_triangulation_of_books {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {n : ℕ} (hn : n ≤ 3) {F : ℕ → Set X} (hm : Monotone F) (hF : ∀ k, IsClosed (F k)) {E : Set X}
    (hE : IsClosed E) (h : ∀ x, IsBookAt E F n x) (hp : ∀ x, HasPagesAt n F x)
    (TE : TriangulationB E) (hTE : TE.InStrata fun j => (↑) ⁻¹' disjointed F j) :
    ∃ T : TriangulationB X, T.Refines Subtype.val TE ∧ T.InStrata (disjointed F) := by
  have hs (x) : IsSidedAt E F x := (h x).isSidedAt (hp x)
  refine exists_triangulation_of_filtration hm hF hE ?_ hn ?_
    (fun k _ => hasStrataSides hE hF hm hs k) TE hTE
  · refine Finite.subset ?_ sdiff_subset
    have : CompactSpace (F 0) := isCompact_iff_compactSpace.1 (hF 0).isCompact
    have : DiscreteTopology (F 0) := discreteTopology_iff_isOpen_singleton.2 fun x => by
      obtain ⟨φ, hφ, ⟨v, hv⟩, -⟩ := (hs x).exists_chart 0 x.2 fun h =>
        h.elim (fun hE => (hs x).notMem hE x.2) fun ⟨j, hj, _⟩ => Nat.not_lt_zero j hj
      have hr := hφ.isOpen_range
      rwa [range_eq_singleton fun w => (congrArg φ (Subsingleton.elim w v)).trans hv] at hr
    exact finite_of_compact_of_discrete
  · exact eq_univ_of_forall fun x => Or.inl (h x).mem_top

end Canon
