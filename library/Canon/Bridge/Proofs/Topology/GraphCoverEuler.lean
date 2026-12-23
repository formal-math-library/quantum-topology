import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAdditivity

/-!
# The Euler characteristic of a space covered along a finite graph

If open contractible pieces, one for each vertex of a finite graph without loops, meet only in
open contractible gates, one for each edge, and the gates are disjoint, then the Euler
characteristic of the space is the number of vertices less the number of edges.

## Main results

* `Canon.HasEulerChar.biUnion_finset`: additivity over finitely many disjoint open sets.
* `Canon.HasEulerChar.of_graphCover`: vertices less edges, times that of a piece.
-/

noncomputable section

open Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- A set inside another one, as a subset of it, is homeomorphic to the set itself. -/
def preimageSubsetHomeomorph {A B : Set X} (h : A ⊆ B) : (Subtype.val ⁻¹' A : Set B) ≃ₜ A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Inclusion and exclusion for two open subsets of a space. -/
theorem HasEulerChar.union_of_inter {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) {a b c : ℤ}
    (ha : HasEulerChar A a) (hb : HasEulerChar B b) (hc : HasEulerChar ↥(A ∩ B) c) :
    HasEulerChar ↥(A ∪ B) (a + b - c) := by
  refine HasEulerChar.of_cover (U := (Subtype.val ⁻¹' A : Set ↥(A ∪ B)))
    (V := Subtype.val ⁻¹' B) (hA.preimage continuous_subtype_val)
    (hB.preimage continuous_subtype_val) (eq_univ_of_forall fun x => x.2)
    (ha.of_homeomorph (preimageSubsetHomeomorph subset_union_left).symm)
    (hb.of_homeomorph (preimageSubsetHomeomorph subset_union_right).symm) ?_
  exact (hc.of_homeomorph (preimageSubsetHomeomorph (inter_subset_left.trans subset_union_left)).symm)

/-- The Euler characteristic is additive over finitely many disjoint open sets. -/
theorem HasEulerChar.biUnion_finset {ι : Type*} (s : Finset ι) {A : ι → Set X} {χ : ι → ℤ}
    (hA : ∀ i ∈ s, IsOpen (A i)) (hd : (s : Set ι).PairwiseDisjoint A)
    (h : ∀ i ∈ s, HasEulerChar (A i) (χ i)) :
    HasEulerChar ↥(⋃ i ∈ s, A i) (∑ i ∈ s, χ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), A i) := by simp
    simpa using hasEulerChar_of_isEmpty
  | @insert i s his ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert his]
    have hdi : Disjoint (A i) (⋃ j ∈ s, A j) := disjoint_iUnion₂_right.2 fun j hj =>
      hd (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj) (by rintro rfl; exact his hj)
    have : IsEmpty ↥(A i ∩ ⋃ j ∈ s, A j) := by
      rw [disjoint_iff_inter_eq_empty.1 hdi]; simp
    have hU : IsOpen (⋃ j ∈ s, A j) :=
      isOpen_biUnion fun j hj => hA j (Finset.mem_insert_of_mem hj)
    have key := HasEulerChar.union_of_inter (hA i (Finset.mem_insert_self i s)) hU
      (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
        (hd.subset (by simp)) fun j hj => h j (Finset.mem_insert_of_mem hj))
      hasEulerChar_of_isEmpty
    rwa [sub_zero] at key

/-- A space covered along a finite graph without loops by pieces and gates of Euler characteristic
`k` has `k` times the number of vertices less the number of edges. -/
theorem HasEulerChar.of_graphCover {V E : Type*} [Fintype V] [Fintype E] {k : ℤ}
    {piece : V → Set X} {gate : E → Set X} {src tgt : E → V}
    (hopen : ∀ v, IsOpen (piece v)) (hgopen : ∀ e, IsOpen (gate e))
    (hpiece : ∀ v, HasEulerChar (piece v) k) (hgate : ∀ e, HasEulerChar (gate e) k)
    (hcov : ∀ x, ∃ v, x ∈ piece v) (hloop : ∀ e, src e ≠ tgt e)
    (hsub : ∀ e, gate e ⊆ piece (src e) ∩ piece (tgt e))
    (hdisj : Pairwise fun e e' => Disjoint (gate e) (gate e'))
    (hmeet : ∀ i j x, i ≠ j → x ∈ piece i → x ∈ piece j →
      ∃ e, x ∈ gate e ∧ (src e = i ∧ tgt e = j ∨ src e = j ∧ tgt e = i)) :
    HasEulerChar X (k * ((Fintype.card V : ℤ) - Fintype.card E)) := by
  classical
  suffices key : ∀ s : Finset V, HasEulerChar ↥(⋃ v ∈ s, piece v)
      (k * ((s.card : ℤ) - (Finset.univ.filter fun e => src e ∈ s ∧ tgt e ∈ s).card)) by
    have h := key Finset.univ
    have hu : (⋃ v ∈ (Finset.univ : Finset V), piece v) = univ := eq_univ_of_forall fun x => by
      simpa using hcov x
    rw [hu] at h
    simpa using h.of_homeomorph (Homeomorph.Set.univ X)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty ↥(⋃ v ∈ (∅ : Finset V), piece v) := by simp
    simpa using hasEulerChar_of_isEmpty
  | @insert v s hvs ih =>
    -- the new piece meets the old ones in the gates between it and them
    set J : Finset E := Finset.univ.filter fun e =>
      src e = v ∧ tgt e ∈ s ∨ tgt e = v ∧ src e ∈ s with hJ
    have hinter : piece v ∩ (⋃ u ∈ s, piece u) = ⋃ e ∈ J, gate e := by
      ext x
      simp only [mem_inter_iff, mem_iUnion, exists_prop, hJ, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hv, u, hu, hxu⟩
        obtain ⟨e, hxe, he⟩ := hmeet v u x (by rintro rfl; exact hvs hu) hv hxu
        refine ⟨e, ?_, hxe⟩
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2.symm ▸ hu⟩
        · exact Or.inr ⟨h2, h1.symm ▸ hu⟩
      · rintro ⟨e, (⟨h1, h2⟩ | ⟨h1, h2⟩), hxe⟩
        · exact ⟨h1 ▸ (hsub e hxe).1, _, h2, (hsub e hxe).2⟩
        · exact ⟨h1 ▸ (hsub e hxe).2, _, h2, (hsub e hxe).1⟩
    have hint : HasEulerChar ↥(piece v ∩ ⋃ u ∈ s, piece u) (k * J.card) := by
      rw [hinter, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      exact HasEulerChar.biUnion_finset J (fun e _ => hgopen e)
        (fun e _ e' _ h => hdisj h) fun e _ => hgate e
    have hcard : (Finset.univ.filter fun e => src e ∈ insert v s ∧ tgt e ∈ insert v s).card =
        (Finset.univ.filter fun e => src e ∈ s ∧ tgt e ∈ s).card + J.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext e
        simp only [hJ, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
          Finset.mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2 | h2⟩
          · exact absurd (h1.trans h2.symm) (hloop e)
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr ⟨h2, h1⟩)
          · exact Or.inl ⟨h1, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨Or.inr h1, Or.inr h2⟩
          · exact ⟨Or.inl h1, Or.inr h2⟩
          · exact ⟨Or.inr h2, Or.inl h1⟩
      · rw [Finset.disjoint_left]
        intro e he he'
        simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
        rcases he' with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hvs (h1 ▸ he.1)
        · exact hvs (h1 ▸ he.2)
    have hU : IsOpen (⋃ u ∈ s, piece u) := isOpen_biUnion fun u _ => hopen u
    have h := HasEulerChar.union_of_inter (hopen v) hU (hpiece v) ih hint
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hvs, hcard]
    convert h using 1
    push_cast
    ring

/-- A space covered along a finite graph without loops by contractible pieces and gates has as
Euler characteristic the number of vertices less the number of edges. -/
theorem HasEulerChar.of_contractibleGraphCover {V E : Type*} [Fintype V] [Fintype E]
    {piece : V → Set X} {gate : E → Set X} {src tgt : E → V}
    (hopen : ∀ v, IsOpen (piece v)) (hgopen : ∀ e, IsOpen (gate e))
    (hpiece : ∀ v, ContractibleSpace (piece v)) (hgate : ∀ e, ContractibleSpace (gate e))
    (hcov : ∀ x, ∃ v, x ∈ piece v) (hloop : ∀ e, src e ≠ tgt e)
    (hsub : ∀ e, gate e ⊆ piece (src e) ∩ piece (tgt e))
    (hdisj : Pairwise fun e e' => Disjoint (gate e) (gate e'))
    (hmeet : ∀ i j x, i ≠ j → x ∈ piece i → x ∈ piece j →
      ∃ e, x ∈ gate e ∧ (src e = i ∧ tgt e = j ∨ src e = j ∧ tgt e = i)) :
    HasEulerChar X ((Fintype.card V : ℤ) - Fintype.card E) := by
  simpa using HasEulerChar.of_graphCover (k := 1) hopen hgopen
    (fun v => by have := hpiece v; exact hasEulerChar_of_contractible)
    (fun e => by have := hgate e; exact hasEulerChar_of_contractible) hcov hloop hsub hdisj hmeet

end Canon

end
