/-
Topological categories of pieces in which morphisms into a disjoint union split over the parts.
-/
import Canon.Lemmas.InfinityCat.DisjointUnion

/-!
# Disjoint unions with selections

A topological category with underlying sets has selections when every finite family has a
disjoint union, the morphisms into a part are those into the union with image in the part, this
condition is open and closed, and every morphism into a union splits its source over the parts.
Formal unions of pieces have this property.

See more: Ayala–Francis, *Factorization homology of topological manifolds*, proof of Lemma 2.16.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.HasSelections U`.
* `FieldTheoryResults.DefectTriple.isDisjointUnion_reindex`: reindexing disjoint unions.
-/

universe w v u

open CategoryTheory Set Topology InfinityCat

namespace FieldTheoryResults.DefectTriple

variable {C : Type u} [Category.{v} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

/-- Morphisms into disjoint unions split over the parts. -/
structure HasSelections (U : C ⥤ Type w) : Prop where
  /-- All morphisms have injective underlying maps. -/
  injective_map : ∀ {X Y : C} (f : X ⟶ Y), Function.Injective (U.map f)
  /-- Finite families have disjoint unions. -/
  exists_isDisjointUnion : ∀ (ι : Type) [Finite ι] (M : ι → C),
    ∃ (S : C) (inc : ∀ i, M i ⟶ S), IsDisjointUnion U M S inc
  /-- The morphisms into a part are embedded in those into the union. -/
  isEmbedding_comp : ∀ {ι : Type} [Finite ι] {M : ι → C} {S : C} {inc : ∀ i, M i ⟶ S},
    IsDisjointUnion U M S inc → ∀ (i : ι) (A : C), IsEmbedding fun g : A ⟶ M i => g ≫ inc i
  /-- A morphism with image in a part factors through it. -/
  exists_comp_eq : ∀ {ι : Type} [Finite ι] {M : ι → C} {S : C} {inc : ∀ i, M i ⟶ S},
    IsDisjointUnion U M S inc → ∀ (i : ι) {A : C} (f : A ⟶ S),
      range (U.map f) ⊆ range (U.map (inc i)) → ∃ g, g ≫ inc i = f
  /-- Having image in a part is open and closed. -/
  isClopen_range_subset : ∀ {ι : Type} [Finite ι] {M : ι → C} {S : C} {inc : ∀ i, M i ⟶ S},
    IsDisjointUnion U M S inc → ∀ (i : ι) (A : C),
      IsClopen {f : A ⟶ S | range (U.map f) ⊆ range (U.map (inc i))}
  /-- The source of a morphism into a union is the union of the parts over the parts. -/
  exists_decomposition : ∀ {ι : Type} [Finite ι] {M : ι → C} {S : C} {inc : ∀ i, M i ⟶ S},
    IsDisjointUnion U M S inc → ∀ {Z : C} (f : Z ⟶ S),
      ∃ (M' : ι → C) (inc' : ∀ i, M' i ⟶ Z), IsDisjointUnion U M' Z inc' ∧
        ∀ i, range (U.map (inc' i ≫ f)) ⊆ range (U.map (inc i))

variable {U : C ⥤ Type w}

/-- A disjoint union is one along an equivalence of index sets. -/
theorem isDisjointUnion_reindex {ι κ : Type} {M : ι → C} {S : C} {inc : ∀ i, M i ⟶ S}
    (e : κ ≃ ι) (h : IsDisjointUnion U M S inc) :
    IsDisjointUnion U (fun k => M (e k)) S fun k => inc (e k) := by
  refine ⟨fun k => h.1 _, fun k k' hk => h.2.1 (e.injective.ne hk), ?_, fun Z => ?_,
    fun Z f hf hd => ?_⟩
  · exact (e.surjective.iUnion_comp fun i => range (U.map (inc i))).trans h.2.2.1
  · refine (Homeomorph.piCongrLeft (Y := fun i => (M i ⟶ Z)) e).symm.isEmbedding.comp
      (h.2.2.2.1 Z)
  · let f' : ∀ i, M i ⟶ Z := Equiv.piCongrLeft (fun i => (M i ⟶ Z)) e f
    have hf' : ∀ k, f' (e k) = f k :=
      fun k => Equiv.piCongrLeft_apply_apply (fun i => (M i ⟶ Z)) e f k
    obtain ⟨g, hg⟩ := h.2.2.2.2 Z f' (fun i => by
      obtain ⟨k, rfl⟩ := e.surjective i
      exact (hf' k).symm ▸ hf k) fun i i' hne => by
      obtain ⟨k, rfl⟩ := e.surjective i
      obtain ⟨k', rfl⟩ := e.surjective i'
      simp only [hf']
      exact hd fun hk => hne (congrArg e hk)
    exact ⟨g, fun k => (hg (e k)).trans (hf' k)⟩

end FieldTheoryResults.DefectTriple
