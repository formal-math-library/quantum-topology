/-
Pairs of objects of two topological categories with underlying sets.
-/
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctor
import Canon.Lemmas.InfinityCat.DisjointUnion

/-!
# Pairs of objects

A pair of objects of two topological categories with underlying sets has as underlying set the
disjoint union of theirs.  An object of either category is a pair with an empty partner, and
every pair is the disjoint union of its two parts.

See more: Lurie, *Higher algebra*, 2.1.1.23.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.ObjectPairs`, `FieldTheoryResults.DefectTriple.pairPoints`
* `FieldTheoryResults.DefectTriple.EmptyObject`: empty objects.
* `FieldTheoryResults.DefectTriple.leftPair`, `FieldTheoryResults.DefectTriple.rightPair`
* `FieldTheoryResults.DefectTriple.isDisjointUnion_objectPairs`
-/

universe u

open CategoryTheory Topology InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- An object with no points and one morphism to every object. -/
structure EmptyObject {C : Type (u + 1)} [Category.{u} C] (U : C ⥤ Type u) : Type (u + 1) where
  /-- The object. -/
  obj : C
  /-- It has no points. -/
  isEmpty : IsEmpty (U.obj obj)
  /-- It has one morphism to every object. -/
  unique : ∀ Z, Unique (obj ⟶ Z)

/-- Morphisms out of an empty object agree. -/
theorem EmptyObject.hom_ext {C : Type (u + 1)} [Category.{u} C] {U : C ⥤ Type u}
    (e : EmptyObject U) {Z : C} (f g : e.obj ⟶ Z) : f = g :=
  ((e.unique Z).uniq f).trans ((e.unique Z).uniq g).symm

/-- Pairs of objects. -/
def ObjectPairs (C D : Type (u + 1)) : Type (u + 1) :=
  C × D

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]

instance : Category.{u} (ObjectPairs C D) :=
  inferInstanceAs (Category.{u} (C × D))

variable [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : D, TopologicalSpace (X ⟶ Y)]

instance instTopologicalSpaceHomObjectPairs (a b : ObjectPairs C D) : TopologicalSpace (a ⟶ b) :=
  inferInstanceAs (TopologicalSpace ((a.1 ⟶ b.1) × (a.2 ⟶ b.2)))

variable {U : C ⥤ Type u} {U' : D ⥤ Type u}

variable (U U') in
/-- The points of a pair are the points of its two objects. -/
def pairPoints : ObjectPairs C D ⥤ Type u where
  obj a := U.obj a.1 ⊕ U'.obj a.2
  map f := ↾(Sum.map (U.map f.1) (U'.map f.2))
  map_id a := by
    ext (x | x)
    · exact congrArg Sum.inl (U.map_id_apply _ x)
    · exact congrArg Sum.inr (U'.map_id_apply _ x)
  map_comp f g := by
    ext (x | x)
    · exact congrArg Sum.inl (U.map_comp_apply f.1 g.1 x)
    · exact congrArg Sum.inr (U'.map_comp_apply f.2 g.2 x)

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : D, TopologicalSpace (X ⟶ Y)] in
/-- A morphism of pairs is injective when its components are. -/
theorem injective_pairPoints_map (hU : ∀ {a b : C} (f : a ⟶ b), Function.Injective (U.map f))
    (hU' : ∀ {a b : D} (f : a ⟶ b), Function.Injective (U'.map f)) {a b : ObjectPairs C D}
    (f : a ⟶ b) : Function.Injective ((pairPoints U U').map f) :=
  Sum.map_injective.2 ⟨hU f.1, hU' f.2⟩

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : D, TopologicalSpace (X ⟶ Y)] in
/-- Morphisms of pairs have disjoint images when both components do. -/
theorem disjoint_range_pairPoints_iff {a a' b : ObjectPairs C D} (f : a ⟶ b) (g : a' ⟶ b) :
    Disjoint (Set.range ((pairPoints U U').map f)) (Set.range ((pairPoints U U').map g)) ↔
      Disjoint (Set.range (U.map f.1)) (Set.range (U.map g.1)) ∧
        Disjoint (Set.range (U'.map f.2)) (Set.range (U'.map g.2)) := by
  simp only [Set.disjoint_left]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact h ⟨Sum.inl x, rfl⟩ ⟨Sum.inl y, congrArg Sum.inl hy⟩
    · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact h ⟨Sum.inr x, rfl⟩ ⟨Sum.inr y, congrArg Sum.inr hy⟩
  · rintro ⟨h₁, h₂⟩ _ ⟨x | x, rfl⟩ ⟨y | y, hy⟩
    · exact h₁ ⟨x, rfl⟩ ⟨y, Sum.inl_injective hy⟩
    · exact Sum.inr_ne_inl hy
    · exact Sum.inl_ne_inr hy
    · exact h₂ ⟨x, rfl⟩ ⟨y, Sum.inr_injective hy⟩

/-- Composition of pairs is continuous. -/
theorem continuous_pairComp
    (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    (hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    (a b c : ObjectPairs C D) : Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2 :=
  ((hC a.1 b.1 c.1).comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).prodMk
    ((hD a.2 b.2 c.2).comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd)))

/-- The first object of a pair. -/
def pairFst : ObjectPairs C D ⥤ C :=
  CategoryTheory.Prod.fst C D

/-- The second object of a pair. -/
def pairSnd : ObjectPairs C D ⥤ D :=
  CategoryTheory.Prod.snd C D

/-- An object of the first category as a pair with an empty partner. -/
def leftPair (e : EmptyObject U') : C ⥤ ObjectPairs C D :=
  CategoryTheory.Prod.sectL C e.obj

/-- An object of the second category as a pair with an empty partner. -/
def rightPair (e : EmptyObject U) : D ⥤ ObjectPairs C D :=
  CategoryTheory.Prod.sectR e.obj D

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : D, TopologicalSpace (X ⟶ Y)] in
/-- The first object keeps embeddings disjoint. -/
theorem keepsDisjoint_pairFst :
    KeepsDisjoint (pairPoints U U') U (pairFst (C := C) (D := D)) :=
  ⟨fun _ h _ _ e => Sum.inl_injective (h (congrArg Sum.inl e)),
    fun f g h => ((disjoint_range_pairPoints_iff f g).1 h).1⟩

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : D, TopologicalSpace (X ⟶ Y)] in
/-- The second object keeps embeddings disjoint. -/
theorem keepsDisjoint_pairSnd :
    KeepsDisjoint (pairPoints U U') U' (pairSnd (C := C) (D := D)) :=
  ⟨fun _ h _ _ e => Sum.inr_injective (h (congrArg Sum.inr e)),
    fun f g h => ((disjoint_range_pairPoints_iff f g).1 h).2⟩

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : D, TopologicalSpace (X ⟶ Y)] in
/-- Pairs with an empty second object keep embeddings disjoint. -/
theorem keepsDisjoint_leftPair (e : EmptyObject U') :
    KeepsDisjoint U (pairPoints U U') (leftPair (C := C) e) := by
  refine ⟨fun _ h => Sum.map_injective.2 ⟨h, fun x => (e.isEmpty.false x).elim⟩,
    fun f g h => (disjoint_range_pairPoints_iff _ _).2 ⟨h, ?_⟩⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ -
  exact e.isEmpty.false x

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : D, TopologicalSpace (X ⟶ Y)] in
/-- Pairs with an empty first object keep embeddings disjoint. -/
theorem keepsDisjoint_rightPair (e : EmptyObject U) :
    KeepsDisjoint U' (pairPoints U U') (rightPair (D := D) e) := by
  refine ⟨fun _ h => Sum.map_injective.2 ⟨fun x => (e.isEmpty.false x).elim, h⟩,
    fun f g h => (disjoint_range_pairPoints_iff _ _).2 ⟨?_, h⟩⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ -
  exact e.isEmpty.false x

/-- A family of pairs has as disjoint union the pair of those of the two families of objects. -/
theorem isDisjointUnion_objectPairs {ι : Type} {M : ι → ObjectPairs C D} {S : ObjectPairs C D}
    {inc : ∀ i, M i ⟶ S} (h : IsDisjointUnion U (fun i => (M i).1) S.1 fun i => (inc i).1)
    (h' : IsDisjointUnion U' (fun i => (M i).2) S.2 fun i => (inc i).2) :
    IsDisjointUnion (pairPoints U U') M S inc := by
  obtain ⟨hi, hd, hu, he, hx⟩ := h
  obtain ⟨hi', hd', hu', he', hx'⟩ := h'
  refine ⟨fun i => Sum.map_injective.2 ⟨hi i, hi' i⟩,
    fun i j hij => (disjoint_range_pairPoints_iff _ _).2 ⟨hd hij, hd' hij⟩, ?_, fun Z => ?_,
    fun Z f hf hfd => ?_⟩
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    rcases x with x | x
    · obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 (hu.ge (Set.mem_univ x))
      exact ⟨i, Sum.inl y, congrArg Sum.inl hy⟩
    · obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 (hu'.ge (Set.mem_univ x))
      exact ⟨i, Sum.inr y, congrArg Sum.inr hy⟩
  · let e : (∀ i, (M i).1 ⟶ Z.1) × (∀ i, (M i).2 ⟶ Z.2) ≃ₜ ∀ i, (M i ⟶ Z) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun p => (fun i => (p i).1, fun i => (p i).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_pi fun i => ((continuous_apply i).comp continuous_fst).prodMk
          ((continuous_apply i).comp continuous_snd)
        continuous_invFun := (continuous_pi fun i => continuous_fst.comp
          (continuous_apply i)).prodMk (continuous_pi fun i => continuous_snd.comp
            (continuous_apply i)) }
    exact e.isEmbedding.comp ((he Z.1).prodMap (he' Z.2))
  · obtain ⟨g, hg⟩ := hx Z.1 (fun i => (f i).1) (fun i => (Sum.map_injective.1 (hf i)).1)
      fun i j hij => ((disjoint_range_pairPoints_iff _ _).1 (hfd hij)).1
    obtain ⟨g', hg'⟩ := hx' Z.2 (fun i => (f i).2) (fun i => (Sum.map_injective.1 (hf i)).2)
      fun i j hij => ((disjoint_range_pairPoints_iff _ _).1 (hfd hij)).2
    exact ⟨(g, g'), fun i => Prod.ext (hg i) (hg' i)⟩

end FieldTheoryResults.DefectTriple
