/-
Tests for the map of Kan complexes of an edge of the ∞-category of spaces and for Yoneda embeddings.
-/
import Canon.AlgebraicTopology.Quasicategory.Stable.Ind
import Canon.AlgebraicTopology.Quasicategory.Stable.Ind.Widening.ExampleEdgeMapOfKanMap
import Canon.InfinityFoundations.Yoneda.Sanity
import Canon.Lemmas.ComplementaryLemmas.YonedaFields.Value
import Canon.Lemmas.InfinityCat.CoherentNerveYoneda

/-!
# Tests for `SSet.kanComplexNerve.edgeMapOfEdge` and `SSet.YonedaEmbedding`

The edge of `S` that a map `f : K ⟶ L` of Kan complexes gives is read back as `f`, in particular
the edge of an identity as the identity, and different maps are told apart.

The Yoneda embeddings of an ∞-category are those of the library's definition of this notion.  Every
small ∞-category has one, and so does the ∞-category of spaces; any two are naturally equivalent.
The value at `a` of the presheaf of `b` is the space of maps from `a` to `b`; it has a point exactly
when an edge leads from `a` to `b`.  A map that agrees with a Yoneda embedding on objects need not
be one.
-/

namespace SSet.StableIndSanity

universe u

open CategoryTheory Simplicial

open StableIndExample

/-- The map read off the edge of `f` is `f`. -/
theorem edgeMapOfEdge_edgeOfKanMap_eq
    {K L : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y} (f : K ⟶ L) :
    kanComplexNerve.edgeMapOfEdge (Edge.mk (edgeOfKanMap f) rfl rfl) = f.hom :=
  edgeMapOfEdge_edgeOfKanMap f

/-- The edge of the identity of a Kan complex is read as the identity. -/
theorem edgeMapOfEdge_edgeOfKanMap_id
    (K : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) :
    kanComplexNerve.edgeMapOfEdge (Edge.mk (edgeOfKanMap (𝟙 K)) rfl rfl) = 𝟙 K.obj :=
  edgeMapOfEdge_edgeOfKanMap (𝟙 K)

/-- Different maps give edges that are read differently. -/
theorem edgeMapOfEdge_ne
    {K L : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y} {f g : K ⟶ L}
    (h : f ≠ g) :
    kanComplexNerve.edgeMapOfEdge (Edge.mk (edgeOfKanMap f) rfl rfl) ≠
      kanComplexNerve.edgeMapOfEdge (Edge.mk (edgeOfKanMap g) rfl rfl) :=
  fun e => h (edgeMapOfEdge_edgeOfKanMap_injective f g e)

section Yoneda

variable {C : SSet.{u + 1}}

/-- The maps `C ⟶ P(C)` that are Yoneda embeddings are those of the library's definition, for the
simplicial sets that are ∞-categories. -/
theorem exists_yo_eq_iff (j : C ⟶ presheaves.{u} C) :
    (∃ Y : YonedaEmbedding.{u} C, Y.yo = j) ↔
      C.Quasicategory ∧ InfinityFoundations.IsYonedaEmbedding j := by
  constructor
  · rintro ⟨Y, rfl⟩
    have := Y.quasicategory
    exact ⟨this, leftFibrations_twistedDiagonal C, Y.classifies⟩
  · rintro ⟨hC, -, h⟩
    exact ⟨⟨hC, j, h⟩, rfl⟩

/-- A small ∞-category has a Yoneda embedding. -/
theorem nonempty_yonedaEmbedding_of_small [C.Quasicategory] [∀ n, Small.{u} (C.obj n)] :
    Nonempty (YonedaEmbedding.{u} C) := by
  obtain ⟨j, hj⟩ := InfinityFoundations.YonedaSanity.exists_isYonedaEmbedding (C := C)
  exact ⟨⟨inferInstance, j, hj.2⟩⟩

/-- The ∞-category of spaces, which is not small, has a Yoneda embedding. -/
theorem nonempty_yonedaEmbedding_spaces : Nonempty (YonedaEmbedding.{u} kanComplexNerve.{u}) := by
  have : Quasicategory kanComplexNerve.{u} := quasicategory_kanComplexNerve
  obtain ⟨j, hj⟩ := CoherentNerve.exists_isYonedaEmbedding_of_mono (𝟙 kanComplexNerve.{u})
  exact ⟨⟨this, j, hj.2⟩⟩

/-- Any two Yoneda embeddings of an ∞-category are naturally equivalent. -/
theorem areNaturallyEquivalent_yo (Y Y' : YonedaEmbedding.{u} C) :
    InfinityCat.AreNaturallyEquivalent Y.yo Y'.yo := by
  have := Y.quasicategory
  exact (InfinityFoundations.YonedaSanity.isYonedaEmbedding_iff_areNaturallyEquivalent
    ((exists_yo_eq_iff Y.yo).1 ⟨Y, rfl⟩).2).1 ((exists_yo_eq_iff Y'.yo).1 ⟨Y', rfl⟩).2

/-- The value at `a` of the presheaf that a Yoneda embedding attaches to `b` is the space of maps
from `a` to `b`. -/
theorem exists_isWeakEquivalence_value (Y : YonedaEmbedding.{u} C) (a b : C _⦋0⦌) :
    ∃ f : homSpace C a b ⟶ uliftFunctor.{u + 1, u}.obj
      (((Y.yo ≫ evalAt kanComplexNerve.{u} (opObjEquiv.symm a)).app _ b).obj ⟨⟨0⟩⟩).obj,
        IsWeakEquivalence f :=
  have := Y.quasicategory
  ComplementaryLemmas.exists_isWeakEquivalence_homSpace_value ((exists_yo_eq_iff Y.yo).1 ⟨Y, rfl⟩).2 a b

/-- The value at `a` of the presheaf that a Yoneda embedding attaches to `b` has a point exactly
when an edge leads from `a` to `b`. -/
theorem nonempty_value_iff (Y : YonedaEmbedding.{u} C) (a b : C _⦋0⦌) :
    Nonempty (Edge kanComplexNerve.point
      ((evalAt kanComplexNerve.{u} (opObjEquiv.symm a)).app _ (Y.yo.app _ b))) ↔
        Nonempty (Edge a b) := by
  rw [← InfinityFoundations.YonedaSanity.nonempty_value_iff
    ((exists_yo_eq_iff Y.yo).1 ⟨Y, rfl⟩).2 a b, InfinityFoundations.YonedaSanity.adjointFunctor_app]

/-- A map that agrees with a Yoneda embedding on objects need not be one: the arrows act on the
presheaves, too. -/
theorem exists_eq_on_objects_forall_ne :
    ∃ (C : SSet.{u + 1}) (Y : YonedaEmbedding.{u} C) (j : C ⟶ presheaves.{u} C),
      (∀ x : C _⦋0⦌, j.app _ x = Y.yo.app _ x) ∧ ∀ Y' : YonedaEmbedding.{u} C, Y'.yo ≠ j := by
  obtain ⟨C, hC, j, j', -, hj, -, h, hj', -⟩ :=
    InfinityFoundations.YonedaSanity.exists_eq_on_objects_not_isYonedaEmbedding.{u}
  obtain ⟨Y, rfl⟩ := (exists_yo_eq_iff j).2 ⟨hC, hj⟩
  exact ⟨C, Y, j', h, fun Y' e => hj' ((exists_yo_eq_iff j').1 ⟨Y', e⟩).2⟩

end Yoneda

end SSet.StableIndSanity
