import Canon.Lemmas.InfinityCat.HomotopicEdges
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-!
# The homotopy category of a nerve as a symmetric monoidal category

The homotopy category of the nerve of a category `E` is `E`, so that it is symmetric monoidal if `E`
is.

## Main definitions

* `ComplementaryLemmas.Spectral.NerveTensor.ofHo`: the homotopy category of the nerve is the category.
* `ComplementaryLemmas.Spectral.NerveTensor.monoidalHo`: its tensor product.
-/

universe v u

open CategoryTheory Simplicial SSet

noncomputable section

namespace ComplementaryLemmas.Spectral.NerveTensor

variable (E : Type u) [Category.{v} E]

/-- The functor from the homotopy category of the nerve of `E` to `E`. -/
def ofHo : hoFunctor.obj (nerve E) ⥤ E :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj (nerve E)) (fun x => nerveEquiv x)
    (fun e => nerve.homEquiv (Edge.ofTruncated e)) nerve.homEquiv_id
    fun h => nerve.homEquiv_comp (Edge.CompStruct.ofTruncated h)

variable {E}

/-- The morphism of an edge of the nerve. -/
theorem ofHo_map {x y : (nerve E) _⦋0⦌} (e : Edge x y) :
    (ofHo E).map (Truncated.HomotopyCategory.homMk e.toTruncated) = nerve.homEquiv e :=
  Category.id_comp _

instance : (ofHo E).Full where
  map_surjective {X Y} f := by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    exact ⟨_, (ofHo_map (nerve.homEquiv.symm f)).trans (nerve.homEquiv.apply_symm_apply f)⟩

instance : (ofHo E).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    obtain ⟨f, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq f
    obtain ⟨g, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq g
    exact congrArg (fun e : Edge x y => Truncated.HomotopyCategory.homMk e.toTruncated)
      (nerve.homEquiv.injective ((ofHo_map f).symm.trans (h.trans (ofHo_map g))))

instance : (ofHo E).EssSurj where
  mem_essImage e := ⟨Truncated.HomotopyCategory.mk (nerveEquiv.symm e), ⟨Iso.refl _⟩⟩

instance : (ofHo E).IsEquivalence where

variable (E) [MonoidalCategory E]

/-- The monoidal structure of a category, on the homotopy category of its nerve. -/
@[instance_reducible]
def monoidalHo : MonoidalCategory (hoFunctor.obj (nerve E)) :=
  inferInstanceAs (MonoidalCategory (Monoidal.Transported (ofHo E).asEquivalence.symm))

variable [SymmetricCategory E]

/-- The symmetry of a category, on the homotopy category of its nerve. -/
@[instance_reducible]
def symmetricHo :
    letI := monoidalHo E
    SymmetricCategory (hoFunctor.obj (nerve E)) :=
  inferInstanceAs (SymmetricCategory (Monoidal.Transported (ofHo E).asEquivalence.symm))

/-- The homotopy category of the nerve is the category, as a symmetric monoidal category. -/
@[instance_reducible]
def braidedOfHo :
    letI := monoidalHo E
    letI := symmetricHo E
    (ofHo E).Braided :=
  inferInstanceAs (Monoidal.equivalenceTransported (ofHo E).asEquivalence.symm).inverse.Braided

end ComplementaryLemmas.Spectral.NerveTensor
