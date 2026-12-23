/-
Morphisms of the category of finite families of boxes in Euclidean space.
-/
import Canon.FactorizationHomology.BoxComparison
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Families of boxes in Euclidean space

The functor from families of boxes in `ℝⁿ` to families of opens is fully faithful.  Among their
morphisms are the refinements and, more generally, the renumberings followed by refinements.

## Main definitions

* `FactorizationHomology.BoxTuple.refinement`: the morphisms whose map of indices is the identity.
* `FactorizationHomology.BoxTuple.reindexing`: those whose map of indices is a bijection.
* `FactorizationHomology.BoxTuple.ofTuple`: families of `m` boxes, ordered by refinement.
-/

universe u

open CategoryTheory TopologicalSpace
open InfinityCat

noncomputable section

namespace FactorizationHomology

namespace BoxTuple

variable {n : ℕ}

instance : (toOpenFam.{u} n).Faithful where
  map_injective h := hom_ext (congrArg Subtype.val h :)

instance : (toOpenFam.{u} n).Full where
  map_surjective {U V} f := ⟨⟨f.1, (isHom_opens_iff f.1).1 f.2⟩, rfl⟩

/-- The morphisms whose map of indices is the identity: each box goes into the box of the same
index. -/
def refinement : MorphismProperty (BoxTuple n) :=
  fun {U V} f => ∃ h : U.card = V.card, ∀ a, f.1 a = some (Fin.cast h a)

instance : (refinement (n := n)).IsMultiplicative where
  id_mem _ := ⟨rfl, fun _ => rfl⟩
  comp_mem f g := fun ⟨h, hf⟩ ⟨h', hg⟩ =>
    ⟨h.trans h', fun a => by simp [hf a, hg]⟩

/-- The morphisms whose map of indices is a bijection: the boxes are renumbered and increased. -/
def reindexing : MorphismProperty (BoxTuple n) :=
  fun {U V} f => ∃ e : Fin U.card ≃ Fin V.card, ∀ a, f.1 a = some (e a)

instance : (reindexing (n := n)).IsMultiplicative where
  id_mem U := ⟨Equiv.refl _, fun _ => rfl⟩
  comp_mem f g := fun ⟨e, he⟩ ⟨e', he'⟩ => ⟨e.trans e', fun a => by simp [he a, he']⟩

/-- A refinement renumbers by the identity. -/
theorem refinement_le_reindexing : refinement (n := n) ≤ reindexing :=
  fun _ _ _ ⟨h, hf⟩ => ⟨finCongr h, hf⟩

/-- Renumbering the boxes of a family along a bijection. -/
def renumber (U : BoxTuple n) {m : ℕ} (e : Fin U.card ≃ Fin m) : U ≅ of (U.box ∘ e.symm) where
  hom := ⟨fun a => some (e a), fun a b h => by
      obtain rfl := Option.some_injective _ h
      exact le_of_eq (congrArg U.box (e.symm_apply_apply a).symm),
    fun _ _ _ h h' hne => absurd (e.injective (Option.some_injective _ (h.trans h'.symm))) hne⟩
  inv := ⟨fun b => some (e.symm b), fun a b h => by
      obtain rfl := Option.some_injective _ h
      exact le_rfl,
    fun _ _ _ h h' hne =>
      absurd (e.symm.injective (Option.some_injective _ (h.trans h'.symm))) hne⟩
  hom_inv_id := hom_ext (funext fun a => by simp)
  inv_hom_id := hom_ext (funext fun a => by simp)

/-- A morphism that renumbers is a renumbering followed by a refinement. -/
theorem exists_renumber_comp_of_reindexing {U V : BoxTuple n} {f : U ⟶ V} (hf : reindexing f) :
    ∃ (e : Fin U.card ≃ Fin V.card) (g : of (U.box ∘ e.symm) ⟶ V),
      refinement g ∧ (renumber U e).hom ≫ g = f := by
  obtain ⟨e, he⟩ := hf
  refine ⟨e, ⟨some, fun b b' h => ?_,
    fun _ _ _ h h' hne => absurd (Option.some_injective _ (h.trans h'.symm)) hne⟩,
    ⟨rfl, fun _ => rfl⟩, hom_ext (funext fun a => (he a).symm)⟩
  obtain rfl := Option.some_injective _ h
  exact f.2.1 (e.symm b) b (by rw [he, e.apply_symm_apply])

/-- Boxes contained one by one in those of another family give a morphism, when the boxes that
share an index are disjoint: here no two do. -/
theorem isHom_refine {m : ℕ} {a b : Fin m → RnBox n} (h : a ≤ b) :
    IsHom (of a) (of b) some :=
  ⟨fun i j e => by obtain rfl := Option.some_injective _ e; exact h i,
    fun _ _ _ e e' hne => absurd (Option.some_injective _ (e.trans e'.symm)) hne⟩

/-- The families of `m` boxes, to be ordered by refinement. -/
def Refinements (n m : ℕ) : Type := Fin m → RnBox n

/-- Families of `m` boxes are ordered box by box, and any two have a common coarsening. -/
instance (m : ℕ) : SemilatticeSup (Refinements n m) :=
  inferInstanceAs (SemilatticeSup (Fin m → RnBox n))

/-- The families of `m` boxes, ordered by refinement, in the category of families of boxes. -/
def ofTuple (n m : ℕ) : Refinements n m ⥤ BoxTuple n where
  obj a := of a
  map h := ⟨some, isHom_refine (leOfHom h)⟩
  map_id _ := rfl
  map_comp _ _ := Subtype.ext (funext fun _ => rfl)

/-- Increasing every box of a family is a refinement. -/
theorem refinement_ofTuple_map {m : ℕ} {a b : Refinements n m} (h : a ⟶ b) :
    refinement ((ofTuple n m).map h) :=
  ⟨rfl, fun _ => rfl⟩

end BoxTuple

end FactorizationHomology

end
