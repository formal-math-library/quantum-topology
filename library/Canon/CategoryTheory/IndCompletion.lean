/-
The ind-completion of a category.
-/
import Mathlib.CategoryTheory.Limits.Indization.Category

/-!
# The ind-completion of a category

The ind-completion `ind(C)` of a category `C` is obtained from `C` by freely adjoining the
colimits of filtered diagrams in `C`.  Its model here is Mathlib's category `CategoryTheory.Ind C`
of ind-objects: the presheaves of sets on `C` that are colimits of small filtered diagrams of
representable presheaves, with all maps of presheaves between them as morphisms.

## Main definitions

* `CategoryTheory.IndCompletion C`: the ind-completion of `C`.
-/

universe v u

namespace CategoryTheory

/-- The **ind-completion** `ind(C)` of a category `C`: the category of ind-objects of `C`, which
are the presheaves of sets on `C` that are colimits of small filtered diagrams of representable
presheaves, with the maps of presheaves as morphisms.  It contains `C` as a full subcategory
through the Yoneda embedding `CategoryTheory.Ind.yoneda`, it has the colimits of all small
filtered diagrams, and each of its objects is the colimit of a small filtered diagram in `C`.

Convention: `C` has its objects in any universe and its morphisms in `Type v`, the small filtered
diagrams are those indexed by categories in `Type v`, and a small category is the case where the
objects of `C` are in `Type v` as well.

See more: bzbj-integrating-quantum-groups p.20 -/
abbrev IndCompletion (C : Type u) [Category.{v} C] : Type (max u (v + 1)) :=
  Ind C

end CategoryTheory
