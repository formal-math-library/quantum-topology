/-
Adjoint 1-cells among the 2-vector spaces of rank at most one.
-/
import Canon.Lemmas.Bicategory.RankOneTwoVect
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Adjoint 1-cells of the 2-vector spaces of rank at most one

In the bicategory `RankOneTwoVect.Obj` every 1-cell is left adjoint to its transpose.  As
adjoints are unique up to an invertible 2-cell, the vector space of any adjoint of a 1-cell has
the dimension of the 1-cell:

* `RankOneTwoVect.dim_id`: the identity of an object is a line exactly when the object has rank
  one;
* `RankOneTwoVect.dim_transpose`: the transpose of a 1-cell has the dimension of the 1-cell;
* `RankOneTwoVect.dim_eq_of_adjunction`: a right adjoint of a 1-cell has its dimension.
-/

open CategoryTheory Bicategory

namespace RankOneTwoVect

/-- The identity of an object is a line when the object has rank one, and the zero vector space
when it has rank zero. -/
theorem dim_id (a : Obj) : (𝟙 a : a ⟶ a).dim = a.rank := by
  obtain ⟨a⟩ := a
  revert a
  decide +kernel

/-- The transpose of a 1-cell has the dimension of the 1-cell. -/
theorem dim_transpose {a b : Obj} (f : a ⟶ b) : (transpose f).dim = f.dim := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨f⟩ := f
  revert a b f
  decide +kernel

/-- Adjoint 1-cells have the same dimension: a right adjoint of `f` is isomorphic to the
transpose of `f`. -/
theorem dim_eq_of_adjunction {a b : Obj} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    g.dim = f.dim :=
  (dim_eq_of_iso (conjugateIsoEquiv adj (adjunction f) (Iso.refl f))).trans (dim_transpose f)

end RankOneTwoVect
