/-
The one-object linear 2-category of non-negatively graded vector spaces.
-/
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjLinear
import Canon.TensorCat.VecG
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The one-object 2-category of non-negatively graded vector spaces

The finite-dimensional rational vector spaces graded by the non-negative integers are a full
monoidal subcategory of those graded by all integers.  Taken as the 1-morphisms of a bicategory
with one object, composed by the tensor product, they form a linear 2-category with zero
1-morphisms.  Composition with the line in degree one raises all degrees by one: it is fully
faithful, and the line is not an equivalence, because nothing has degree minus one.

## Main definitions and results

* `CategoryTheory.NonnegGraded.isNonneg`: the graded vector spaces with non-negative degrees.
* `CategoryTheory.NonnegGraded.locallyLinear`, `CategoryTheory.NonnegGraded.locallyPointed`: the
  linear 2-category structure.
* `CategoryTheory.NonnegGraded.not_isZeroObject`: the object is not a zero object.
* `CategoryTheory.NonnegGraded.isFullyFaithful_shift`,
  `CategoryTheory.NonnegGraded.not_isEquivalence_shift`: the line in degree one is fully faithful
  and not an equivalence.
-/

namespace CategoryTheory.NonnegGraded

open Bicategory MonoidalCategory TensorCat TensorCat.VecG

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- A finite-dimensional rational vector space graded by the integers is *non-negatively graded*
when all its degrees are non-negative. -/
def isNonneg :
    ObjectProperty (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative ℤ) ℚˣ)) :=
  fun X => ∀ i, 0 ≤ (Obj.deg X i).toAdd

/-- The unit and the tensor products of non-negatively graded vector spaces are non-negatively
graded. -/
instance : isNonneg.IsMonoidal where
  prop_unit _ := le_rfl
  prop_tensor _ _ h₁ h₂ i := add_nonneg (h₁ i.1) (h₂ i.2)

/-- The one-object bicategory of non-negatively graded vector spaces is a linear 2-category. -/
theorem locallyLinear : LocallyLinear ℚ (MonoidalSingleObj isNonneg.FullSubcategory) :=
  MonoidalSingleObj.locallyLinear ℚ _ fun X Y =>
    have : FiniteDimensional ℚ (X.obj ⟶ Y.obj) :=
      inferInstanceAs (FiniteDimensional ℚ (homSubmodule ℚ (Obj.deg X.obj) (Obj.deg Y.obj)))
    Module.Finite.equiv InducedCategory.homLinearEquiv.symm

/-- The zero vector space is a zero object of the category of 1-morphisms of the one-object
bicategory of non-negatively graded vector spaces. -/
theorem locallyPointed : LocallyPointed (MonoidalSingleObj isNonneg.FullSubcategory) := by
  refine ⟨fun _ _ => ⟨⟨(⟨Obj.of ℚ _ PEmpty fun i => i.elim, fun i => i.elim⟩ :
    isNonneg.FullSubcategory), ?_⟩⟩⟩
  rw [Limits.IsZero.iff_id_eq_zero]
  exact isNonneg.hom_ext (hom_ext fun i => i.elim)

/-- The identity of the unit line is not the zero morphism. -/
theorem id_tensorUnit_ne_zero : 𝟙 (𝟙_ isNonneg.FullSubcategory) ≠ 0 := fun h =>
  one_ne_zero (congrArg (fun t : 𝟙_ isNonneg.FullSubcategory ⟶ 𝟙_ _ =>
    mat t.hom PUnit.unit PUnit.unit) h)

/-- The object of the one-object bicategory of non-negatively graded vector spaces is not a zero
object. -/
theorem not_isZeroObject : ¬IsZeroObject (MonoidalSingleObj.star isNonneg.FullSubcategory) :=
  fun h => id_tensorUnit_ne_zero (h.hom_ext (𝟙 (𝟙 _)) 0)

/-- The line in degree one, as a 1-morphism from the object to itself. -/
def shift : MonoidalSingleObj.star isNonneg.FullSubcategory ⟶
    MonoidalSingleObj.star isNonneg.FullSubcategory :=
  (⟨single ℚ 1 (Multiplicative.ofAdd 1), fun _ => zero_le_one⟩ : isNonneg.FullSubcategory)

/-- Composition with the line in degree one is fully faithful: raising all degrees by one changes
no space of degree-preserving linear maps. -/
theorem isFullyFaithful_shift : IsFullyFaithful shift := by
  let L : isNonneg.FullSubcategory := shift
  have key : ∀ (X Y : isNonneg.FullSubcategory) (f : X ⟶ Y) (i : Obj.ι X.obj) (j : Obj.ι Y.obj),
      mat (f ▷ L).hom (i, PUnit.unit) (j, PUnit.unit) = mat f.hom i j := fun _ _ f i j =>
    (mat_whiskerRight f.hom L.obj (i, PUnit.unit) (j, PUnit.unit)).trans (if_pos rfl)
  intro a
  refine ⟨⟨fun {g h} θ => ?_⟩, ⟨fun {g h} η θ e => isNonneg.hom_ext (hom_ext fun i j => ?_)⟩⟩
  · let X : isNonneg.FullSubcategory := g
    let Y : isNonneg.FullSubcategory := h
    let t : X ⊗ L ⟶ Y ⊗ L := θ
    have ht : PreservesDeg (Obj.deg X.obj) (Obj.deg Y.obj)
        (Matrix.of fun i j => mat t.hom (i, PUnit.unit) (j, PUnit.unit)) := fun _ _ hij =>
      mat_eq_zero t.hom fun e => hij (mul_right_cancel e)
    exact ⟨(isNonneg.homMk (ofMat _ ht) : X ⟶ Y),
      isNonneg.hom_ext (hom_ext fun i j => key X Y _ i.1 j.1)⟩
  · let X : isNonneg.FullSubcategory := g
    let Y : isNonneg.FullSubcategory := h
    rw [← key X Y η i j, ← key X Y θ i j]
    exact congrArg (fun t : X ⊗ L ⟶ Y ⊗ L => mat t.hom (i, PUnit.unit) (j, PUnit.unit)) e

/-- The line in degree one is not an equivalence: its tensor product with a non-negatively graded
vector space vanishes in degree zero. -/
theorem not_isEquivalence_shift : ¬IsEquivalence shift := by
  rintro ⟨g, ⟨η⟩, -⟩
  have h0 : η.hom = 0 := isNonneg.hom_ext (hom_ext fun i j => by
    refine mat_eq_zero _ fun e => ?_
    have h1 : (0 : ℤ) = 1 + (Obj.deg (ObjectProperty.FullSubcategory.obj g) j.2).toAdd :=
      congrArg Multiplicative.toAdd e
    have h2 := ObjectProperty.FullSubcategory.property g j.2
    omega)
  have h3 := η.hom_inv_id
  rw [h0, Limits.zero_comp] at h3
  exact id_tensorUnit_ne_zero h3.symm

end CategoryTheory.NonnegGraded
