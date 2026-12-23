import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.CategoryTheory.Bicategory.Linear.LocallyAdditive
import Canon.CategoryTheory.Bicategory.Linear.LocallySemisimple
import Canon.Lemmas.Bicategory.Presemisimple.LocallyPointed
import Canon.Lemmas.Bicategory.Presemisimple.PointedLineHom
import Canon.Lemmas.Bicategory.Presemisimple.ThinZero
import Canon.Lemmas.Bicategory.Presemisimple.VectDeloop
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjLinear
import Canon.Lemmas.TensorCat.VecG.SemisimpleCategory

/-!
# Tests for locally semisimple 2-categories

`CategoryTheory.Bicategory.LocallySemisimple k B` says that every category of 1-morphisms of
the linear 2-category `B` is a semisimple category.

* A locally semisimple 2-category is locally additive: its categories of 1-morphisms have zero
  objects and direct sums.  In it every 1-morphism is a finite direct sum of simple 1-morphisms,
  and composites of nonzero 2-morphisms between simple 1-morphisms are nonzero.
* The notion agrees with the older `CategoryTheory.Bicategory.IsLocallySemisimple`.
* The 2-category with one object whose 1-morphisms are the finite-dimensional vector spaces
  over a field, composed by the tensor product, is locally semisimple; so is the linear
  2-category with one object, one 1-morphism and one 2-morphism.
* Graded vector spaces give a locally semisimple 2-category with infinitely many simple
  1-morphisms.
* The 2-category with two objects and only identity 1-morphisms and 2-morphisms is not locally
  semisimple: there is no 1-morphism, so no zero 1-morphism, between the two objects.
* The pointed line model is not locally semisimple: the identity 1-morphism of an object has no
  direct sum with itself.
-/

namespace CategoryTheory.Bicategory

open Limits

universe w w' v u

section General

variable {k : Type w} [Field k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

/-! ### First properties -/

/-- A locally semisimple 2-category is locally additive: each of its categories of 1-morphisms
has a zero object and a direct sum of any two objects. -/
theorem locallyAdditive_of_locallySemisimple (h : LocallySemisimple k B) : LocallyAdditive k B :=
  { ‹LocallyLinear k B› with
    hasZeroObject_hom := h.locallyPointed.hasZeroObject
    hasBinaryBiproducts_hom := fun a b =>
      have := (h a b).toHasFiniteBiproducts
      hasBinaryBiproducts_of_finite_biproducts _ }

/-- In a locally semisimple 2-category every 1-morphism is a direct sum of finitely many simple
1-morphisms. -/
theorem isSemisimpleObject_of_locallySemisimple (h : LocallySemisimple k B) {a b : B}
    (f : a ⟶ b) : IsSemisimpleObject f :=
  (h a b).isSemisimpleObject f

/-- In a locally semisimple 2-category the composite of two nonzero 2-morphisms between simple
1-morphisms is nonzero. -/
theorem comp_ne_zero_of_locallySemisimple (h : LocallySemisimple k B) {a b : B}
    {f g l : a ⟶ b} [Simple f] [Simple g] [Simple l] {η : f ⟶ g} {θ : g ⟶ l} (hη : η ≠ 0)
    (hθ : θ ≠ 0) : η ≫ θ ≠ 0 :=
  have := (h a b).toIsPresemisimple
  IsPresemisimple.comp_ne_zero hη hθ

/-- In a locally semisimple 2-category every idempotent 2-endomorphism of a 1-morphism splits. -/
theorem isIdempotentComplete_of_locallySemisimple (h : LocallySemisimple k B) (a b : B) :
    IsIdempotentComplete (a ⟶ b) :=
  (h a b).toIsIdempotentComplete

/-- The notion agrees with the older `IsLocallySemisimple`, which adds to the semisimplicity of
the categories of 1-morphisms the additivity of the two whiskerings. -/
theorem locallySemisimple_iff_isLocallySemisimple :
    LocallySemisimple k B ↔ IsLocallySemisimple B :=
  ⟨fun h =>
    { homBiproducts := fun a b => (h a b).toHasFiniteBiproducts
      whiskerLeft_add := LocallyLinear.whiskerLeft_add (k := k)
      add_whiskerRight := LocallyLinear.add_whiskerRight (k := k)
      isSemisimpleCategory := h },
    fun h => h.isSemisimpleCategory⟩

end General

section Vect

/-! ### The 2-category of finite-dimensional vector spaces -/

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom
  DeloopVect.locallyLinear

/-- The 2-category with one object whose 1-morphisms are the finite-dimensional vector spaces
over a field `K`, composed by the tensor product, is locally semisimple. -/
theorem locallySemisimple_deloopVect (K : Type u) [Field K] :
    LocallySemisimple K (MonoidalSingleObj (FGModuleCat.{u} K)) :=
  DeloopVect.isSemisimpleCategory_hom K

/-- The 2-category with one object whose 1-morphisms are the finite-dimensional rational vector
spaces is locally semisimple. -/
theorem locallySemisimple_deloopVect_rat :
    LocallySemisimple ℚ (MonoidalSingleObj (FGModuleCat.{0} ℚ)) :=
  locallySemisimple_deloopVect ℚ

end Vect

section Graded

/-! ### The 2-category of graded vector spaces -/

open TensorCat

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- A locally semisimple 2-category may have infinitely many simple 1-morphisms, no two of them
isomorphic: the 2-category with one object whose 1-morphisms are the finite-dimensional rational
vector spaces graded by the integers has one for each integer. -/
theorem locallySemisimple_deloopGraded :
    @LocallySemisimple ℚ _ (MonoidalSingleObj
        (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative ℤ) ℚˣ))) _ _ _
        (MonoidalSingleObj.locallyLinear ℚ _ VecG.finite_hom) ∧
      ∀ a b : MonoidalSingleObj
          (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative ℤ) ℚˣ)),
        Infinite {f : Quotient (isIsomorphicSetoid (a ⟶ b)) // Simple f.out} :=
  ⟨fun _ _ => VecG.isSemisimpleCategory _, fun _ _ => not_finite_iff_infinite.1 fun h =>
    not_finite_iff_infinite.2 (inferInstanceAs (Infinite ℤ))
      ((VecG.finite_simpleClasses_iff _).1 h)⟩

end Graded

section Terminal

/-! ### The linear 2-category with one object, one 1-morphism and one 2-morphism -/

attribute [local instance] LocallyDiscrete.preadditiveHom LocallyDiscrete.linearHom
  LocallyDiscrete.locallyLinear

/-- The linear 2-category with one object, one 1-morphism and one 2-morphism is locally
semisimple: its category of 1-morphisms consists of one zero object. -/
theorem locallySemisimple_terminal :
    LocallySemisimple ℚ (LocallyDiscrete (Discrete PUnit.{1})) :=
  fun a b => LocallyDiscrete.isSemisimpleCategory_hom a b
    ⟨⟨eqToHom (Subsingleton.elim _ _)⟩⟩

end Terminal

section TwoObjects

/-! ### The linear 2-category with two objects and only identities -/

attribute [local instance] LocallyDiscrete.preadditiveHomBool LocallyDiscrete.linearHomBool
  LocallyDiscrete.locallyLinear_bool

/-- The linear 2-category with two objects and only identity 1-morphisms and 2-morphisms is not
locally semisimple: the category of 1-morphisms between the two objects is empty, so it has no
zero object. -/
theorem not_locallySemisimple_locallyDiscrete_bool :
    ¬LocallySemisimple ℚ (LocallyDiscrete (Discrete Bool)) := fun h =>
  LocallyDiscrete.isEmpty_hom_bool.false (h ⟨⟨false⟩⟩ ⟨⟨true⟩⟩).nonempty.some

end TwoObjects

section PointedLine

/-! ### The pointed line model -/

open Canon.PointedLineModel

attribute [local instance] Canon.PointedLineModel.locallyLinear

/-- The pointed line model on the two-element chain is not locally semisimple: in the category
of 1-endomorphisms of an object, the identity 1-morphism has no direct sum with itself. -/
theorem not_locallySemisimple_pointedLineModel : ¬LocallySemisimple ℚ (Pt ℚ Bool) := fun h =>
  not_isSemisimpleCategory_hom ⟨false⟩ (h ⟨false⟩ ⟨false⟩)

end PointedLine

end CategoryTheory.Bicategory
