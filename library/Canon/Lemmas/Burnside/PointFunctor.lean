/-
The constant diagram of a one-point set in the Burnside category.
-/
import Canon.Burnside.Bicategory
import Canon.Lemmas.Bicategory.PosetLax
import Canon.Lemmas.Burnside.CubeOrder

/-!
# The constant diagram of a one-point set

On a partial order, and in particular on the cube category, there is the diagram in the
Burnside category that has a set with one element at every object and the identity
correspondence, which has one element, on every morphism.

## Main definitions

* `Burnside.onePoint`: a set with one element, as an object of the Burnside category.
* `Burnside.pointFunctor P`: the constant diagram on the partial order `P`.
* `Burnside.cubePointFunctor n`: the constant diagram on the cube category `2^n`.
-/

universe u u'

open CategoryTheory Bicategory

namespace Burnside

/-- A set with one element, as an object of the Burnside category. -/
def onePoint : FiniteSet.{u} :=
  ⟨PUnit.{u + 1}, inferInstance⟩

variable (P : Type u') [PartialOrder P]

/-- The data of the constant diagram of a one-point set on a partial order: the set with one
element at every object and the identity correspondence on every strict inequality. -/
def pointData : PosetLax.Data P FiniteSet.{u} where
  obj _ := onePoint
  map _ := 𝟙 onePoint
  mapComp _ _ := (λ_ (𝟙 onePoint)).hom
  assoc _ _ _ := PosetLax.leftUnitor_whisker_comp (λ_ (𝟙 onePoint)).hom

/-- The constant diagram of a one-point set on a partial order, a strictly unitary lax
2-functor to the Burnside category. -/
noncomputable def pointFunctor : StrictlyUnitaryLaxFunctor (LocallyDiscrete P) FiniteSet.{u} :=
  (pointData P).toFunctor

variable {P}

/-- The constant diagram has the set with one element at every object. -/
theorem pointFunctor_obj (a : LocallyDiscrete P) : (pointFunctor.{u} P).obj a = onePoint :=
  rfl

/-- The constant diagram sends every morphism to the identity correspondence. -/
theorem pointFunctor_map {a b : LocallyDiscrete P} (g : a ⟶ b) :
    (pointFunctor.{u} P).map g = (𝟙 onePoint : onePoint ⟶ onePoint) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  by_cases h : a < b
  · exact (pointData P).toFunctor_map_of_lt g h
  · have hab : a = b := eq_of_le_of_not_lt (leOfHom g.as) h
    subst hab
    have hg : g = 𝟙 _ := Discrete.ext (Subsingleton.elim _ _)
    rw [hg]
    exact (pointFunctor P).map_id _

attribute [local instance] Cube.homOrder in
/-- The constant diagram of a one-point set on the cube category `2^n`. -/
noncomputable def cubePointFunctor (n : ℕ) :
    StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u} :=
  pointFunctor (Cube n)

/-- The constant diagram on the cube has the set with one element at every vertex. -/
theorem cubePointFunctor_obj {n : ℕ} (a : LocallyDiscrete (Cube n)) :
    (cubePointFunctor.{u} n).obj a = onePoint :=
  rfl

attribute [local instance] Cube.homOrder in
/-- The constant diagram on the cube sends every morphism to the identity correspondence. -/
theorem cubePointFunctor_map {n : ℕ} {a b : LocallyDiscrete (Cube n)} (g : a ⟶ b) :
    (cubePointFunctor.{u} n).map g = (𝟙 onePoint : onePoint ⟶ onePoint) :=
  pointFunctor_map g

end Burnside
