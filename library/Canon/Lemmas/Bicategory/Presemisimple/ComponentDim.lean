/-
The dimension of a component of a bicategory.
-/
import Canon.CategoryTheory.Bicategory.Linear.Presemisimple

/-!
# The dimension of a component

The dimension of a component of simple objects of a bicategory is the common dimension of the
categories of endomorphisms of its simple objects.

## Main results

* `CategoryTheory.Bicategory.componentDim_eq`: the dimension of a component is `d` when the
  category of endomorphisms of every simple object of the component has dimension `d`.
* `CategoryTheory.Bicategory.componentDim_eq_zero`: it is `0` when two simple objects of the
  component have categories of endomorphisms of different dimensions.
-/

namespace CategoryTheory.Bicategory

universe w v u

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]
  (k : Type*) [Field k] [∀ a b : C, Linear k (a ⟶ b)]

/-- The dimension of a component is `d` when the category of endomorphisms of every simple
object of the component has dimension `d`. -/
theorem componentDim_eq {c : SimpleComponents C} {d : k}
    (h : ∀ X : {X : C // IsSimple X}, Quot.mk _ X = c → homDim k X.1 X.1 = d) :
    componentDim k c = d := by
  have hex : ∃ d : k, ∀ X : {X : C // IsSimple X}, Quot.mk _ X = c → homDim k X.1 X.1 = d :=
    ⟨d, h⟩
  rw [componentDim, dif_pos hex]
  obtain ⟨X, rfl⟩ := Quot.exists_rep c
  exact (hex.choose_spec X rfl).symm.trans (h X rfl)

/-- The dimension of a component is `0` when two simple objects of the component have categories
of endomorphisms of different dimensions. -/
theorem componentDim_eq_zero {c : SimpleComponents C} (X Y : {X : C // IsSimple X})
    (hX : Quot.mk _ X = c) (hY : Quot.mk _ Y = c) (hne : homDim k X.1 X.1 ≠ homDim k Y.1 Y.1) :
    componentDim k c = 0 := by
  rw [componentDim, dif_neg]
  rintro ⟨d, hd⟩
  exact hne ((hd X hX).trans (hd Y hY).symm)

end CategoryTheory.Bicategory
