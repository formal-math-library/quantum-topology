/-
The manifolds and bordisms of tensor products in a monoidal bicategory of bordisms.
-/
import Canon.Lemmas.Bordism.CellLaws

/-!
# Tensor products in a monoidal bicategory of bordisms

In a structure `BordismB.MonoidalCells` the manifold of `a ⊗ b` is the disjoint union, the
manifold of the unit is empty and the bordism of `f ⊗ g` is the disjoint union, stated with
heterogeneous equalities for rewriting.

## Main results

* `BordismB.MonoidalCells.obj_tensor`, `BordismB.MonoidalCells.obj_unit`.
* `BordismB.MonoidalCells.hom_tensor`.
-/

open CategoryTheory Bicategory

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ}

namespace MonoidalCells

variable {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (h : MonoidalCells m M obj hom hom₂)

include h

/-- The manifold of a tensor product is the disjoint union of the two manifolds. -/
theorem obj_tensor (a b : M.carrier) :
    obj (M.monoidal.tensorObj a b) = (obj a).sum (obj b) :=
  h.obj_monoidal.1 a b

/-- The manifold of the unit object is empty. -/
theorem obj_unit : obj M.monoidal.tensorUnit.unit = ClosedOrientedManifold.empty m :=
  h.obj_monoidal.2

/-- The bordism of `f ⊗ g` is the disjoint union of the bordisms of `f` and of `g`, by the two
inclusions. -/
theorem hom_tensor {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b') :
    HEq (hom (M.monoidal.tensorHom f g)) ((hom f).sum (hom g)) ∧
      HEq (h.sumInl f g)
        (Sum.inl : (hom f).carrier → (hom f).carrier ⊕ (hom g).carrier) ∧
      HEq (h.sumInr f g)
        (Sum.inr : (hom g).carrier → (hom f).carrier ⊕ (hom g).carrier) :=
  ⟨(cast_heq _ _).symm.trans (heq_of_eq (h.hom_monoidal f g).1), (h.hom_monoidal f g).2⟩

end MonoidalCells

end BordismB
