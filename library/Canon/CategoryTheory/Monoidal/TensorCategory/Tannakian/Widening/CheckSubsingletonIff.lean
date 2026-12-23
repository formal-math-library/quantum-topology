import Canon.CategoryTheory.Monoidal.TensorCategory.Tannakian
import Mathlib.CategoryTheory.Limits.Indization.IndObject
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Preadditive.Basic

universe v u

namespace CategoryTheory

namespace IndObjectZero

open Opposite Limits ZeroObject

variable {C : Type u} [Category.{v} C]

/-- Over a preadditive category `C` with a zero object, an ind-object `P` of `C` (a presheaf that
is a filtered colimit of representables) has all its values `P(X)` subsingletons if and only if
it is isomorphic to the zero ind-object `Hom(-, 0)`. Every value of an ind-object is inhabited
(pull back an element of some `P(Y)` along the zero map `X → Y`), so having at most one element
is the same as having exactly one element; the nonzero clause of an algebra in `C` thus amounts
to `P` not having all its values subsingletons.
Catalogue: qt-def-algebra-in-c-ind-object-sense-section-9-10-convention. -/
theorem forall_subsingleton_iff [Preadditive C] [HasZeroObject C] {P : Cᵒᵖ ⥤ Type v}
    (hP : IsIndObject P) : (∀ X, Subsingleton (P.obj (op X))) ↔ Nonempty (P ≅ yoneda.obj 0) := by
  constructor
  · intro h
    have hne : ∀ X : C, Nonempty (P.obj (op X)) := by
      intro X
      have := hP.isFiltered
      obtain ⟨f⟩ := IsFiltered.nonempty (C := CostructuredArrow yoneda P)
      exact ⟨P.map (0 : X ⟶ f.left).op (yonedaEquiv f.hom)⟩
    refine ⟨NatIso.ofComponents (fun X => Equiv.toIso
      { toFun := fun _ => (0 : X.unop ⟶ 0)
        invFun := fun _ => (hne X.unop).some
        left_inv := fun a => @Subsingleton.elim _ (h X.unop) _ _
        right_inv := fun _ => (isZero_zero C).eq_of_tgt _ _ }) (fun _ => ?_)⟩
    ext
    exact (isZero_zero C).eq_of_tgt _ _
  · rintro ⟨e⟩ X
    exact ⟨fun a b => (e.app (op X)).toEquiv.injective ((isZero_zero C).eq_of_tgt _ _)⟩

end IndObjectZero

end CategoryTheory
