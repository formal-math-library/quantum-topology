/-
A closed 2-cell without a value.
-/
import Canon.CategoryTheory.Bicategory.Linear.ClosedValue
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.DirectSum

/-!
# A closed 2-cell without a value

A homomorphism `Z` to the bicategory of finite semisimple linear categories has exactly one value at
each endomorphism of the identity 1-cell of an object `e` when `Z(e)` is the category of vector
spaces.  If `Z(e)` is the square of a nonzero category, the projection to one of the two factors has
none (`exists_forall_not_isClosedValue`).
-/

open CategoryTheory CategoryTheory.Limits Bicategory FinSemisimpleLinCat

universe w v u

namespace Checks.ClosedValue

variable {k : Type w} [Field k]

/-- For a category `C` with a nonzero object, the projection of `C × C` to its first factor is a
closed 2-cell without a value. -/
theorem exists_forall_not_isClosedValue [IsAlgClosed k] (C : FinSemisimpleLinCat.{w, v, u} k)
    (x : C) (hx : ¬ IsZero x) : ∃ η : 𝟙 (C.prod C) ⟶ 𝟙 (C.prod C), ∀ z : k,
      ¬ IsClosedValue (Pseudofunctor.id (FinSemisimpleLinCat.{w, v, u} k)) η z := by
  let η : 𝟭 (C.carrier × C.carrier) ⟶ 𝟭 (C.carrier × C.carrier) :=
    { app := fun p => ((𝟙 p.1, 0) : p ⟶ p)
      naturality := fun p q f => Prod.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)
        (comp_zero.trans zero_comp.symm) }
  refine ⟨η, fun z h => hx ?_⟩
  have hz : ((𝟙 x, 0) : (x, x) ⟶ (x, x)) = (z • 𝟙 x, z • 𝟙 x) := h (x, x)
  rw [IsZero.iff_id_eq_zero]
  exact (congrArg Prod.fst hz).trans (congrArg Prod.snd hz).symm

end Checks.ClosedValue
