import Canon.CategoryTheory.Monoidal.Center.Unitary
import Mathlib.CategoryTheory.CodiscreteCategory

namespace HalfBraidingNonStrict

open CategoryTheory MonoidalCategory

/-- The codiscrete category on `ℕ` with the tensor product `a ⊗ b = a + b + 1` and unit `0`;
all structure morphisms are the unique morphisms.
See more: none printed.
Catalogue: qt-def-half-braiding. -/
instance monoidalCodiscrete : MonoidalCategory (Codiscrete ℕ) where
  tensorObj a b := ⟨a.as + b.as + 1⟩
  whiskerLeft _ _ _ _ := ⟨⟩
  whiskerRight _ _ := ⟨⟩
  tensorHom _ _ := ⟨⟩
  tensorUnit := ⟨0⟩
  associator _ _ _ := Codiscrete.iso _ _
  leftUnitor _ := Codiscrete.iso _ _
  rightUnitor _ := Codiscrete.iso _ _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The monoidal category `Type × Codiscrete ℕ`, with the product monoidal structure.
See more: none printed.
Catalogue: qt-def-half-braiding. -/
abbrev C : Type 1 := Type × Codiscrete ℕ

/-- The half-braiding of an object `X` of `C`: the symmetry of types in the first factor, the
unique morphism in the second.
See more: none printed.
Catalogue: qt-def-half-braiding. -/
def halfBraiding (X : C) : HalfBraiding X where
  β U := Iso.prod (β_ X.1 U.1) (Codiscrete.iso _ _)
  monoidal U U' := Prod.hom_ext ((Center.ofBraidedObj X.1).2.monoidal U.1 U'.1) rfl
  naturality f := Prod.hom_ext (BraidedCategory.braiding_naturality_right X.1 f.1) rfl

/-- The object `X = (Bool, 0)` of `C`.
See more: none printed.
Catalogue: qt-def-half-braiding. -/
abbrev X : C := (Bool, ⟨0⟩)

/-- The declaration holds at this instance: `(X, e_X)` with `e_X = halfBraiding X` is a
half-braiding, and its component at `X` is not the identity (it swaps `(true, false)`).
See more: none printed.
Catalogue: qt-def-half-braiding. -/
theorem halfBraiding_self_ne_id : ((halfBraiding X).β X).hom ≠ 𝟙 (X ⊗ X) := fun h => by
  have h' := congrArg (fun g : X ⊗ X ⟶ X ⊗ X => (g.1 ((true, false) : Bool ⊗ Bool)).1) h
  change (false : Bool) = true at h'
  exact Bool.false_ne_true h'

/-- The assumption of the source fails at this instance: `𝟙 ⊗ X ≠ X` in `C` (the second
components are `1` and `0`), while in a strict monoidal category `𝟙 ⊗ X = X`.
See more: none printed.
Catalogue: qt-def-half-braiding. -/
theorem tensorUnit_tensor_ne : 𝟙_ C ⊗ X ≠ X := fun h => by
  have h' := congrArg (fun Y : C => Y.2.as) h
  change 0 + 0 + 1 = 0 at h'
  omega

end HalfBraidingNonStrict
