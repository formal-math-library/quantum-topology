import Canon.Lemmas.DrinfeldCenter.LeftDual

/-!
# Invertibility of bent half-braidings

The half-braiding of a dual object of the centre of a rigid monoidal category is obtained by
bending the half-braiding of the object, or its inverse, along the pairing.  The bent morphisms
are isomorphisms, and the isomorphisms whose inverses are the half-braiding bent to the left are
again natural and multiplicative.

* `CategoryTheory.HalfBraiding.isIso_rotate_inv`: the inverse of a half-braiding on `X` at an
  object with a left dual, bent along a pairing of `X` with `X'`, is an isomorphism.
* `CategoryTheory.HalfBraiding.isIso_rotateLeft`: a half-braiding on `X` at an object with a
  right dual, bent along a pairing of `X'` with `X`, is an isomorphism.
* `CategoryTheory.HalfBraiding.hom_naturality_of_inv_eq_rotateLeft`,
  `CategoryTheory.HalfBraiding.hom_monoidal_of_inv_eq_rotateLeft`: isomorphisms
  `X' ⊗ U ≅ U ⊗ X'` whose inverses are the half-braiding of `X` bent to the left are natural
  and multiplicative in `U`.
-/

open CategoryTheory MonoidalCategory ExactPairing

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace HalfBraiding

/-- The inverse of a half-braiding on `X` at an object `U` with a left dual, bent along a
pairing of `X` with `X'`, is an isomorphism: its inverse is the bent inverse half-braiding at
the left dual of `U`, bent along the pairing of that dual with `U`. -/
theorem isIso_rotate_inv {X : C} (b : HalfBraiding X) (X' : C) [ExactPairing X X'] (U : C)
    [HasLeftDual U] : IsIso (rotate X X' (b.β U).inv) :=
  ⟨⟨rotate (ᘁU) U (rotate X X' (b.β (ᘁU)).inv),
    lax_hom_inv_id (fun V => rotate X X' (b.β V).inv) (fun f => b.rotate_inv_naturality X' f)
      (b.rotate_inv_monoidal X') (b.rotate_inv_unit X') (ᘁU) U,
    lax_inv_hom_id (fun V => rotate X X' (b.β V).inv) (fun f => b.rotate_inv_naturality X' f)
      (b.rotate_inv_monoidal X') (b.rotate_inv_unit X') (ᘁU) U⟩⟩

/-- A half-braiding on `X` at an object `U` with a right dual, bent to the left along a pairing
of `X'` with `X`, is an isomorphism: its inverse is the bent half-braiding at the right dual of
`U`, bent along the pairing of `U` with that dual.  The bent morphism is written out, with the
coherence isomorphisms left implicit. -/
theorem isIso_rotateLeft {X : C} (b : HalfBraiding X) (X' : C) [ExactPairing X' X] (U : C)
    [HasRightDual U] :
    IsIso (𝟙 _ ⊗≫ η_ X' X ▷ (U ⊗ X') ⊗≫ X' ◁ (b.β U).hom ▷ X' ⊗≫
      (X' ⊗ U) ◁ ε_ X' X ⊗≫ 𝟙 _ : U ⊗ X' ⟶ X' ⊗ U) := by
  rw [← rotateLeft_eq]
  exact ⟨⟨rotateLeft Uᘁ U (rotateLeft X X' (b.β Uᘁ).hom),
    oplax_hom_inv_id (fun V => rotateLeft X X' (b.β V).hom)
      (fun f => b.rotateLeft_naturality X' f) (b.rotateLeft_monoidal X') (b.rotateLeft_unit X')
      U Uᘁ,
    oplax_inv_hom_id (fun V => rotateLeft X X' (b.β V).hom)
      (fun f => b.rotateLeft_naturality X' f) (b.rotateLeft_monoidal X') (b.rotateLeft_unit X')
      U Uᘁ⟩⟩

/-- Isomorphisms `X' ⊗ U ≅ U ⊗ X'` and `X' ⊗ V ≅ V ⊗ X'` whose inverses are a half-braiding on
`X`, at `U` and at `V`, bent to the left along a pairing of `X'` with `X`, commute with every
morphism `U ⟶ V`. -/
theorem hom_naturality_of_inv_eq_rotateLeft {X : C} (b : HalfBraiding X) (X' : C)
    [ExactPairing X' X] {U V : C} (eU : X' ⊗ U ≅ U ⊗ X') (eV : X' ⊗ V ≅ V ⊗ X')
    (hU : eU.inv = rotateLeft X X' (b.β U).hom) (hV : eV.inv = rotateLeft X X' (b.β V).hom)
    (f : U ⟶ V) : X' ◁ f ≫ eV.hom = eU.hom ≫ f ▷ X' := by
  rw [← cancel_epi eU.inv, Iso.inv_hom_id_assoc, ← cancel_mono eV.inv, Category.assoc,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, hU, hV]
  exact (b.rotateLeft_naturality X' f).symm

/-- Isomorphisms `X' ⊗ U ≅ U ⊗ X'` whose inverses are a half-braiding on `X` bent to the left
along a pairing of `X'` with `X` are multiplicative: the one at `U ⊗ V` is the composite of
those at `U` and at `V`. -/
theorem hom_monoidal_of_inv_eq_rotateLeft {X : C} (b : HalfBraiding X) (X' : C)
    [ExactPairing X' X] {U V : C} (eU : X' ⊗ U ≅ U ⊗ X') (eV : X' ⊗ V ≅ V ⊗ X')
    (eUV : X' ⊗ (U ⊗ V) ≅ (U ⊗ V) ⊗ X') (hU : eU.inv = rotateLeft X X' (b.β U).hom)
    (hV : eV.inv = rotateLeft X X' (b.β V).hom)
    (hUV : eUV.inv = rotateLeft X X' (b.β (U ⊗ V)).hom) :
    eUV.hom =
      (α_ X' U V).inv ≫ eU.hom ▷ V ≫ (α_ U X' V).hom ≫ U ◁ eV.hom ≫ (α_ U V X').inv := by
  rw [← cancel_epi eUV.inv, Iso.inv_hom_id, hUV, b.rotateLeft_monoidal X' U V, ← hU, ← hV]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_id, Iso.hom_inv_id]

end HalfBraiding

end CategoryTheory
