import Canon.CategoryTheory.Monoidal.Center

namespace CenterAgreement

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The printed conditions on a family `γ_X : X ⊗ Z ≅ Z ⊗ X`: it is natural in `X`, and the
diagram (7.41) commutes, i.e. `γ_{X ⊗ Y}` is the composite
`(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z) ≅ X ⊗ (Z ⊗ Y) ≅ (X ⊗ Z) ⊗ Y ≅ (Z ⊗ X) ⊗ Y ≅ Z ⊗ (X ⊗ Y)` of the
associativity constraints, `id_X ⊗ γ_Y` and `γ_X ⊗ id_Y`.

See more: Etingof, Gelaki, Nikshych, Ostrik, Tensor categories, Definition 7.13.1, (7.40) and
(7.41), p. 162 (pdf p. 179).
Catalogue: qt-def-drinfeld-center. -/
def IsPrintedHalfBraiding (Z : C) (γ : ∀ X : C, X ⊗ Z ≅ Z ⊗ X) : Prop :=
  (∀ {X X' : C} (g : X ⟶ X'), g ▷ Z ≫ (γ X').hom = (γ X).hom ≫ Z ◁ g) ∧
    ∀ X Y : C, (γ (X ⊗ Y)).hom =
      (α_ X Y Z).hom ≫ X ◁ (γ Y).hom ≫ (α_ X Z Y).inv ≫ (γ X).hom ▷ Y ≫ (α_ Z X Y).hom

/-- A half-braiding of Mathlib on `Z`, with `β U : Z ⊗ U ≅ U ⊗ Z`, is the same thing as a family
`γ_X : X ⊗ Z ≅ Z ⊗ X` meeting the printed conditions (naturality and the diagram (7.41)); the
bijection inverts each isomorphism, `γ_X = (β X)⁻¹`.

See more: Etingof, Gelaki, Nikshych, Ostrik, Tensor categories, Definition 7.13.1, (7.40) and
(7.41), p. 162 (pdf p. 179).
Catalogue: qt-def-drinfeld-center. -/
def halfBraidingEquiv (Z : C) :
    HalfBraiding Z ≃ {γ : ∀ X : C, X ⊗ Z ≅ Z ⊗ X // IsPrintedHalfBraiding Z γ} where
  toFun b := ⟨fun X => (b.β X).symm, by
    refine ⟨fun {X X'} g => ?_, fun X Y => ?_⟩
    · rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact (b.naturality g).symm
    · rw [Iso.symm_hom, ← Category.comp_id (b.β (X ⊗ Y)).inv, Iso.inv_comp_eq, b.monoidal]
      simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
        hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc, Iso.inv_hom_id]⟩
  invFun γ :=
    { β := fun U => (γ.1 U).symm
      monoidal := fun U U' => by
        rw [Iso.symm_hom, ← Category.comp_id (γ.1 (U ⊗ U')).inv, Iso.inv_comp_eq, γ.2.2]
        simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
          hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
      naturality := fun {U U'} g => by
        rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, γ.2.1 g,
          Iso.inv_hom_id_assoc] }
  left_inv b := by
    cases b
    simp only [Iso.symm_symm_eq]
  right_inv γ := by
    simp only [Iso.symm_symm_eq]

/-- Under `halfBraidingEquiv`, the printed `γ_X` of a half-braiding `b` is the inverse of
Mathlib's `b.β X`.

See more: Etingof, Gelaki, Nikshych, Ostrik, Tensor categories, Definition 7.13.1, (7.40),
p. 162 (pdf p. 179).
Catalogue: qt-def-drinfeld-center. -/
@[simp]
theorem halfBraidingEquiv_apply_hom {Z : C} (b : HalfBraiding Z) (X : C) :
    ((halfBraidingEquiv Z b).1 X).hom = (b.β X).inv :=
  rfl

/-- The objects of Mathlib's `Center C` are exactly the printed objects of `Z(C)`: pairs `(Z, γ)`
of an object `Z` and a family `γ_X : X ⊗ Z ≅ Z ⊗ X` meeting naturality and (7.41).

See more: Etingof, Gelaki, Nikshych, Ostrik, Tensor categories, Definition 7.13.1, p. 162
(pdf p. 179).
Catalogue: qt-def-drinfeld-center. -/
def centerEquiv :
    Center C ≃ Σ Z : C, {γ : ∀ X : C, X ⊗ Z ≅ Z ⊗ X // IsPrintedHalfBraiding Z γ} :=
  Equiv.sigmaCongrRight halfBraidingEquiv

/-- Mathlib's condition on a morphism of `Center C`, `(f ▷ U) ≫ β' U = β U ≫ (U ◁ f)`, is the
printed condition `(f ⊗ id_X) ∘ γ_X = γ'_X ∘ (id_X ⊗ f)` for `γ_X = (β X)⁻¹`.

See more: Etingof, Gelaki, Nikshych, Ostrik, Tensor categories, Definition 7.13.1, p. 162
(pdf p. 179).
Catalogue: qt-def-drinfeld-center. -/
theorem hom_comm_iff (A B : Center C) (f : A.1 ⟶ B.1) :
    (∀ U : C, f ▷ U ≫ (B.2.β U).hom = (A.2.β U).hom ≫ U ◁ f) ↔
      ∀ X : C, (A.2.β X).inv ≫ f ▷ X = X ◁ f ≫ (B.2.β X).inv := by
  refine forall_congr' fun X => ?_
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]

/-- The morphisms `A ⟶ B` of Mathlib's `Center C` are exactly the printed morphisms: the
morphisms `f : A.1 ⟶ B.1` of `C` with `(f ⊗ id_X) ∘ γ_X = γ'_X ∘ (id_X ⊗ f)` for all `X`, where
`γ_X = (A.2.β X)⁻¹` and `γ'_X = (B.2.β X)⁻¹`; the bijection takes the underlying morphism.

See more: Etingof, Gelaki, Nikshych, Ostrik, Tensor categories, Definition 7.13.1, p. 162
(pdf p. 179).
Catalogue: qt-def-drinfeld-center. -/
def homEquiv (A B : Center C) :
    (A ⟶ B) ≃ {f : A.1 ⟶ B.1 // ∀ X : C, (A.2.β X).inv ≫ f ▷ X = X ◁ f ≫ (B.2.β X).inv} where
  toFun g := ⟨g.f, (hom_comm_iff A B g.f).1 g.comm⟩
  invFun f := ⟨f.1, (hom_comm_iff A B f.1).2 f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- In Mathlib's `Center C`, identities and composition are those of `C` on underlying
morphisms; a morphism is determined by its underlying morphism; and the printed condition on
morphisms, `(f ⊗ id_X) ∘ γ_X = γ'_X ∘ (id_X ⊗ f)` with `γ_X = (β X)⁻¹`, holds for identities and
is closed under composition, so that morphisms of `Center C` compose as the printed
ones do.

See more: Etingof, Gelaki, Nikshych, Ostrik, Tensor categories, Definition 7.13.1, p. 162
(pdf p. 179).
Catalogue: qt-def-drinfeld-center. -/
theorem instCategory_agreement :
    (∀ A : Center C, (𝟙 A : A ⟶ A).f = 𝟙 A.1) ∧
    (∀ {A B D : Center C} (f : A ⟶ B) (g : B ⟶ D), (f ≫ g).f = f.f ≫ g.f) ∧
    (∀ {A B : Center C} (f g : A ⟶ B), f.f = g.f → f = g) ∧
    (∀ A : Center C, ∀ X : C, (A.2.β X).inv ≫ 𝟙 A.1 ▷ X = X ◁ 𝟙 A.1 ≫ (A.2.β X).inv) ∧
    ∀ {A B D : Center C} (f : A.1 ⟶ B.1) (g : B.1 ⟶ D.1),
      (∀ X : C, (A.2.β X).inv ≫ f ▷ X = X ◁ f ≫ (B.2.β X).inv) →
      (∀ X : C, (B.2.β X).inv ≫ g ▷ X = X ◁ g ≫ (D.2.β X).inv) →
      ∀ X : C, (A.2.β X).inv ≫ (f ≫ g) ▷ X = X ◁ (f ≫ g) ≫ (D.2.β X).inv := by
  refine ⟨fun A => rfl, fun f g => rfl, fun f g h => Center.ext f g h, fun A => ?_,
    fun {A B D} f g hf hg => ?_⟩
  · exact (homEquiv A A (𝟙 A)).2
  · exact (homEquiv A D ((homEquiv A B).symm ⟨f, hf⟩ ≫ (homEquiv B D).symm ⟨g, hg⟩)).2

/-- A test on a named family: in a braided category the braidings `γ_X = β_{X,Z}` meet the
printed conditions, so that `(Z, β_{-,Z})` is a printed object of `Z(C)`; under
`halfBraidingEquiv` it is Mathlib's half-braiding `U ↦ (β_{U,Z})⁻¹`,
which need not be `Center.ofBraidedObj` (not proved here).

See more: Etingof, Gelaki, Nikshych, Ostrik, Tensor categories, Definition 7.13.1,
p. 162 (pdf p. 179).
Catalogue: qt-def-drinfeld-center. -/
theorem isPrintedHalfBraiding_braiding [BraidedCategory C] (Z : C) :
    IsPrintedHalfBraiding Z (fun X => β_ X Z) :=
  ⟨fun g => BraidedCategory.braiding_naturality_left g Z,
    fun X Y => BraidedCategory.braiding_tensor_left_hom X Y Z⟩

end CenterAgreement
