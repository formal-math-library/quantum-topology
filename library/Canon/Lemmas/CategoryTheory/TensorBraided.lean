/-
The pointwise tensor product of two braided functors to a symmetric monoidal category.
-/
import Canon.Lemmas.TensorCat.ProdBraided

/-!
# The pointwise tensor product of braided functors

Let `D` be a symmetric monoidal category.  The pointwise tensor product `X ↦ F X ⊗ G X` of two
braided monoidal functors `F`, `G : C ⥤ D` is the composite of `Functor.prod' F G : C ⥤ D × D`
with the tensor product functor of `D`, which is monoidal: its tensor comparison is the
interchange `MonoidalCategory.tensorμ` of the two middle factors followed by the tensor product
of the comparisons of `F` and `G`.  It is again braided, because in a symmetric category the
interchange commutes with the braidings (`CategoryTheory.MonoidalCategory.tensorμ_braiding`,
the symmetric case of `TensorCat.tensorμ_comp_braiding_iff`).

The last two lemmas are the two equations which say that the right unitors form a monoidal
natural transformation from the pointwise tensor product of a monoidal functor with the constant
functor at the unit object to that functor.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]

/-- In a symmetric monoidal category the interchange of the middle factors commutes with the
braidings: exchanging `X₁` with `Y₁` and `X₂` with `Y₂` after the interchange is the interchange
after exchanging `X₁ ⊗ X₂` with `Y₁ ⊗ Y₂`. -/
@[reassoc]
theorem MonoidalCategory.tensorμ_braiding (X₁ X₂ Y₁ Y₂ : D) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) =
      (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ :=
  (TensorCat.tensorμ_comp_braiding_iff X₁ X₂ Y₁ Y₂).2
    (by rw [SymmetricCategory.symmetry, id_whiskerRight, MonoidalCategory.whiskerLeft_id])

/-- The pointwise tensor product of two braided functors to a symmetric monoidal category is
braided.  This is a definition, not an instance. -/
@[reducible]
def Functor.prod'TensorBraided (F G : C ⥤ D) [F.Braided] [G.Braided] :
    (Functor.prod' F G ⋙ tensor D).Braided where
  braided X Y := by
    simp only [Functor.comp_obj, Functor.prod'_obj, tensor_obj, Functor.LaxMonoidal.comp_μ,
      tensor_μ, tensor_map, Functor.comp_map, Functor.prod'_map, Category.assoc,
      Functor.prod'_μ_fst, Functor.prod'_μ_snd, tensorHom_comp_tensorHom,
      Functor.LaxBraided.braided]
    rw [← tensorHom_comp_tensorHom, tensorμ_braiding_assoc]

omit [SymmetricCategory D] in
/-- The unit comparison of the pointwise tensor product of a functor with the constant functor
at the unit object, followed by the right unitor, is the unit comparison `e` of the functor. -/
theorem MonoidalCategory.leftUnitor_inv_comp_tensorHom_id_comp_rightUnitor {A : D}
    (e : 𝟙_ D ⟶ A) : ((λ_ (𝟙_ D)).inv ≫ (e ⊗ₘ 𝟙 (𝟙_ D))) ≫ (ρ_ A).hom = e := by
  rw [tensorHom_id, Category.assoc, rightUnitor_naturality, ← unitors_equal,
    Iso.inv_hom_id_assoc]

/-- The tensor comparison of the pointwise tensor product of a functor with the constant
functor at the unit object, followed by the right unitor, is the tensor product of two right
unitors followed by the tensor comparison `u` of the functor. -/
theorem MonoidalCategory.tensorμ_comp_tensorHom_leftUnitor_comp_rightUnitor {A B E : D}
    (u : A ⊗ B ⟶ E) :
    (tensorμ A (𝟙_ D) B (𝟙_ D) ≫ (u ⊗ₘ (λ_ (𝟙_ D)).hom)) ≫ (ρ_ E).hom =
      ((ρ_ A).hom ⊗ₘ (ρ_ B).hom) ≫ u := by
  rw [rightUnitor_monoidal, tensorHom_def']
  simp only [Category.assoc]
  rw [rightUnitor_naturality]

end CategoryTheory
