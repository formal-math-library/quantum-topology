/-
Coherent presentations of products of monoidal categories under the exchange of the factors.
-/
import Canon.BraidedDualizability.Product
import Canon.Lemmas.TensorCat.Dual.ProductSwap

/-!
# Exchanging the factors in coherent presentations of products

If `T₁₂`, `T₂₃`, `T` and `T'` bracket one product of three factors in the two ways, then the
same functors with their arguments exchanged bracket the product of the three factors in the
reverse order (`BraidedDualizability.isAssociatedProduct_swap`), and a left unit constraint
becomes a right one and conversely (`BraidedDualizability.isRightUnitProduct_swap`,
`BraidedDualizability.isLeftUnitProduct_swap`).
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v u

attribute [local instance] TensorCat.monoidalProdSwap

variable {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E]

/-- The unit of a monoidal functor of two variables with the variables exchanged is its own. -/
theorem swap_comp_ε (T : C × D ⥤ E) [T.Monoidal] :
    ε (CategoryTheory.Prod.swap D C ⋙ T) = ε T :=
  (congrArg (fun t => ε T ≫ t) (T.map_id _)).trans (Category.comp_id _)

/-- The tensorator of a monoidal functor of two variables with the variables exchanged is its
own. -/
theorem swap_comp_μ (T : C × D ⥤ E) [T.Monoidal] (c c' : C) (d d' : D) :
    μ (CategoryTheory.Prod.swap D C ⋙ T) (d, c) (d', c') = μ T (c, d) (c', d') :=
  (congrArg (fun t => μ T (c, d) (c', d') ≫ t) (T.map_id _)).trans (Category.comp_id _)

section Associated

variable {C₁ C₂ C₃ E₁₂ E₂₃ W : Type u} [Category.{v} C₁] [Category.{v} C₂] [Category.{v} C₃]
  [Category.{v} E₁₂] [Category.{v} E₂₃] [Category.{v} W] [MonoidalCategory C₁]
  [MonoidalCategory C₂] [MonoidalCategory C₃] [MonoidalCategory E₁₂] [MonoidalCategory E₂₃]
  [MonoidalCategory W]

/-- The associativity constraint is compatible with the exchange of factors. -/
theorem isAssociatedProduct_swap {T₁₂ : C₁ × C₂ ⥤ E₁₂} {T₂₃ : C₂ × C₃ ⥤ E₂₃}
    {T : C₁ × E₂₃ ⥤ W} {T' : E₁₂ × C₃ ⥤ W} [T₁₂.Monoidal] [T₂₃.Monoidal] [T.Monoidal]
    [T'.Monoidal] (h : IsAssociatedProduct T₁₂ T₂₃ T T') :
    IsAssociatedProduct (CategoryTheory.Prod.swap C₃ C₂ ⋙ T₂₃)
      (CategoryTheory.Prod.swap C₂ C₁ ⋙ T₁₂) (CategoryTheory.Prod.swap C₃ E₁₂ ⋙ T')
      (CategoryTheory.Prod.swap E₂₃ C₁ ⋙ T) := by
  obtain ⟨φ, hφ, hμ, hε⟩ := h
  refine ⟨fun c₃ c₂ c₁ => (φ c₁ c₂ c₃).symm, fun {c₃ c₃' c₂ c₂' c₁ c₁'} f₃ f₂ f₁ => ?_,
    fun c₃ c₃' c₂ c₂' c₁ c₁' => ?_, ?_⟩
  · exact (Iso.comp_inv_eq _).2 (((congrArg (fun t => (φ c₁ c₂ c₃).inv ≫ t) (hφ f₁ f₂ f₃)).trans
      (Iso.inv_hom_id_assoc _ _)).symm.trans (Category.assoc _ _ _).symm)
  · have e₁ := swap_comp_μ T' (T₁₂.obj (c₁, c₂)) (T₁₂.obj (c₁', c₂')) c₃ c₃'
    have e₂ := swap_comp_μ T₁₂ c₁ c₁' c₂ c₂'
    have e₃ := swap_comp_μ T c₁ c₁' (T₂₃.obj (c₂, c₃)) (T₂₃.obj (c₂', c₃'))
    have e₄ := swap_comp_μ T₂₃ c₂ c₂' c₃ c₃'
    have key : ∀ {X X' Y Z Y' Z' : W} {i : X ≅ X'} {a : X ⟶ Y} {b : Y ⟶ Z}
        {a' : X' ⟶ Y'} {b' : Y' ⟶ Z'} {j : Z ≅ Z'}, a ≫ b ≫ j.hom = i.hom ≫ a' ≫ b' →
        a' ≫ b' ≫ j.inv = i.inv ≫ a ≫ b := fun {_ _ _ _ _ _ i _ _ _ _ j} h => by
      rw [Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
    refine Eq.trans ?_ ((key (i := tensorIso (φ c₁ c₂ c₃) (φ c₁' c₂' c₃'))
      (j := φ (c₁ ⊗ c₁') (c₂ ⊗ c₂') (c₃ ⊗ c₃')) (hμ c₁ c₁' c₂ c₂' c₃ c₃')).trans ?_)
    · exact congrArg₂ (fun a b => a ≫ T'.map b ≫ _) e₁
        (congrArg (fun b => Prod.mkHom b (𝟙 (c₃ ⊗ c₃'))) e₂)
    · exact congrArg₂ (fun a b => _ ≫ a ≫ T.map b) e₃.symm
        (congrArg (fun b => Prod.mkHom (𝟙 (c₁ ⊗ c₁')) b) e₄.symm)
  · refine Eq.trans (congrArg₂ (fun a b => a ≫ T'.map b ≫ (φ (𝟙_ C₁) (𝟙_ C₂) (𝟙_ C₃)).inv)
      (swap_comp_ε T') (congrArg (fun b => Prod.mkHom b (𝟙 (𝟙_ C₃))) (swap_comp_ε T₁₂))) ?_
    refine Eq.trans ?_ (congrArg₂ (fun a b => a ≫ T.map b) (swap_comp_ε T).symm
      (congrArg (fun b => Prod.mkHom (𝟙 (𝟙_ C₁)) b) (swap_comp_ε T₂₃).symm))
    exact (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2
      (hε.symm.trans (Category.assoc _ _ _).symm))

end Associated

/-- A left unit constraint becomes a right one under the exchange of factors. -/
theorem isRightUnitProduct_swap {U : D × C ⥤ C} [U.Monoidal] (h : IsLeftUnitProduct U) :
    IsRightUnitProduct (CategoryTheory.Prod.swap C D ⋙ U) := by
  obtain ⟨ψ, hψ, hμ, hε⟩ := h
  refine ⟨ψ, hψ, fun c c' => ?_, ?_⟩
  · exact (congrArg (fun a => a ≫ _) (swap_comp_μ U _ _ c c')).trans (hμ c c')
  · exact (congrArg (fun a => a ≫ _) (swap_comp_ε U)).trans hε

/-- A right unit constraint becomes a left one under the exchange of factors. -/
theorem isLeftUnitProduct_swap {U : C × D ⥤ C} [U.Monoidal] (h : IsRightUnitProduct U) :
    IsLeftUnitProduct (CategoryTheory.Prod.swap D C ⋙ U) := by
  obtain ⟨ψ, hψ, hμ, hε⟩ := h
  refine ⟨ψ, hψ, fun c c' => ?_, ?_⟩
  · exact (congrArg (fun a => a ≫ _) (swap_comp_μ U c c' _ _)).trans (hμ c c')
  · exact (congrArg (fun a => a ≫ _) (swap_comp_ε U)).trans hε

end BraidedDualizability
