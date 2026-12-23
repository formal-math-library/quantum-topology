import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Two arrows out of the unit of a triangulated monoidal category

Let the product of the cones of two arrows out of the unit be zero, for example of the units of the
localisations to two open parts that cover a space.  Then every object is built from its products
with the targets of the arrows.

## Main result

* `CategoryTheory.ObjectProperty.prop_of_isZero_tensor`
-/

namespace CategoryTheory.ObjectProperty

open Limits MonoidalCategory Pretriangulated

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ K : C, (tensorLeft K).CommShift ℤ] [∀ K : C, (tensorLeft K).IsTriangulated]
  [∀ K : C, (tensorRight K).CommShift ℤ] [∀ K : C, (tensorRight K).IsTriangulated]

/-- **Mayer–Vietoris**: if the cones of two arrows out of the unit have the product zero, then every
object is built, by extensions and shifts by `-1`, from its products with the two targets and with
the product of these. -/
theorem prop_of_isZero_tensor {J₀ J₁ D₀ D₁ N : C} {η₀ : 𝟙_ C ⟶ J₀} {a₀ : J₀ ⟶ D₀}
    {b₀ : D₀ ⟶ (𝟙_ C)⟦(1 : ℤ)⟧} (hT₀ : Triangle.mk η₀ a₀ b₀ ∈ distTriang C) {η₁ : 𝟙_ C ⟶ J₁}
    {a₁ : J₁ ⟶ D₁} {b₁ : D₁ ⟶ (𝟙_ C)⟦(1 : ℤ)⟧} (hT₁ : Triangle.mk η₁ a₁ b₁ ∈ distTriang C)
    (h : IsZero (D₀ ⊗ D₁)) {Q : ObjectProperty C} [Q.IsClosedUnderIsomorphisms]
    [Q.IsTriangulatedClosed₂] (hQ : ∀ K, Q K → Q (K⟦(-1 : ℤ)⟧)) (h₀ : Q (J₀ ⊗ N))
    (h₁ : Q (J₁ ⊗ N)) (h₂ : Q ((J₀ ⊗ J₁) ⊗ N)) : Q N := by
  have hT (K : C) := (tensorRight K).map_distinguished _ hT₀
  have : IsIso (D₀ ◁ η₁) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((tensorLeft D₀).map_distinguished _ hT₁)).1 h
  let e : D₀ ⊗ J₁ ⊗ N ≅ D₀ ⊗ N :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso ((asIso (D₀ ◁ η₁)).symm ≪≫ ρ_ _) N
  refine Q.prop_of_iso (λ_ N) (Q.ext_of_isTriangulatedClosed₂ _ (inv_rot_of_distTriang _ (hT N))
    (Q.prop_of_iso ((shiftFunctor C (-1 : ℤ)).mapIso e) ?_) h₀)
  exact Q.ext_of_isTriangulatedClosed₂ _
    (inv_rot_of_distTriang _ (inv_rot_of_distTriang _ (hT (J₁ ⊗ N))))
    (hQ _ (Q.prop_of_iso (α_ _ _ _) h₂)) (Q.prop_of_iso (λ_ _).symm h₁)

end CategoryTheory.ObjectProperty
