/-
The Day convolution extension of a braided monoidal structure is unique.
-/
import Canon.Lemmas.Checks.DayConvolutionAlgebra

/-!
# The Day convolution extension is unique

Let `Â` be the category of linear presheaves on a small `k`-linear braided category `A`.  Day
convolution gives `Â` a braided monoidal structure that extends the one of `A`
(`CategoryTheory.Linear.exists_isDayConvolutionExtension_isTwist`).  By the result of this file it
is the only one: between any two such structures the identity functor is a braided monoidal functor.

## Main results

* `CategoryTheory.Linear.IsDayConvolutionExtension.nonempty_braided_id`
-/

universe w

open CategoryTheory Linear Opposite MonoidalCategory
open CategoryTheory.Linear.DayTensor hiding hom_ext hom_ext₃ induction
open scoped ExternalProduct

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]
  [MonoidalCategory A]

namespace Checks.DayConvolutionAlgebra

namespace Laws

variable [MonoidalCategory (LeftModule k A)]
  {η : ∀ F G : LeftModule k A, F.obj ⊠ G.obj ⟶ tensor Aᵒᵖ ⋙ (F ⊗ G).obj}
  {e : (𝟙_ (LeftModule k A)).obj.obj (op (𝟙_ A))}

/-- Tensoring a morphism with an object, on products of two elements. -/
theorem whiskerRight (h : Laws η e) {F F' : LeftModule k A} (f : F ⟶ F') (G : LeftModule k A)
    {X Y : A} (a : F.obj.obj (op X)) (b : G.obj.obj (op Y)) :
    comp' (f ▷ G) _ (bilinear (η F G) X Y a b) = bilinear (η F' G) X Y (comp' f X a) b := by
  rw [← tensorHom_id, h.tensorHom, comp'_id]

/-- Tensoring an object with a morphism, on products of two elements. -/
theorem whiskerLeft (h : Laws η e) (F : LeftModule k A) {G G' : LeftModule k A} (g : G ⟶ G')
    {X Y : A} (a : F.obj.obj (op X)) (b : G.obj.obj (op Y)) :
    comp' (F ◁ g) _ (bilinear (η F G) X Y a b) = bilinear (η F G') X Y a (comp' g Y b) := by
  rw [← id_tensorHom, h.tensorHom, comp'_id]

end Laws

/-- Two monoidal structures with pairings and units that satisfy the laws are compared by a strong
monoidal structure on the identity functor, which carries the pairings of the one to those of the
other. -/
theorem exists_coreMonoidal (m₁ m₂ : MonoidalCategory (LeftModule k A))
    {η₁ : ∀ F G : LeftModule k A,
      F.obj ⊠ G.obj ⟶ tensor Aᵒᵖ ⋙ (@tensorObj _ _ m₁.toMonoidalCategoryStruct F G).obj}
    {e₁ : (@tensorUnit _ _ m₁.toMonoidalCategoryStruct).obj.obj (op (𝟙_ A))}
    {η₂ : ∀ F G : LeftModule k A,
      F.obj ⊠ G.obj ⟶ tensor Aᵒᵖ ⋙ (@tensorObj _ _ m₂.toMonoidalCategoryStruct F G).obj}
    {e₂ : (@tensorUnit _ _ m₂.toMonoidalCategoryStruct).obj.obj (op (𝟙_ A))}
    (h₁ : @Laws k _ A _ _ _ _ m₁ η₁ e₁) (h₂ : @Laws k _ A _ _ _ _ m₂ η₂ e₂) :
    ∃ F : @Functor.CoreMonoidal (LeftModule k A) _ m₁ (LeftModule k A) _ m₂ (𝟭 _),
      ∀ (S T : LeftModule k A) (X Y : A) (a : S.obj.obj (op X)) (b : T.obj.obj (op Y)),
        comp' (@Functor.CoreMonoidal.μIso _ _ m₁ _ _ m₂ _ F S T).hom _
          (bilinear (η₂ S T) X Y a b) = bilinear (η₁ S T) X Y a b := by
  have u₁ := @Laws.universal k _ A _ _ _ _ m₁ η₁ e₁ h₁
  choose φ hφ using fun F G => @exists_desc k _ A _ _ _ _ m₂ η₂ h₂.universal F G _
    (fun Y Z => bilinear (η₁ F G) Y Z) (fun _ _ _ _ g h a b => bilinear_natural (η₁ F G) g h a b)
  choose ψ hψ using fun F G => @exists_desc k _ A _ _ _ _ m₁ η₁ u₁ F G _
    (fun Y Z => bilinear (η₂ F G) Y Z) (fun _ _ _ _ g h a b => bilinear_natural (η₂ F G) g h a b)
  obtain ⟨ε, hε, -⟩ := h₂.unit _ e₁
  obtain ⟨ε', hε', -⟩ := @Laws.unit k _ A _ _ _ _ m₁ η₁ e₁ h₁ _ e₂
  let eI : @tensorUnit _ _ m₂.toMonoidalCategoryStruct ≅
      @tensorUnit _ _ m₁.toMonoidalCategoryStruct :=
    ⟨ε, ε', (h₂.unit _ e₂).unique (by rw [comp'_comp, hε, hε']) (by rw [comp'_id]),
      (@Laws.unit k _ A _ _ _ _ m₁ η₁ e₁ h₁ _ e₁).unique (by rw [comp'_comp, hε', hε])
        (by rw [comp'_id])⟩
  let μI (F G : LeftModule k A) : @tensorObj _ _ m₂.toMonoidalCategoryStruct F G ≅
      @tensorObj _ _ m₁.toMonoidalCategoryStruct F G :=
    ⟨φ F G, ψ F G, hom_ext h₂.universal fun X Y a b => by rw [comp'_comp, hφ, hψ, comp'_id],
      @hom_ext k _ A _ _ _ _ m₁ η₁ u₁ _ _ _ _ _ fun X Y a b => by rw [comp'_comp, hψ, hφ, comp'_id]⟩
  have w₁ {F F' : LeftModule k A} (f : F ⟶ F') (G : LeftModule k A) {X Y : A}
    (a : F.obj.obj (op X)) (b : G.obj.obj (op Y)) :=
    @Laws.whiskerRight k _ A _ _ _ _ m₁ η₁ e₁ h₁ F F' f G X Y a b
  have w₂ (F : LeftModule k A) {G G' : LeftModule k A} (g : G ⟶ G') {X Y : A}
    (a : F.obj.obj (op X)) (b : G.obj.obj (op Y)) :=
    @Laws.whiskerLeft k _ A _ _ _ _ m₁ η₁ e₁ h₁ F G G' g X Y a b
  have assoc₁ {F G H : LeftModule k A} {X Y Z : A} (a : F.obj.obj (op X)) (b : G.obj.obj (op Y))
    (c : H.obj.obj (op Z)) := @Laws.associator k _ A _ _ _ _ m₁ η₁ e₁ h₁ F G H X Y Z a b c
  have l₁ {F : LeftModule k A} {X : A} (a : F.obj.obj (op X)) :=
    @Laws.leftUnitor k _ A _ _ _ _ m₁ η₁ e₁ h₁ F X a
  have r₁ {F : LeftModule k A} {X : A} (a : F.obj.obj (op X)) :=
    @Laws.rightUnitor k _ A _ _ _ _ m₁ η₁ e₁ h₁ F X a
  refine ⟨@Functor.CoreMonoidal.mk _ _ m₁ _ _ m₂ (𝟭 _) eI μI ?_ ?_ ?_ ?_ ?_, hφ⟩
  · refine fun {X Y} f X' => hom_ext h₂.universal (F := X) (G := X') fun P Q a b => ?_
    change comp' (f ▷ X' ≫ φ Y X') _ _ = comp' (φ X X' ≫
      @MonoidalCategoryStruct.whiskerRight _ _ m₁.toMonoidalCategoryStruct _ _ f X') _ _
    rw [comp'_comp, comp'_comp, h₂.whiskerRight, hφ, hφ, w₁]
  · refine fun {X Y} X' f => hom_ext h₂.universal (F := X') (G := X) fun P Q a b => ?_
    change comp' (X' ◁ f ≫ φ X' Y) _ _ = comp' (φ X' X ≫
      @MonoidalCategoryStruct.whiskerLeft _ _ m₁.toMonoidalCategoryStruct X' _ _ f) _ _
    rw [comp'_comp, comp'_comp, h₂.whiskerLeft, hφ, hφ, w₂]
  · refine fun X Y Z => hom_ext₃ h₂.universal (F := X) (G := Y) (H := Z) fun P Q R a b c => ?_
    change comp' (φ X Y ▷ Z ≫ φ _ Z ≫ (@MonoidalCategoryStruct.associator _ _
      m₁.toMonoidalCategoryStruct X Y Z).hom) _ _ =
        comp' ((α_ X Y Z).hom ≫ X ◁ φ Y Z ≫ φ X _) _ _
    rw [comp'_comp, comp'_comp, comp'_comp, comp'_comp, h₂.whiskerRight, hφ, hφ, assoc₁,
      h₂.associator, comp'_restr, comp'_restr, h₂.whiskerLeft, hφ, hφ]
  · refine fun X => hom_ext h₂.universal (G := X) fun P Q s a => ?_
    obtain ⟨f, rfl⟩ := exists_restr h₂.unit s
    have hs := bilinear_natural (η₂ _ X) f (𝟙 Q) e₂ a
    rw [restr_id] at hs
    change comp' (λ_ X).hom _ _ = comp' (ε ▷ X ≫ φ _ X ≫ (@MonoidalCategoryStruct.leftUnitor _ _
      m₁.toMonoidalCategoryStruct X).hom) _ _
    rw [hs, comp'_restr, comp'_restr, comp'_comp, comp'_comp, h₂.whiskerRight, hε, hφ, l₁,
      h₂.leftUnitor]
  · refine fun X => hom_ext h₂.universal (F := X) fun P Q a s => ?_
    obtain ⟨f, rfl⟩ := exists_restr h₂.unit s
    have hs := bilinear_natural (η₂ X _) (𝟙 P) f a e₂
    rw [restr_id] at hs
    change comp' (ρ_ X).hom _ _ = comp' (X ◁ ε ≫ φ X _ ≫ (@MonoidalCategoryStruct.rightUnitor _ _
      m₁.toMonoidalCategoryStruct X).hom) _ _
    rw [hs, comp'_restr, comp'_restr, comp'_comp, comp'_comp, h₂.whiskerLeft, hε, hφ, r₁,
      h₂.rightUnitor]

end Checks.DayConvolutionAlgebra

open Checks.DayConvolutionAlgebra

variable [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]

/-- **The Day convolution extension is unique.**  Let two braided monoidal structures on the linear
presheaves on `A` extend the one of `A` by Day convolution.  Then the identity functor is a braided
monoidal functor from the one to the other. -/
theorem CategoryTheory.Linear.IsDayConvolutionExtension.nonempty_braided_id
    (m₁ m₂ : MonoidalCategory (LeftModule k A))
    (b₁ : @BraidedCategory (LeftModule k A) _ m₁) (b₂ : @BraidedCategory (LeftModule k A) _ m₂)
    (h₁ : @IsDayConvolutionExtension k _ A _ _ _ _ _ _ _ m₁ b₁)
    (h₂ : @IsDayConvolutionExtension k _ A _ _ _ _ _ _ _ m₂ b₂) :
    Nonempty (@Functor.Braided (LeftModule k A) _ m₁ b₁ (LeftModule k A) _ m₂ b₂ (𝟭 _)) := by
  obtain ⟨η₁, e₁, l₁, β₁⟩ := @exists_laws k _ A _ _ _ _ m₁ _ _ _ b₁ h₁
  obtain ⟨η₂, e₂, l₂, β₂⟩ := @exists_laws k _ A _ _ _ _ m₂ _ _ _ b₂ h₂
  obtain ⟨F, hF⟩ := exists_coreMonoidal m₁ m₂ l₁ l₂
  refine ⟨@Functor.Braided.mk _ _ m₁ b₁ _ _ m₂ b₂ (𝟭 _)
    (@Functor.CoreMonoidal.toMonoidal _ _ m₁ _ _ m₂ _ F) fun X Y =>
      hom_ext l₂.universal (F := X) (G := Y) fun P Q a b => ?_⟩
  change comp' ((@Functor.CoreMonoidal.μIso _ _ m₁ _ _ m₂ _ F X Y).hom ≫
    (@BraidedCategory.braiding _ _ m₁ b₁ X Y).hom) _ _ =
      comp' ((@BraidedCategory.braiding _ _ m₂ b₂ X Y).hom ≫
        (@Functor.CoreMonoidal.μIso _ _ m₁ _ _ m₂ _ F Y X).hom) _ _
  rw [comp'_comp, comp'_comp, hF, β₁, β₂, comp'_restr, hF]
  rfl
