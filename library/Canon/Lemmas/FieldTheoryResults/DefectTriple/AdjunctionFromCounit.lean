/-
Adjunctions with invertible unit from a transformation that both functors invert.
-/
import Canon.Lemmas.InfinityCat.AdjunctionComposition

/-!
# Adjunctions with invertible unit

If `F` followed by `G` is equivalent to the identity and a transformation from `G` followed by
`F` to the identity becomes invertible after either functor, then `F` is left adjoint to `G`:
the unit is corrected by the inverse of the left zigzag.

Original citation: Riehl, Categorical Homotopy Theory, Section 18.
See more: Lurie, Higher topos theory, Proposition 5.2.7.4; Riehl, Verity, The 2-category theory of
quasi-categories, arXiv:1306.5144, Lemma 4.1.2; Riehl, Verity, Infinity category theory from
scratch.

## Main results

* `FieldTheoryResults.DefectTriple.exists_bicategoryAdjunction`: the statement in a bicategory.
* `FieldTheoryResults.DefectTriple.exists_adjunction_of_counit`: the statement for quasicategories.
* `FieldTheoryResults.DefectTriple.nonempty_adjunction_of_counit`: its consequence.
-/

universe w v u

open CategoryTheory

namespace FieldTheoryResults.DefectTriple

section Bicategory

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- An invertible unit and a counit inverted by whiskering with either 1-cell give an
adjunction with invertible unit. -/
theorem exists_bicategoryAdjunction (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    [IsIso (f ◁ ε)] [IsIso (ε ▷ g)] : ∃ A : f ⊣ g, IsIso A.unit := by
  obtain ⟨α, hα⟩ : ∃ α : f ≅ f, α.hom = 𝟙 _ ⊗≫ η.hom ▷ f ⊗≫ f ◁ ε ⊗≫ 𝟙 _ :=
    ⟨(λ_ f).symm ≪≫ whiskerRightIso η f ≪≫ α_ f g f ≪≫ asIso (f ◁ ε) ≪≫ ρ_ f, by
      simp [bicategoricalComp]⟩
  obtain ⟨η', hη'⟩ : ∃ e : 𝟙 a ≅ f ≫ g, e.hom = η.hom ≫ α.inv ▷ g :=
    ⟨η ≪≫ whiskerRightIso α.symm g, rfl⟩
  have hl : leftZigzag η'.hom ε = (λ_ f).hom ≫ (ρ_ f).inv := by
    calc
      _ = 𝟙 _ ⊗≫ η.hom ▷ f ⊗≫ (α.inv ▷ (g ≫ f) ≫ f ◁ ε) ⊗≫ 𝟙 _ := by
        rw [hη']
        dsimp only [leftZigzag]
        bicategory
      _ = 𝟙 _ ⊗≫ η.hom ▷ f ⊗≫ (f ◁ ε ≫ α.inv ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = (λ_ f).hom ≫ ((𝟙 _ ⊗≫ η.hom ▷ f ⊗≫ f ◁ ε ⊗≫ 𝟙 _ : f ⟶ f) ≫ α.inv) ≫
            (ρ_ f).inv := by
        bicategory
      _ = _ := by
        rw [← hα, Iso.hom_inv_id, Category.id_comp]
  have : IsIso (g ◁ η'.hom ⊗≫ ε ▷ g) := by
    dsimp [bicategoricalComp]
    infer_instance
  have hr : rightZigzag η'.hom ε = (ρ_ g).hom ≫ (λ_ g).inv := by
    rw [← cancel_epi (rightZigzag η'.hom ε ≫ (λ_ g).hom ≫ (ρ_ g).inv)]
    calc
      _ = rightZigzag η'.hom ε ⊗≫ rightZigzag η'.hom ε := by
        simp only [Category.assoc]; bicategory
      _ = rightZigzag η'.hom ε := rightZigzag_idempotent_of_left_triangle _ _ hl
      _ = _ := by simp
  exact ⟨⟨η'.hom, ε, hl, hr⟩, inferInstanceAs (IsIso η'.hom)⟩

end Bicategory

section Quasicategory

open SSet Simplicial MonoidalCategory InfinityCat InfinityCat.TwoCells

attribute [local instance] TwoCells.homCategoryQCat

/-- An invertible transformation from the identity to `F ≫ G` and one from `G ≫ F` to the
identity that both functors invert make `F` left adjoint to `G`, with invertible unit. -/
theorem exists_adjunction_of_counit {C D : SSet.QCat.{u}} (F : C ⟶ D) (G : D ⟶ C)
    {a : C.obj ⊗ Δ[1] ⟶ C.obj} (a₀ : ι₀ ≫ a = 𝟙 C.obj) (a₁ : ι₁ ≫ a = F.hom ≫ G.hom)
    (ha : IsInvertibleTransformation a)
    {c : D.obj ⊗ Δ[1] ⟶ D.obj} (c₀ : ι₀ ≫ c = G.hom ≫ F.hom) (c₁ : ι₁ ≫ c = 𝟙 D.obj)
    (hF : IsInvertibleTransformation ((F.hom ▷ Δ[1]) ≫ c))
    (hG : IsInvertibleTransformation (c ≫ G.hom)) :
    ∃ adj : InfinityCat.Adjunction F G, IsInvertibleTransformation adj.unit := by
  have : IsIso (twoCell (f := 𝟙 C) (g := F ≫ G) a a₀ a₁) := isIso_twoCell a a₀ a₁ ha
  have h₁ : IsIso (Bicategory.whiskerLeft F (twoCell (f := G ≫ F) (g := 𝟙 D) c c₀ c₁)) := by
    erw [whiskerLeft_twoCell c c₀ c₁ F (by rw [ι₀_comp_assoc, c₀]; rfl)
      (by rw [ι₁_comp_assoc, c₁]; rfl)]
    exact isIso_twoCell _ _ _ hF
  have h₂ : IsIso (Bicategory.whiskerRight (twoCell (f := G ≫ F) (g := 𝟙 D) c c₀ c₁) G) := by
    erw [twoCell_whiskerRight c c₀ c₁ G (by rw [← Category.assoc, c₀]; rfl)
      (by rw [← Category.assoc, c₁]; rfl)]
    exact isIso_twoCell _ _ _ hG
  obtain ⟨A, hA⟩ :=
    exists_bicategoryAdjunction (@asIso _ _ _ _ (twoCell (f := 𝟙 C) (g := F ≫ G) a a₀ a₁) this)
      (twoCell (f := G ≫ F) (g := 𝟙 D) c c₀ c₁)
  obtain ⟨u, u₀, u₁, hu⟩ := exists_twoCell_eq A.unit
  obtain ⟨e, e₀, e₁, he⟩ := exists_twoCell_eq A.counit
  refine ⟨{
    unit := u
    counit := e
    ι₀_unit := u₀
    ι₁_unit := u₁
    ι₀_counit := e₀
    ι₁_counit := e₁
    left_triangle := (leftZigzag_twoCell_iff u e u₀ u₁ e₀ e₁).1
      (by rw [hu, he]; exact A.left_triangle)
    right_triangle := (rightZigzag_twoCell_iff u e u₀ u₁ e₀ e₁).1
      (by rw [hu, he]; exact A.right_triangle) }, ?_⟩
  have : IsIso (twoCell (f := 𝟙 C) (g := F ≫ G) u u₀ u₁) := hu.symm ▸ hA
  exact isInvertibleTransformation_of_isIso_twoCell (f := 𝟙 C) (g := F ≫ G) u u₀ u₁

/-- An invertible transformation from the identity to `F ≫ G` and one from `G ≫ F` to the
identity that both functors invert make `F` left adjoint to `G`. -/
theorem nonempty_adjunction_of_counit {C D : SSet.QCat.{u}} (F : C ⟶ D) (G : D ⟶ C)
    {a : C.obj ⊗ Δ[1] ⟶ C.obj} (a₀ : ι₀ ≫ a = 𝟙 C.obj) (a₁ : ι₁ ≫ a = F.hom ≫ G.hom)
    (ha : IsInvertibleTransformation a)
    {c : D.obj ⊗ Δ[1] ⟶ D.obj} (c₀ : ι₀ ≫ c = G.hom ≫ F.hom) (c₁ : ι₁ ≫ c = 𝟙 D.obj)
    (hF : IsInvertibleTransformation ((F.hom ▷ Δ[1]) ≫ c))
    (hG : IsInvertibleTransformation (c ≫ G.hom)) :
    Nonempty (InfinityCat.Adjunction F G) :=
  (exists_adjunction_of_counit F G a₀ a₁ ha c₀ c₁ hF hG).nonempty

end Quasicategory

end FieldTheoryResults.DefectTriple
