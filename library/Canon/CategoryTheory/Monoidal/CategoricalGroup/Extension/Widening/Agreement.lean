import Canon.CategoryTheory.Monoidal.CategoricalGroup.Extension


universe w v u

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal

namespace MonoidalCategory

namespace ExtensionAgreement

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {G : Type w} [Group G]

open MonoidalAutGroupoid in
theorem weakBraidedGCrossedStructure_iff_print (d : GradingFunctor G C)
    (a : MonoidalCategoryAction G C) (c : ∀ X Y : C, X ⊗ Y ≅ (a.act (d.obj X).as).obj Y ⊗ X) :
    (∃ S : WeakBraidedGCrossedStructure d,
      (⟨S.action, S.braiding⟩ : Σ a' : MonoidalCategoryAction G C,
        ∀ X Y : C, X ⊗ Y ≅ (a'.act (d.obj X).as).obj Y ⊗ X) = ⟨a, c⟩) ↔
    ((∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
        (f ⊗ₘ g) ≫ (c X' Y').hom =
          (c X Y).hom ≫ (((a.act _).map g ≫ (natTrans (a.functor.map (d.map f))).app Y') ⊗ₘ f)) ∧
      (∀ X Y Z : C,
        haveI : IsIso (μ (a.act (d.obj X).as).toFunctor Y Z) :=
          (a.functor.obj (d.obj X)).of.property.fst.2 Y Z
        (c X (Y ⊗ Z)).hom ≫ inv (μ (a.act (d.obj X).as).toFunctor Y Z) ▷ X =
          (α_ X Y Z).inv ≫ (c X Y).hom ▷ Z ≫ (α_ _ X Z).hom ≫ _ ◁ (c X Z).hom ≫
            (α_ _ _ X).inv) ∧
      (∀ X X' Y : C,
        (c (X ⊗ X') Y).hom ≫ (natIso (μ a.functor (d.obj X) (d.obj X') ≫
            a.functor.map (μ d.toFunctor X X'))).inv.app Y ▷ (X ⊗ X') =
          (α_ X X' Y).hom ≫ X ◁ (c X' Y).hom ≫ (α_ X _ X').inv ≫ (c X _).hom ▷ X' ≫
            (α_ _ X X').hom)) := by
  constructor
  · rintro ⟨⟨a', c', nl, nr, h82, h83⟩, hS⟩
    obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.mp hS
    obtain rfl := eq_of_heq hc
    refine ⟨fun {X X' Y Y'} f g => ?_, fun X Y Z => ?_, fun X X' Y => ?_⟩
    · have hn := (natTrans (a'.functor.map (d.map f))).naturality g
      rw [tensorHom_def, Category.assoc, nr, ← Category.assoc, nl, Category.assoc,
        ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
      congr 2
      exact hn.symm
    · dsimp only
      rw [← inv_whiskerRight, IsIso.comp_inv_eq, h82]
      simp only [Category.assoc]
    · rw [← cancel_mono ((natIso (μ a'.functor (d.obj X) (d.obj X') ≫
          a'.functor.map (μ d.toFunctor X X'))).hom.app Y ▷ (X ⊗ X')), Category.assoc,
        ← comp_whiskerRight, Iso.inv_hom_id_app, id_whiskerRight, Category.comp_id, h83]
      simp only [Category.assoc]
      rfl
  · rintro ⟨hb, h82, h83⟩
    refine ⟨⟨a, c, fun {X X'} f Y => ?_, fun X {Y Y'} g => ?_, fun X Y Z => ?_,
      fun X X' Y => ?_⟩, rfl⟩
    · have h := hb f (𝟙 Y)
      rw [tensorHom_id, Functor.map_id, Category.id_comp] at h
      exact h
    · have h := hb (𝟙 X) g
      have h1 : (natTrans (𝟙 (a.functor.obj (d.obj X)))).app Y' = 𝟙 _ := rfl
      rw [id_tensorHom, Functor.map_id, Functor.map_id, h1, Category.comp_id, tensorHom_id] at h
      exact h
    · have h := h82 X Y Z
      rw [← inv_whiskerRight, IsIso.comp_inv_eq] at h
      rw [h]
      simp only [Category.assoc]
    · rw [← cancel_mono ((natIso (μ a.functor (d.obj X) (d.obj X') ≫
          a.functor.map (μ d.toFunctor X X'))).inv.app Y ▷ (X ⊗ X')), h83 X X' Y]
      have h2 : (natTrans (μ a.functor (d.obj X) (d.obj X') ≫
          a.functor.map (μ d.toFunctor X X'))).app Y ≫ (natIso (μ a.functor (d.obj X) (d.obj X') ≫
            a.functor.map (μ d.toFunctor X X'))).inv.app Y = 𝟙 _ :=
        (natIso (μ a.functor (d.obj X) (d.obj X') ≫
          a.functor.map (μ d.toFunctor X X'))).hom_inv_id_app Y
      simp only [Category.assoc, ← comp_whiskerRight]
      rw [h2, id_whiskerRight]
      erw [Category.comp_id]

end ExtensionAgreement

end MonoidalCategory

end CategoryTheory
