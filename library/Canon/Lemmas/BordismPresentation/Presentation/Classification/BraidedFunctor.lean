/-
Braided equivalences onto a category which carries the structure of its cells.
-/
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory

/-!
# Equivalences onto a category with the structure of the cells

Let a braided category `A` carry the structure which cells of a pseudomonoid give to it.  An
equivalence which is braided for the cells is then a braided functor to `A`.

* `BordismPresentation.Classification.nonempty_braided_functor`: this.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory
open scoped CategoryTheory.Prod

namespace BordismPresentation.Classification

open FinSemisimpleLinCat DeligneSymMonBicat

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u} k)
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {m : V.monoidal.tensorObj A A ⟶ A} {e : V.monoidal.tensorUnit.unit ⟶ A}
  {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m}
  {l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A}
  {r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A}
  {c : m ≅ V.symmetric.braiding.bApp A A ≫ m}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {E : C ≌ A.carrier}

/-- If `A` has the structure of the cells, a braided equivalence onto the cells has a braided
functor. -/
theorem nonempty_braided_functor
    (hA : V.IsBraidedEquivalenceOf m e α l r c (@CategoryTheory.Equivalence.refl A.carrier _))
    (hE : V.IsBraidedEquivalenceOf m e α l r c E) : Nonempty E.functor.Braided := by
  obtain ⟨-, -, μ, u, hμ, haA, hlA, hrA, hbA⟩ := hA
  obtain ⟨-, -, τ, ε, hτ, ha, hl, hr, hb⟩ := hE
  change ∀ X Y : A.carrier, X ⊗ Y ≅ V.mulObj m X Y at μ
  change 𝟙_ A.carrier ≅ e.functor.obj V.unitObj at u
  replace hμ : ∀ {x x' y y' : A.carrier} (f : x ⟶ x') (g : y ⟶ y'),
      (f ⊗ₘ g) ≫ (μ x' y').hom = (μ x y).hom ≫ V.mulHom m f g := @hμ
  replace haA : ∀ x y z : A.carrier, (α_ x y z).hom ≫ (μ x (y ⊗ z)).hom ≫
      V.mulHom m (𝟙 x) (μ y z).hom = (μ (x ⊗ y) z).hom ≫ V.mulHom m (μ x y).hom (𝟙 z) ≫
        (V.assocObj m α x y z).hom := haA
  replace hlA : ∀ x : A.carrier, (λ_ x).hom = (μ (𝟙_ A.carrier) x).hom ≫
      V.mulHom m u.hom (𝟙 x) ≫ (V.leftUnitObj m e l x).hom := hlA
  replace hrA : ∀ x : A.carrier, (ρ_ x).hom = (μ x (𝟙_ A.carrier)).hom ≫
      V.mulHom m (𝟙 x) u.hom ≫ (V.rightUnitObj m e r x).hom := hrA
  replace hbA : ∀ x y : A.carrier, (β_ x y).hom ≫ (μ y x).hom =
      (μ x y).hom ≫ (V.braidObj m c x y).hom := hbA
  let δ : ∀ X Y : C, E.functor.obj (X ⊗ Y) ≅ E.functor.obj X ⊗ E.functor.obj Y := fun X Y =>
    τ X Y ≪≫ (μ _ _).symm
  let η : E.functor.obj (𝟙_ C) ≅ 𝟙_ A.carrier := ε ≪≫ u.symm
  have hδ : ∀ X Y : C, (δ X Y).hom ≫ (μ _ _).hom = (τ X Y).hom := fun X Y => by simp [δ]
  have hη : η.hom ≫ u.hom = ε.hom := by simp [η]
  have nat : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (δ X Y).hom ≫ (E.functor.map f ⊗ₘ E.functor.map g) =
        E.functor.map (f ⊗ₘ g) ≫ (δ X' Y').hom := fun {X X' Y Y'} f g => by
    rw [← cancel_mono (μ _ _).hom]
    simp only [Category.assoc, hδ, hμ]
    rw [reassoc_of% hδ, hτ]
  have mulL : ∀ {x x' : A.carrier} (f : x ⟶ x') (y : A.carrier),
      f ▷ y ≫ (μ x' y).hom = (μ x y).hom ≫ V.mulHom m f (𝟙 y) := fun f y => by
    rw [← tensorHom_id, hμ]
  have mulR : ∀ (x : A.carrier) {y y' : A.carrier} (g : y ⟶ y'),
      x ◁ g ≫ (μ x y').hom = (μ x y).hom ≫ V.mulHom m (𝟙 x) g := fun x y y' g => by
    rw [← id_tensorHom, hμ]
  have natL : ∀ {X Y : C} (f : X ⟶ Y) (X' : C),
      (δ X X').hom ≫ E.functor.map f ▷ E.functor.obj X' =
        E.functor.map (f ▷ X') ≫ (δ Y X').hom := fun f X' => by
    rw [← tensorHom_id, ← tensorHom_id, ← E.functor.map_id, nat]
  have natR : ∀ {X Y : C} (X' : C) (f : X ⟶ Y),
      (δ X' X).hom ≫ E.functor.obj X' ◁ E.functor.map f =
        E.functor.map (X' ◁ f) ≫ (δ X' Y).hom := fun X' f => by
    rw [← id_tensorHom, ← id_tensorHom, ← E.functor.map_id, nat]
  have mul_comp : ∀ {x x' x'' y y' y'' : A.carrier} (f : x ⟶ x') (f' : x' ⟶ x'') (g : y ⟶ y')
      (g' : y' ⟶ y''),
      V.mulHom m f g ≫ V.mulHom m f' g' = V.mulHom m (f ≫ f') (g ≫ g') := fun f f' g g' => by
    simp only [mulHom]
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have assoc : ∀ X Y Z : C, (δ (X ⊗ Y) Z).hom ≫ (δ X Y).hom ▷ E.functor.obj Z ≫
      (α_ (E.functor.obj X) (E.functor.obj Y) (E.functor.obj Z)).hom =
        E.functor.map (α_ X Y Z).hom ≫ (δ X (Y ⊗ Z)).hom ≫
          E.functor.obj X ◁ (δ Y Z).hom := fun X Y Z => by
    have hm : IsIso ((μ (E.functor.obj X) (E.functor.obj Y ⊗ E.functor.obj Z)).hom ≫
        V.mulHom m (𝟙 (E.functor.obj X)) (μ (E.functor.obj Y) (E.functor.obj Z)).hom) := by
      have : IsIso (V.mulHom m (𝟙 (E.functor.obj X))
          (μ (E.functor.obj Y) (E.functor.obj Z)).hom) :=
        ⟨V.mulHom m (𝟙 _) (μ _ _).inv, by rw [mul_comp]; simp [mulHom],
          by rw [mul_comp]; simp [mulHom]⟩
      infer_instance
    rw [← cancel_mono ((μ (E.functor.obj X) (E.functor.obj Y ⊗ E.functor.obj Z)).hom ≫
      V.mulHom m (𝟙 (E.functor.obj X)) (μ (E.functor.obj Y) (E.functor.obj Z)).hom)]
    simp only [Category.assoc]
    rw [haA, reassoc_of% mulL, reassoc_of% mulR, reassoc_of% hδ, reassoc_of% hδ,
      ← Category.assoc (V.mulHom m (δ X Y).hom _), mul_comp, mul_comp, hδ, hδ]
    simp only [Category.comp_id]
    rw [ha]
  have left : ∀ X : C, (λ_ (E.functor.obj X)).inv =
      E.functor.map (λ_ X).inv ≫ (δ (𝟙_ C) X).hom ≫ η.hom ▷ E.functor.obj X := fun X => by
    rw [← Functor.mapIso_inv, Iso.eq_inv_comp, Iso.comp_inv_eq, Category.assoc,
      Functor.mapIso_hom, hlA, reassoc_of% mulL, reassoc_of% hδ,
      ← Category.assoc (V.mulHom m η.hom _), mul_comp, hη, Category.comp_id, hl]
  have right : ∀ X : C, (ρ_ (E.functor.obj X)).inv =
      E.functor.map (ρ_ X).inv ≫ (δ X (𝟙_ C)).hom ≫ E.functor.obj X ◁ η.hom := fun X => by
    rw [← Functor.mapIso_inv, Iso.eq_inv_comp, Iso.comp_inv_eq, Category.assoc,
      Functor.mapIso_hom, hrA, reassoc_of% mulR, reassoc_of% hδ,
      ← Category.assoc (V.mulHom m _ η.hom), mul_comp, hη, Category.comp_id, hr]
  have braid : ∀ X Y : C, E.functor.map (β_ X Y).hom ≫ (δ Y X).hom =
      (δ X Y).hom ≫ (β_ (E.functor.obj X) (E.functor.obj Y)).hom := fun X Y => by
    rw [← cancel_mono (μ _ _).hom, Category.assoc, Category.assoc, hδ, hb, hbA,
      reassoc_of% hδ]
  let core : E.functor.CoreMonoidal :=
    Functor.CoreMonoidal.mk' η.symm (fun X Y => (δ X Y).symm) natL natR assoc left right
  exact ⟨{ core.toMonoidal with
    braided := fun X Y => by
      change (δ X Y).inv ≫ E.functor.map (β_ X Y).hom =
        (β_ (E.functor.obj X) (E.functor.obj Y)).hom ≫ (δ Y X).inv
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, braid] }⟩

end BordismPresentation.Classification
