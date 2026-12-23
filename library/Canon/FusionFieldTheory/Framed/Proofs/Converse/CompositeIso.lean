/-
Natural composition read in a bicategory.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ArrowClasses
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Natural composition read in a bicategory

Let the homotopy categories of three fold Segal spaces be sent to categories of 1-morphisms of a
bicategory, so that the composite side of every composition witness is, naturally, the composite
of the other two. Arrows that are composed naturally then go to composites, naturally.

* `FusionFieldTheory.exists_compIso_of_isNaturalCompositeAt`.
-/

namespace FusionFieldTheory

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat

universe u

/-- Horizontal composition of cells respects vertical composition. -/
theorem horizontal_comp {B : Type*} [Bicategory B] {a b c : B} {f f' f'' : a ⟶ b}
    {g g' g'' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g') (α' : f' ⟶ f'') (β' : g' ⟶ g'') :
    α ▷ g ≫ f' ◁ β ≫ α' ▷ g' ≫ f'' ◁ β' = (α ≫ α') ▷ g ≫ f'' ◁ (β ≫ β') := by
  rw [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
    whisker_exchange_assoc]

/-- Composition given naturally by arrows gives natural isomorphisms between the composites of the
images of the two factors and the image of the composite. -/
theorem exists_compIso_of_isNaturalCompositeAt {n : ℕ}
    {W V₁ V₂ V₃ : NUpleSimplicialSpace.{u} (n + 1)} {φ₁ : W ⟶ V₁} {φ₂ : W ⟶ V₂} {φ₃ : W ⟶ V₃}
    {T : Type*} {S : T → T → Type*} {F : T → V₁.Obj} {G : T → V₂.Obj} {K : T → V₃.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj} {t : T → W.Obj}
    (h : TCPresentation.IsNaturalCompositeAt φ₁ φ₂ φ₃ F G K Fm Gm Km t)
    {B : Type*} [Bicategory B] {a b c : B}
    (Φ₁ : hoCat V₁ ⥤ (a ⟶ b)) (Φ₂ : hoCat V₂ ⥤ (b ⟶ c)) (Φ₃ : hoCat V₃ ⥤ (a ⟶ c))
    (θ : ∀ w : hoCat W, Φ₁.obj ((hoCat.map φ₁).obj w) ≫ Φ₂.obj ((hoCat.map φ₂).obj w) ≅
      Φ₃.obj ((hoCat.map φ₃).obj w))
    (hθ : ∀ {w w' : hoCat W} (u : w ⟶ w'),
      Φ₁.map ((hoCat.map φ₁).map u) ▷ _ ≫ _ ◁ Φ₂.map ((hoCat.map φ₂).map u) ≫ (θ w').hom =
        (θ w).hom ≫ Φ₃.map ((hoCat.map φ₃).map u)) :
    ∃ e : ∀ τ, Φ₁.obj (hoCat.mk (F τ)) ≫ Φ₂.obj (hoCat.mk (G τ)) ≅ Φ₃.obj (hoCat.mk (K τ)),
      ∀ {τ τ' : T} (s : S τ τ'),
        Φ₁.map (hoCat.homMk (Fm s)) ▷ _ ≫ _ ◁ Φ₂.map (hoCat.homMk (Gm s)) ≫ (e τ').hom =
          (e τ).hom ≫ Φ₃.map (hoCat.homMk (Km s)) := by
  obtain ⟨i, j, l, hs⟩ := exists_natIso_of_isNaturalCompositeAt h
  refine ⟨fun τ => whiskerRightIso (Φ₁.mapIso (i τ).symm) _ ≪≫
    whiskerLeftIso _ (Φ₂.mapIso (j τ).symm) ≪≫ θ _ ≪≫ Φ₃.mapIso (l τ), fun {τ τ'} s => ?_⟩
  obtain ⟨u, h₁, h₂, h₃⟩ := hs s
  have e₁ : hoCat.homMk (Fm s) ≫ (i τ').inv = (i τ).inv ≫ (hoCat.map φ₁).map u := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  have e₂ : hoCat.homMk (Gm s) ≫ (j τ').inv = (j τ).inv ≫ (hoCat.map φ₂).map u := by
    rw [Iso.comp_inv_eq, Category.assoc, h₂, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [← Functor.map_comp, ← h₃, Functor.map_comp, ← reassoc_of% hθ u]
  simp only [← Category.assoc]
  congr 2
  simp only [Category.assoc]
  rw [horizontal_comp, horizontal_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, e₁, e₂]

end FusionFieldTheory
