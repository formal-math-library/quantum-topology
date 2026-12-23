/-
Transposition along a composite adjunction of a 2-morphism cornered by the unit.
-/
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# Transposition at a cornered unit

Let `f ⊣ g` and `k ⊣ k'` and let `e` be an endomorphism of `k`. The transposition along the
composite adjunction of `γ : 𝟙 ⟶ f ≫ g` followed by the whiskered cut unit `η ≫ e ▷ k'` is the
transposition of `γ` along `f ⊣ g` whiskered by `k`, followed by the whiskering of `e`.

* `CategoryTheory.Bicategory.homEquiv₂_symm_cornered`
* `CategoryTheory.Bicategory.homEquiv₂_symm_ofIso`: transposition at isomorphic adjoints.
-/

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {a b c : B} {f : a ⟶ b} {g : b ⟶ a} {k : b ⟶ c} {k' : c ⟶ b}

/-- **Transposition of a cornered 2-morphism.** -/
theorem homEquiv₂_symm_cornered (adj : Bicategory.Adjunction f g)
    (adjk : Bicategory.Adjunction k k') (γ : 𝟙 a ⟶ f ≫ g) (e : k ⟶ k) :
    (λ_ (f ≫ k)).inv ≫ (adj.comp adjk).homEquiv₂.symm
        (γ ≫ f ◁ ((λ_ g).inv ≫ (adjk.unit ≫ e ▷ k') ▷ g ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) =
      ((λ_ f).inv ≫ adj.homEquiv₂.symm γ) ▷ k ≫ f ◁ e := by
  simp only [Adjunction.homEquiv₂_symm_apply, Adjunction.comp, Adjunction.compCounit]
  calc
    _ = 𝟙 _ ⊗≫ γ ▷ f ▷ k ⊗≫ f ◁ ((adjk.unit ≫ e ▷ k') ▷ (g ≫ f) ≫ (k ≫ k') ◁ adj.counit) ▷ k ⊗≫
        f ◁ k ◁ adjk.counit ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ γ ▷ f ▷ k ⊗≫ f ◁ adj.counit ▷ k ⊗≫
        f ◁ (adjk.unit ▷ k ⊗≫ (e ▷ (k' ≫ k) ≫ k ◁ adjk.counit)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ γ ▷ f ▷ k ⊗≫ f ◁ adj.counit ▷ k ⊗≫
        f ◁ (leftZigzag adjk.unit adjk.counit ⊗≫ e ▷ 𝟙 c) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [adjk.left_triangle]; bicategory

/-- Transposition at isomorphic adjoints. -/
theorem homEquiv₂_symm_ofIso {f' : a ⟶ b} {g' : b ⟶ a} (adj : Bicategory.Adjunction f g)
    (i : f ≅ f') (j : g ≅ g') (γ : 𝟙 a ⟶ f ≫ g) :
    (Canon.BicatAdjunction.ofIsoRight (Canon.BicatAdjunction.ofIsoLeft adj i) j).homEquiv₂.symm
        (γ ≫ i.hom ▷ g ≫ f' ◁ j.hom) =
      𝟙 a ◁ i.inv ≫ adj.homEquiv₂.symm γ ≫ i.hom := by
  simp only [Adjunction.homEquiv₂_symm_apply, Canon.BicatAdjunction.ofIsoRight,
    Canon.BicatAdjunction.ofIsoLeft]
  calc
    _ = 𝟙 _ ⊗≫ (γ ≫ i.hom ▷ g) ▷ f' ⊗≫ f' ◁ (j.hom ≫ j.inv) ▷ f' ⊗≫
        f' ◁ g ◁ i.inv ⊗≫ f' ◁ adj.counit ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (γ ▷ f' ≫ (f ≫ g) ◁ i.inv) ⊗≫ (i.hom ▷ (g ≫ f) ≫ f' ◁ adj.counit) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]
      calc
        _ = 𝟙 _ ⊗≫ γ ▷ f' ⊗≫ (i.hom ▷ (g ≫ f') ≫ f' ◁ (g ◁ i.inv)) ⊗≫
            f' ◁ adj.counit ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange, ← whisker_exchange]; bicategory

end CategoryTheory.Bicategory
