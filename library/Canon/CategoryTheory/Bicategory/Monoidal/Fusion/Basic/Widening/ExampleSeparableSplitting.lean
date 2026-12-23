import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.Basic

universe w v u

namespace SeparableSplittingAgreement

open CategoryTheory CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A monad that has a separable splitting is separable. From the splitting `l ⊣ r` with
`ψ : l ≫ r ≅ p` and a right inverse `φ` of the counit, the composite
`p ≅ l ≫ r ⟶ l ≫ r ≫ l ≫ r ≅ p ≫ p` that inserts `φ` is a `p`-`p`-bimodule section of the
multiplication. So `SeparableSplitting p` is empty unless `p` is separable, as the source asks. -/
theorem nonempty_separabilitySection_of_separableSplitting {a : B} {p : a ⟶ a} [MonObj p]
    (S : SeparableSplitting p) : Nonempty (SeparabilitySection p) := by
  have transport : ∀ (X : a ⟶ a) (μ : X ≫ X ⟶ X) (s : X ⟶ X ≫ X) (f : X ≅ p),
      μ ≫ f.hom = f.hom ▷ X ≫ p ◁ f.hom ≫ monadMul p → s ≫ μ = 𝟙 X →
      μ ≫ s = X ◁ s ≫ (α_ X X X).inv ≫ μ ▷ X →
      μ ≫ s = s ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ → Nonempty (SeparabilitySection p) := by
    intro X μ s f hμ hs hd hc
    have hm : monadMul p = p ◁ f.inv ≫ f.inv ▷ X ≫ μ ≫ f.hom := by
      rw [hμ, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]
    have hm1 : p ◁ f.hom ≫ monadMul p = f.inv ▷ X ≫ μ ≫ f.hom := by
      rw [hm, whiskerLeft_hom_inv_assoc]
    have hm2 : f.hom ▷ p ≫ monadMul p = X ◁ f.inv ≫ μ ≫ f.hom := by
      rw [hm, ← whisker_exchange_assoc, hom_inv_whiskerRight_assoc]
    have hl : monadMul p ≫ f.inv ≫ s ≫ f.hom ▷ X ≫ p ◁ f.hom =
        p ◁ f.inv ≫ f.inv ▷ X ≫ (μ ≫ s) ≫ f.hom ▷ X ≫ p ◁ f.hom := by
      rw [hm]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    refine ⟨⟨f.inv ≫ s ≫ f.hom ▷ X ≫ p ◁ f.hom, ?_, ?_, ?_⟩⟩
    · rw [Category.assoc, Category.assoc, Category.assoc, hm1, hom_inv_whiskerRight_assoc,
        reassoc_of% hs, Iso.inv_hom_id]
    · rw [hl, hd]
      symm
      calc p ◁ (f.inv ≫ s ≫ f.hom ▷ X ≫ p ◁ f.hom) ≫ (α_ p p p).inv ≫ monadMul p ▷ p
          = p ◁ f.inv ≫ p ◁ s ≫ p ◁ (f.hom ▷ X) ≫ p ◁ (p ◁ f.hom) ≫ (α_ p p p).inv ≫
              monadMul p ▷ p := by
            simp only [whiskerLeft_comp, Category.assoc]
        _ = p ◁ f.inv ≫ p ◁ s ≫ p ◁ (f.hom ▷ X) ≫ (α_ p p X).inv ≫ (p ≫ p) ◁ f.hom ≫
              monadMul p ▷ p := by
            rw [associator_inv_naturality_right_assoc]
        _ = p ◁ f.inv ≫ p ◁ s ≫ p ◁ (f.hom ▷ X) ≫ (α_ p p X).inv ≫ monadMul p ▷ X ≫
              p ◁ f.hom := by
            rw [whisker_exchange (monadMul p) f.hom]
        _ = p ◁ f.inv ≫ p ◁ s ≫ (α_ p X X).inv ≫ (p ◁ f.hom ≫ monadMul p) ▷ X ≫
              p ◁ f.hom := by
            bicategory
        _ = p ◁ f.inv ≫ (p ◁ s ≫ f.inv ▷ (X ≫ X)) ≫ (α_ X X X).inv ≫ μ ▷ X ≫ f.hom ▷ X ≫
              p ◁ f.hom := by
            rw [hm1]
            bicategory
        _ = p ◁ f.inv ≫ (f.inv ▷ X ≫ X ◁ s) ≫ (α_ X X X).inv ≫ μ ▷ X ≫ f.hom ▷ X ≫
              p ◁ f.hom := by
            rw [whisker_exchange f.inv s]
        _ = _ := by simp only [Category.assoc]
    · rw [hl, hc]
      symm
      calc (f.inv ≫ s ≫ f.hom ▷ X ≫ p ◁ f.hom) ▷ p ≫ (α_ p p p).hom ≫ p ◁ monadMul p
          = f.inv ▷ p ≫ s ▷ p ≫ (α_ X X p).hom ≫ f.hom ▷ (X ≫ p) ≫
              p ◁ (f.hom ▷ p ≫ monadMul p) := by
            bicategory
        _ = f.inv ▷ p ≫ s ▷ p ≫ (α_ X X p).hom ≫ X ◁ (f.hom ▷ p ≫ monadMul p) ≫
              f.hom ▷ p := by
            rw [← whisker_exchange f.hom (f.hom ▷ p ≫ monadMul p)]
        _ = f.inv ▷ p ≫ (s ▷ p ≫ (X ≫ X) ◁ f.inv) ≫ (α_ X X X).hom ≫ X ◁ μ ≫
              (X ◁ f.hom ≫ f.hom ▷ p) := by
            rw [hm2]
            bicategory
        _ = f.inv ▷ p ≫ (X ◁ f.inv ≫ s ▷ X) ≫ (α_ X X X).hom ≫ X ◁ μ ≫
              (f.hom ▷ X ≫ p ◁ f.hom) := by
            rw [whisker_exchange s f.inv, whisker_exchange f.hom f.hom]
        _ = (p ◁ f.inv ≫ f.inv ▷ X) ≫ s ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ ≫
              f.hom ▷ X ≫ p ◁ f.hom := by
            rw [whisker_exchange f.inv f.inv]
            simp only [Category.assoc]
        _ = _ := by simp only [Category.assoc]
  have split : ∀ {b : B} (l : a ⟶ b) (r : b ⟶ a) (ε : r ≫ l ⟶ 𝟙 b) (φ : 𝟙 b ⟶ r ≫ l),
      φ ≫ ε = 𝟙 (𝟙 b) →
      let μ := (α_ l r (l ≫ r)).hom ≫ l ◁ (α_ r l r).inv ≫ l ◁ (ε ▷ r) ≫ l ◁ (λ_ r).hom
      let s := l ◁ (λ_ r).inv ≫ l ◁ (φ ▷ r) ≫ l ◁ (α_ r l r).hom ≫ (α_ l r (l ≫ r)).inv
      s ≫ μ = 𝟙 (l ≫ r) ∧ μ ≫ s = (l ≫ r) ◁ s ≫ (α_ _ _ _).inv ≫ μ ▷ (l ≫ r) ∧
        μ ≫ s = s ▷ (l ≫ r) ≫ (α_ _ _ _).hom ≫ (l ≫ r) ◁ μ := by
    intro b l r ε φ hφ μ s
    refine ⟨?_, ?_, ?_⟩
    · calc s ≫ μ = l ◁ ((λ_ r).inv ≫ (φ ≫ ε) ▷ r ≫ (λ_ r).hom) := by bicategory
        _ = 𝟙 (l ≫ r) := by rw [hφ]; bicategory
    · calc μ ≫ s = 𝟙 _ ⊗≫ l ◁ ((ε ▷ 𝟙 b ≫ 𝟙 b ◁ φ) ▷ r) ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ l ◁ (((r ≫ l) ◁ φ ≫ ε ▷ (r ≫ l)) ▷ r) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange ε φ]
        _ = _ := by bicategory
    · calc μ ≫ s = 𝟙 _ ⊗≫ l ◁ ((𝟙 b ◁ ε ≫ φ ▷ 𝟙 b) ▷ r) ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ l ◁ ((φ ▷ (r ≫ l) ≫ (r ≫ l) ◁ ε) ▷ r) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange φ ε]
        _ = _ := by bicategory
  have hS : IsSplitEpi S.splitting.adj.counit := S.isSeparable
  obtain ⟨hs, hd, hc⟩ := split S.l S.r S.splitting.adj.counit (section_ S.splitting.adj.counit)
    (IsSplitEpi.id _)
  exact transport _ _ _ S.splitting.ψ (by simpa only [Category.assoc] using S.splitting.mul_ψ)
    hs hd hc

/-- The isomorphism `ψ : l ≫ r ≅ p` of a separable splitting is an isomorphism of algebras: its
inverse carries the unit of `p` to the unit of the adjunction `l ⊣ r`, and the multiplication
of `p` to the multiplication `l ≫ r ≫ l ≫ r ⟶ l ≫ r` that applies the counit in the middle. -/
theorem separableSplitting_psi_inv_monad {a : B} {p : a ⟶ a} [MonObj p]
    (S : SeparableSplitting p) :
    monadUnit p ≫ S.splitting.ψ.inv = S.splitting.adj.unit ∧
      monadMul p ≫ S.splitting.ψ.inv = p ◁ S.splitting.ψ.inv ≫
        S.splitting.ψ.inv ▷ (S.l ≫ S.r) ≫ (α_ S.l S.r (S.l ≫ S.r)).hom ≫
          S.l ◁ (α_ S.r S.l S.r).inv ≫ S.l ◁ (S.splitting.adj.counit ▷ S.r) ≫
            S.l ◁ (λ_ S.r).hom := by
  refine ⟨?_, ?_⟩
  · rw [← S.splitting.unit_ψ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [← cancel_mono S.splitting.ψ.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, S.splitting.mul_ψ,
      inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]

end SeparableSplittingAgreement
