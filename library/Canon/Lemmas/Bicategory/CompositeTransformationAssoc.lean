/-
Composites of monoidal transformation data satisfy the associativity axiom of a monoidal
transformation, over arbitrary monoidal bicategories.
-/
import Canon.Lemmas.Bicategory.CompositeTransformation

/-!
# The composite of monoidal transformations: the associativity axiom

For monoidal homomorphism data `H₁`, `H₂`, `H₃` between arbitrary monoidal bicategories and
monoidal transformation data `θ : H₁ ⇒ H₂`, `θ' : H₂ ⇒ H₃`, the composite data
`SymBicatGeneral.compMTD θ θ'` satisfy the associativity axiom (MBTA1) as soon as `θ` and `θ'`
do. With the unit axioms of `Canon.Lemmas.Bicategory.CompositeTransformation` this makes the
composite of monoidal transformations a monoidal transformation.

## Main results

* `SymBicatGeneral.AssocAxiomPrism`: the hexagonal prism of (MBTA1) in its unsplit form, over
  plain cells of a bicategory; `AssocAxiomPrism.comp` pastes two commuting prisms.
* `SymBicatGeneral.mbta1_iff_prism`: (MBTA1) of monoidal transformation data, which is stated
  with the split modification `Π : (θ ⊗ 1) ≫ (1 ⊗ θ) ≫ χ̄ ≅ χ ≫ θ`, is the commutation of the
  unsplit prism.
* `SymBicatGeneral.assocNat_comp`, `SymBicatGeneral.tensorNat_vcomp`: the faces of the prism of
  a composite are the pastings of the faces of the factors.
* `SymBicatGeneral.compMTD_mbta1`: (MBTA1) passes to composites.
* `SymBicatGeneral.isMonoidalTransformation_compMTD`: the composite of monoidal transformations
  is a monoidal transformation.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SymBicatGeneral

section Core

variable {C : Type*} [Bicategory C]

/-- The unsplit form of the axiom (MBTA1) over plain cells of a bicategory: the hexagonal prism
with faces `E₁`, `P'`, `N`, `ω₁` on one side and `ω₂`, `A`, `E₂`, `P''` on the other
commutes. -/
def AssocAxiomPrism {O₀ O₄ O₅ O₆ O₇ O₈ R₁ R₂ R₃ V₂ V₃ W₁ : C} {m₃ : O₀ ⟶ O₅} {c₂ : O₅ ⟶ O₆}
    {χ₂' : O₆ ⟶ O₇} {h₂ : O₇ ⟶ O₈} {a₁ : O₀ ⟶ R₁} {d₁ : R₁ ⟶ R₂} {χ₁'' : R₂ ⟶ R₃}
    {k : R₃ ⟶ O₈} {c₁ : O₀ ⟶ V₂} {m₁₂ : V₂ ⟶ O₆} {χ₁' : V₂ ⟶ V₃} {n : V₃ ⟶ O₇} {h₁ : V₃ ⟶ R₃}
    {a₂ : O₅ ⟶ O₄} {d₂ : O₄ ⟶ W₁} {χ₂'' : W₁ ⟶ O₈} {m₃' : R₁ ⟶ O₄} {m₂₃ : R₂ ⟶ W₁}
    (E₁ : m₃ ≫ c₂ ≅ c₁ ≫ m₁₂) (P' : m₁₂ ≫ χ₂' ≅ χ₁' ≫ n) (N : h₁ ≫ k ≅ n ≫ h₂)
    (ω₁ : c₁ ≫ χ₁' ≫ h₁ ≅ a₁ ≫ d₁ ≫ χ₁'') (ω₂ : c₂ ≫ χ₂' ≫ h₂ ≅ a₂ ≫ d₂ ≫ χ₂'')
    (A : m₃ ≫ a₂ ≅ a₁ ≫ m₃') (E₂ : m₃' ≫ d₂ ≅ d₁ ≫ m₂₃) (P'' : m₂₃ ≫ χ₂'' ≅ χ₁'' ≫ k) :
    Prop :=
  (α_ m₃ c₂ (χ₂' ≫ h₂)).inv ≫ E₁.hom ▷ (χ₂' ≫ h₂) ≫ (α_ c₁ m₁₂ (χ₂' ≫ h₂)).hom ≫
      c₁ ◁ ((α_ m₁₂ χ₂' h₂).inv ≫ P'.hom ▷ h₂ ≫ (α_ χ₁' n h₂).hom ≫ χ₁' ◁ N.inv ≫
        (α_ χ₁' h₁ k).inv) ≫
      (α_ c₁ (χ₁' ≫ h₁) k).inv ≫ ω₁.hom ▷ k ≫ (α_ a₁ (d₁ ≫ χ₁'') k).hom ≫
      a₁ ◁ (α_ d₁ χ₁'' k).hom =
    m₃ ◁ ω₂.hom ≫ (α_ m₃ a₂ (d₂ ≫ χ₂'')).inv ≫ A.hom ▷ (d₂ ≫ χ₂'') ≫
      (α_ a₁ m₃' (d₂ ≫ χ₂'')).hom ≫
      a₁ ◁ ((α_ m₃' d₂ χ₂'').inv ≫ E₂.hom ▷ χ₂'' ≫ (α_ d₁ m₂₃ χ₂'').hom ≫ d₁ ◁ P''.hom)

/-- Two commuting hexagonal prisms paste to a commuting hexagonal prism. -/
theorem AssocAxiomPrism.comp {O₀ O₄ O₅ O₆ O₇ O₈ R₁ R₂ R₃ V₂ V₃ W₁ : C}
    {O₄' O₅' O₆' O₇' O₈' W₁' : C}
    {m₃ : O₀ ⟶ O₅} {c₂ : O₅ ⟶ O₆}
    {χ₂' : O₆ ⟶ O₇} {h₂ : O₇ ⟶ O₈} {a₁ : O₀ ⟶ R₁} {d₁ : R₁ ⟶ R₂} {χ₁'' : R₂ ⟶ R₃}
    {k : R₃ ⟶ O₈} {c₁ : O₀ ⟶ V₂} {m₁₂ : V₂ ⟶ O₆} {χ₁' : V₂ ⟶ V₃} {n : V₃ ⟶ O₇} {h₁ : V₃ ⟶ R₃}
    {a₂ : O₅ ⟶ O₄} {d₂ : O₄ ⟶ W₁} {χ₂'' : W₁ ⟶ O₈} {m₃' : R₁ ⟶ O₄} {m₂₃ : R₂ ⟶ W₁}
    {E₁ : m₃ ≫ c₂ ≅ c₁ ≫ m₁₂} {P' : m₁₂ ≫ χ₂' ≅ χ₁' ≫ n} {N : h₁ ≫ k ≅ n ≫ h₂}
    {ω₁ : c₁ ≫ χ₁' ≫ h₁ ≅ a₁ ≫ d₁ ≫ χ₁''} {ω₂ : c₂ ≫ χ₂' ≫ h₂ ≅ a₂ ≫ d₂ ≫ χ₂''}
    {A : m₃ ≫ a₂ ≅ a₁ ≫ m₃'} {E₂ : m₃' ≫ d₂ ≅ d₁ ≫ m₂₃} {P'' : m₂₃ ≫ χ₂'' ≅ χ₁'' ≫ k}
    {l₃ : O₅ ⟶ O₅'} {c₃ : O₅' ⟶ O₆'} {χ₃' : O₆' ⟶ O₇'} {h₃ : O₇' ⟶ O₈'} {k' : O₈ ⟶ O₈'}
    {l₁₂ : O₆ ⟶ O₆'} {n' : O₇ ⟶ O₇'} {a₃ : O₅' ⟶ O₄'} {d₃ : O₄' ⟶ W₁'} {χ₃'' : W₁' ⟶ O₈'}
    {l₃' : O₄ ⟶ O₄'} {l₂₃ : W₁ ⟶ W₁'}
    {F₁ : l₃ ≫ c₃ ≅ c₂ ≫ l₁₂} {Q' : l₁₂ ≫ χ₃' ≅ χ₂' ≫ n'} {N' : h₂ ≫ k' ≅ n' ≫ h₃}
    {ω₃ : c₃ ≫ χ₃' ≫ h₃ ≅ a₃ ≫ d₃ ≫ χ₃''}
    {B : l₃ ≫ a₃ ≅ a₂ ≫ l₃'} {F₂ : l₃' ≫ d₃ ≅ d₂ ≫ l₂₃} {Q'' : l₂₃ ≫ χ₃'' ≅ χ₂'' ≫ k'}
    (h : AssocAxiomPrism E₁ P' N ω₁ ω₂ A E₂ P'') (h' : AssocAxiomPrism F₁ Q' N' ω₂ ω₃ B F₂ Q'')
    {mc₃ : O₀ ⟶ O₅'} {mc₁₂ : V₂ ⟶ O₆'} {mc₃' : R₁ ⟶ O₄'} {mc₂₃ : R₂ ⟶ W₁'}
    (τ₃ : m₃ ≫ l₃ ≅ mc₃) (τ₁₂ : m₁₂ ≫ l₁₂ ≅ mc₁₂) (τ₃' : m₃' ≫ l₃' ≅ mc₃')
    (τ₂₃ : m₂₃ ≫ l₂₃ ≅ mc₂₃) :
    AssocAxiomPrism
      (whiskerRightIso τ₃.symm c₃ ≪≫ α_ m₃ l₃ c₃ ≪≫ whiskerLeftIso m₃ F₁ ≪≫
        (α_ m₃ c₂ l₁₂).symm ≪≫ whiskerRightIso E₁ l₁₂ ≪≫ α_ c₁ m₁₂ l₁₂ ≪≫ whiskerLeftIso c₁ τ₁₂)
      (whiskerRightIso τ₁₂.symm χ₃' ≪≫ α_ m₁₂ l₁₂ χ₃' ≪≫ whiskerLeftIso m₁₂ Q' ≪≫
        (α_ m₁₂ χ₂' n').symm ≪≫ whiskerRightIso P' n' ≪≫ α_ χ₁' n n')
      (pasteNat N N') ω₁ ω₃
      (whiskerRightIso τ₃.symm a₃ ≪≫ α_ m₃ l₃ a₃ ≪≫ whiskerLeftIso m₃ B ≪≫
        (α_ m₃ a₂ l₃').symm ≪≫ whiskerRightIso A l₃' ≪≫ α_ a₁ m₃' l₃' ≪≫ whiskerLeftIso a₁ τ₃')
      (whiskerRightIso τ₃'.symm d₃ ≪≫ α_ m₃' l₃' d₃ ≪≫ whiskerLeftIso m₃' F₂ ≪≫
        (α_ m₃' d₂ l₂₃).symm ≪≫ whiskerRightIso E₂ l₂₃ ≪≫ α_ d₁ m₂₃ l₂₃ ≪≫ whiskerLeftIso d₁ τ₂₃)
      (whiskerRightIso τ₂₃.symm χ₃'' ≪≫ α_ m₂₃ l₂₃ χ₃'' ≪≫ whiskerLeftIso m₂₃ Q'' ≪≫
        (α_ m₂₃ χ₂'' k').symm ≪≫ whiskerRightIso P'' k' ≪≫ α_ χ₁'' k k') := by
  unfold AssocAxiomPrism at h h' ⊢
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc]
  have hR : mc₃ ◁ ω₃.hom ≫ (α_ mc₃ a₃ (d₃ ≫ χ₃'')).inv ≫
        (τ₃.inv ▷ a₃ ≫ (α_ m₃ l₃ a₃).hom ≫ m₃ ◁ B.hom ≫ (α_ m₃ a₂ l₃').inv ≫ A.hom ▷ l₃' ≫
          (α_ a₁ m₃' l₃').hom ≫ a₁ ◁ τ₃'.hom) ▷ (d₃ ≫ χ₃'') ≫
        (α_ a₁ mc₃' (d₃ ≫ χ₃'')).hom ≫
        a₁ ◁ ((α_ mc₃' d₃ χ₃'').inv ≫
          (τ₃'.inv ▷ d₃ ≫ (α_ m₃' l₃' d₃).hom ≫ m₃' ◁ F₂.hom ≫ (α_ m₃' d₂ l₂₃).inv ≫
            E₂.hom ▷ l₂₃ ≫ (α_ d₁ m₂₃ l₂₃).hom ≫ d₁ ◁ τ₂₃.hom) ▷ χ₃'' ≫
          (α_ d₁ mc₂₃ χ₃'').hom ≫
          d₁ ◁ (τ₂₃.inv ▷ χ₃'' ≫ (α_ m₂₃ l₂₃ χ₃'').hom ≫ m₂₃ ◁ Q''.hom ≫
            (α_ m₂₃ χ₂'' k').inv ≫ P''.hom ▷ k' ≫ (α_ χ₁'' k k').hom)) =
      𝟙 _ ⊗≫ mc₃ ◁ ω₃.hom ⊗≫ τ₃.inv ▷ (a₃ ≫ d₃ ≫ χ₃'') ⊗≫ m₃ ◁ B.hom ▷ (d₃ ≫ χ₃'') ⊗≫
        A.hom ▷ (l₃' ≫ d₃ ≫ χ₃'') ⊗≫ a₁ ◁ ((τ₃'.hom ≫ τ₃'.inv) ▷ (d₃ ≫ χ₃'')) ⊗≫
        a₁ ◁ m₃' ◁ F₂.hom ▷ χ₃'' ⊗≫ a₁ ◁ E₂.hom ▷ (l₂₃ ≫ χ₃'') ⊗≫
        a₁ ◁ d₁ ◁ ((τ₂₃.hom ≫ τ₂₃.inv) ▷ χ₃'') ⊗≫ a₁ ◁ d₁ ◁ m₂₃ ◁ Q''.hom ⊗≫
        a₁ ◁ d₁ ◁ P''.hom ▷ k' ⊗≫ 𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k ≫ k') := by
    bicategory
  rw [hR]
  calc _ = 𝟙 _ ⊗≫ τ₃.inv ▷ (c₃ ≫ χ₃' ≫ h₃) ⊗≫ m₃ ◁ F₁.hom ▷ (χ₃' ≫ h₃) ⊗≫
          E₁.hom ▷ (l₁₂ ≫ χ₃' ≫ h₃) ⊗≫ c₁ ◁ ((τ₁₂.hom ≫ τ₁₂.inv) ▷ (χ₃' ≫ h₃)) ⊗≫
          c₁ ◁ m₁₂ ◁ Q'.hom ▷ h₃ ⊗≫ c₁ ◁ (P'.hom ▷ (n' ≫ h₃) ≫ (χ₁' ≫ n) ◁ N'.inv) ⊗≫
          c₁ ◁ χ₁' ◁ N.inv ▷ k' ⊗≫ ω₁.hom ▷ (k ≫ k') ⊗≫ 𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k ≫ k') := by
        bicategory
    _ = 𝟙 _ ⊗≫ τ₃.inv ▷ (c₃ ≫ χ₃' ≫ h₃) ⊗≫ m₃ ◁ F₁.hom ▷ (χ₃' ≫ h₃) ⊗≫
          (E₁.hom ▷ (l₁₂ ≫ χ₃' ≫ h₃) ≫ (c₁ ≫ m₁₂) ◁ ((α_ l₁₂ χ₃' h₃).inv ≫ Q'.hom ▷ h₃ ≫
            (α_ χ₂' n' h₃).hom ≫ χ₂' ◁ N'.inv)) ⊗≫ c₁ ◁ P'.hom ▷ (h₂ ≫ k') ⊗≫
          c₁ ◁ χ₁' ◁ N.inv ▷ k' ⊗≫ ω₁.hom ▷ (k ≫ k') ⊗≫ 𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k ≫ k') := by
        rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id, ← whisker_exchange P'.hom N'.inv]
        bicategory
    _ = 𝟙 _ ⊗≫ τ₃.inv ▷ (c₃ ≫ χ₃' ≫ h₃) ⊗≫
          m₃ ◁ ((α_ l₃ c₃ (χ₃' ≫ h₃)).inv ≫ F₁.hom ▷ (χ₃' ≫ h₃) ≫ (α_ c₂ l₁₂ (χ₃' ≫ h₃)).hom ≫
            c₂ ◁ ((α_ l₁₂ χ₃' h₃).inv ≫ Q'.hom ▷ h₃ ≫ (α_ χ₂' n' h₃).hom ≫ χ₂' ◁ N'.inv ≫
              (α_ χ₂' h₂ k').inv) ≫ (α_ c₂ (χ₂' ≫ h₂) k').inv) ⊗≫
          ((α_ m₃ c₂ (χ₂' ≫ h₂)).inv ≫ E₁.hom ▷ (χ₂' ≫ h₂) ≫ (α_ c₁ m₁₂ (χ₂' ≫ h₂)).hom ≫
            c₁ ◁ ((α_ m₁₂ χ₂' h₂).inv ≫ P'.hom ▷ h₂ ≫ (α_ χ₁' n h₂).hom ≫ χ₁' ◁ N.inv ≫
              (α_ χ₁' h₁ k).inv) ≫
            (α_ c₁ (χ₁' ≫ h₁) k).inv ≫ ω₁.hom ▷ k ≫ (α_ a₁ (d₁ ≫ χ₁'') k).hom ≫
            a₁ ◁ (α_ d₁ χ₁'' k).hom) ▷ k' ⊗≫ 𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k ≫ k') := by
        rw [← whisker_exchange E₁.hom]
        bicategory
    _ = 𝟙 _ ⊗≫ τ₃.inv ▷ (c₃ ≫ χ₃' ≫ h₃) ⊗≫
          m₃ ◁ ((α_ l₃ c₃ (χ₃' ≫ h₃)).inv ≫ F₁.hom ▷ (χ₃' ≫ h₃) ≫ (α_ c₂ l₁₂ (χ₃' ≫ h₃)).hom ≫
            c₂ ◁ ((α_ l₁₂ χ₃' h₃).inv ≫ Q'.hom ▷ h₃ ≫ (α_ χ₂' n' h₃).hom ≫ χ₂' ◁ N'.inv ≫
              (α_ χ₂' h₂ k').inv) ≫
            (α_ c₂ (χ₂' ≫ h₂) k').inv ≫ ω₂.hom ▷ k' ≫ (α_ a₂ (d₂ ≫ χ₂'') k').hom ≫
            a₂ ◁ (α_ d₂ χ₂'' k').hom) ⊗≫
          A.hom ▷ (d₂ ≫ χ₂'' ≫ k') ⊗≫ a₁ ◁ E₂.hom ▷ (χ₂'' ≫ k') ⊗≫ a₁ ◁ d₁ ◁ P''.hom ▷ k' ⊗≫
          𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k ≫ k') := by
        rw [h]
        bicategory
    _ = 𝟙 _ ⊗≫ (τ₃.inv ▷ (c₃ ≫ χ₃' ≫ h₃) ≫ (m₃ ≫ l₃) ◁ ω₃.hom) ⊗≫
          m₃ ◁ B.hom ▷ (d₃ ≫ χ₃'') ⊗≫
          ((m₃ ≫ a₂) ◁ ((α_ l₃' d₃ χ₃'').inv ≫ F₂.hom ▷ χ₃'' ≫ (α_ d₂ l₂₃ χ₃'').hom ≫
            d₂ ◁ Q''.hom) ≫ A.hom ▷ (d₂ ≫ χ₂'' ≫ k')) ⊗≫
          a₁ ◁ E₂.hom ▷ (χ₂'' ≫ k') ⊗≫ a₁ ◁ d₁ ◁ P''.hom ▷ k' ⊗≫
          𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k ≫ k') := by
        rw [h']
        bicategory
    _ = 𝟙 _ ⊗≫ mc₃ ◁ ω₃.hom ⊗≫ τ₃.inv ▷ (a₃ ≫ d₃ ≫ χ₃'') ⊗≫ m₃ ◁ B.hom ▷ (d₃ ≫ χ₃'') ⊗≫
          A.hom ▷ (l₃' ≫ d₃ ≫ χ₃'') ⊗≫ a₁ ◁ m₃' ◁ F₂.hom ▷ χ₃'' ⊗≫
          a₁ ◁ ((m₃' ≫ d₂) ◁ Q''.hom ≫ E₂.hom ▷ (χ₂'' ≫ k')) ⊗≫ a₁ ◁ d₁ ◁ P''.hom ▷ k' ⊗≫
          𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k ≫ k') := by
        rw [← whisker_exchange τ₃.inv ω₃.hom, whisker_exchange A.hom]
        bicategory
    _ = _ := by
        rw [whisker_exchange E₂.hom Q''.hom, Iso.hom_inv_id, Iso.hom_inv_id, id_whiskerRight,
          id_whiskerRight, whiskerLeft_id, whiskerLeft_id, whiskerLeft_id]
        bicategory

/-- The prism only depends on its faces: transport along equalities of three of them. -/
theorem AssocAxiomPrism.congr {C : Type*} [Bicategory C]
    {O₀ O₄ O₅ O₆ O₇ O₈ R₁ R₂ R₃ V₂ V₃ W₁ : C} {m₃ : O₀ ⟶ O₅} {c₂ : O₅ ⟶ O₆}
    {χ₂' : O₆ ⟶ O₇} {h₂ : O₇ ⟶ O₈} {a₁ : O₀ ⟶ R₁} {d₁ : R₁ ⟶ R₂} {χ₁'' : R₂ ⟶ R₃}
    {k : R₃ ⟶ O₈} {c₁ : O₀ ⟶ V₂} {m₁₂ : V₂ ⟶ O₆} {χ₁' : V₂ ⟶ V₃} {n : V₃ ⟶ O₇} {h₁ : V₃ ⟶ R₃}
    {a₂ : O₅ ⟶ O₄} {d₂ : O₄ ⟶ W₁} {χ₂'' : W₁ ⟶ O₈} {m₃' : R₁ ⟶ O₄} {m₂₃ : R₂ ⟶ W₁}
    {E₁ E₁' : m₃ ≫ c₂ ≅ c₁ ≫ m₁₂} {P' : m₁₂ ≫ χ₂' ≅ χ₁' ≫ n} {N : h₁ ≫ k ≅ n ≫ h₂}
    {ω₁ : c₁ ≫ χ₁' ≫ h₁ ≅ a₁ ≫ d₁ ≫ χ₁''} {ω₂ : c₂ ≫ χ₂' ≫ h₂ ≅ a₂ ≫ d₂ ≫ χ₂''}
    {A A' : m₃ ≫ a₂ ≅ a₁ ≫ m₃'} {E₂ E₂' : m₃' ≫ d₂ ≅ d₁ ≫ m₂₃} {P'' : m₂₃ ≫ χ₂'' ≅ χ₁'' ≫ k}
    (hE₁ : E₁ = E₁') (hA : A = A') (hE₂ : E₂ = E₂')
    (h : AssocAxiomPrism E₁ P' N ω₁ ω₂ A E₂ P'') : AssocAxiomPrism E₁' P' N ω₁ ω₂ A' E₂' P'' := by
  subst hE₁ hA hE₂
  exact h

/-- (MBTA1) over plain cells is the commutation of the unsplit hexagonal prism. The cells
`AN₁`, `AN₂`, `AN₃` are the squares of the associator at one transformation each, `η`, `ε` the
unit and counit of the associator, `F₈`, `F₁₆` the interchange squares, `T₁₂`, `T₂₃` the
tensors of the split `Π` with an identity, `sP'`, `sP''` merge the legs of a split tensor, and
`J`, `J'` merge the three legs of the triple tensors `m₃`, `m₃'`. -/
theorem core_mbta1_iff {O₀ O₁ O₂ O₃ O₄ O₅ O₆ O₇ O₈ R₁ R₂ R₃ V₁ V₂ V₃ W₁ W₂ W₃ : C}
    {s₁ : O₀ ⟶ O₁} {s₂ : O₁ ⟶ O₂} {a₂₂₁ : O₂ ⟶ O₃} {s₃ : O₃ ⟶ O₄} {ai : O₄ ⟶ O₅}
    {c₂ : O₅ ⟶ O₆} {χ₂' : O₆ ⟶ O₇} {h₂ : O₇ ⟶ O₈} {a₁ : O₀ ⟶ R₁} {d₁ : R₁ ⟶ R₂}
    {χ₁'' : R₂ ⟶ R₃} {k : R₃ ⟶ O₈} {s₃' : O₂ ⟶ O₅} {a₂₂₂ : O₅ ⟶ O₄} {c₂' : O₂ ⟶ V₁}
    {s₃'' : V₁ ⟶ O₆} {c₁ : O₀ ⟶ V₂} {s₁₂ : V₂ ⟶ V₁} {χ₁' : V₂ ⟶ V₃} {n : V₃ ⟶ O₇}
    {h₁ : V₃ ⟶ R₃} {d₂ : O₄ ⟶ W₁} {χ₂'' : W₁ ⟶ O₈} {a₂₁₁ : O₁ ⟶ W₂} {s₂' : W₂ ⟶ O₃}
    {d₁' : W₂ ⟶ W₃} {s₂₃ : W₃ ⟶ W₁} {s₁' : R₁ ⟶ W₂} {s₁'' : R₂ ⟶ W₃} {m₃ : O₀ ⟶ O₅}
    {m₁₂ : V₂ ⟶ O₆} {m₃' : R₁ ⟶ O₄} {m₂₃ : R₂ ⟶ W₁}
    (AN₃ : s₃' ≫ a₂₂₂ ≅ a₂₂₁ ≫ s₃) (η : 𝟙 O₅ ≅ a₂₂₂ ≫ ai) (ε : ai ≫ a₂₂₂ ≅ 𝟙 O₄)
    (htri : leftZigzag η.hom ε.hom = (λ_ a₂₂₂).hom ≫ (ρ_ a₂₂₂).inv)
    (F₈ : s₃' ≫ c₂ ≅ c₂' ≫ s₃'') (T₁₂ : s₁ ≫ s₂ ≫ c₂' ≅ c₁ ≫ s₁₂) (sP' : s₁₂ ≫ s₃'' ≅ m₁₂)
    (P' : m₁₂ ≫ χ₂' ≅ χ₁' ≫ n) (N : h₁ ≫ k ≅ n ≫ h₂) (ω₁ : c₁ ≫ χ₁' ≫ h₁ ≅ a₁ ≫ d₁ ≫ χ₁'')
    (ω₂ : c₂ ≫ χ₂' ≫ h₂ ≅ a₂₂₂ ≫ d₂ ≫ χ₂'') (AN₂ : s₂ ≫ a₂₂₁ ≅ a₂₁₁ ≫ s₂')
    (T₂₃ : s₂' ≫ s₃ ≫ d₂ ≅ d₁' ≫ s₂₃) (AN₁ : s₁ ≫ a₂₁₁ ≅ a₁ ≫ s₁')
    (F₁₆ : s₁' ≫ d₁' ≅ d₁ ≫ s₁'') (sP'' : s₁'' ≫ s₂₃ ≅ m₂₃) (P'' : m₂₃ ≫ χ₂'' ≅ χ₁'' ≫ k)
    (J : s₁ ≫ s₂ ≫ s₃' ≅ m₃) (J' : s₁' ≫ s₂' ≫ s₃ ≅ m₃') (E₁ : m₃ ≫ c₂ ≅ c₁ ≫ m₁₂)
    (A : m₃ ≫ a₂₂₂ ≅ a₁ ≫ m₃') (E₂ : m₃' ≫ d₂ ≅ d₁ ≫ m₂₃)
    (hA1 : s₁ ◁ s₂ ◁ F₈.hom ≫ s₁ ◁ (α_ s₂ c₂' s₃'').inv ≫ (α_ s₁ (s₂ ≫ c₂') s₃'').inv ≫
        T₁₂.hom ▷ s₃'' ≫ (α_ c₁ s₁₂ s₃'').hom ≫ c₁ ◁ sP'.hom =
      s₁ ◁ (α_ s₂ s₃' c₂).inv ≫ (α_ s₁ (s₂ ≫ s₃') c₂).inv ≫ J.hom ▷ c₂ ≫ E₁.hom)
    (hB2 : s₁' ◁ T₂₃.hom ≫ (α_ s₁' d₁' s₂₃).inv ≫ F₁₆.hom ▷ s₂₃ ≫ (α_ d₁ s₁'' s₂₃).hom ≫
        d₁ ◁ sP''.hom =
      s₁' ◁ (α_ s₂' s₃ d₂).inv ≫ (α_ s₁' (s₂' ≫ s₃) d₂).inv ≫ J'.hom ▷ d₂ ≫ E₂.hom)
    (hB1 : s₁ ◁ s₂ ◁ AN₃.hom ≫ s₁ ◁ (α_ s₂ a₂₂₁ s₃).inv ≫ s₁ ◁ AN₂.hom ▷ s₃ ≫
        s₁ ◁ (α_ a₂₁₁ s₂' s₃).hom ≫ (α_ s₁ a₂₁₁ (s₂' ≫ s₃)).inv ≫ AN₁.hom ▷ (s₂' ≫ s₃) ≫
        (α_ a₁ s₁' (s₂' ≫ s₃)).hom ≫ a₁ ◁ J'.hom =
      s₁ ◁ (α_ s₂ s₃' a₂₂₂).inv ≫ (α_ s₁ (s₂ ≫ s₃') a₂₂₂).inv ≫ J.hom ▷ a₂₂₂ ≫ A.hom) :
    (whiskerLeftIso s₁ (whiskerLeftIso s₂ (α_ a₂₂₁ s₃ (ai ≫ c₂ ≫ χ₂' ≫ h₂)).symm) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerRightIso AN₃.symm (ai ≫ c₂ ≫ χ₂' ≫ h₂))) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (α_ s₃' a₂₂₂ (ai ≫ c₂ ≫ χ₂' ≫ h₂))) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso s₃'
          (α_ a₂₂₂ ai (c₂ ≫ χ₂' ≫ h₂)).symm)) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso s₃'
          (whiskerRightIso η.symm (c₂ ≫ χ₂' ≫ h₂)))) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso s₃' (λ_ (c₂ ≫ χ₂' ≫ h₂)))) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (α_ s₃' c₂ (χ₂' ≫ h₂)).symm) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerRightIso F₈ (χ₂' ≫ h₂))) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (α_ c₂' s₃'' (χ₂' ≫ h₂))) ≪≫
        whiskerLeftIso s₁ (α_ s₂ c₂' (s₃'' ≫ χ₂' ≫ h₂)).symm ≪≫
        (α_ s₁ (s₂ ≫ c₂') (s₃'' ≫ χ₂' ≫ h₂)).symm ≪≫
        whiskerRightIso T₁₂ (s₃'' ≫ χ₂' ≫ h₂) ≪≫ α_ c₁ s₁₂ (s₃'' ≫ χ₂' ≫ h₂) ≪≫
        whiskerLeftIso c₁ (whiskerLeftIso s₁₂ (α_ s₃'' χ₂' h₂).symm) ≪≫
        whiskerLeftIso c₁ (α_ s₁₂ (s₃'' ≫ χ₂') h₂).symm ≪≫
        whiskerLeftIso c₁ (whiskerRightIso
          ((α_ s₁₂ s₃'' χ₂').symm ≪≫ whiskerRightIso sP' χ₂' ≪≫ P') h₂) ≪≫
        whiskerLeftIso c₁ (α_ χ₁' n h₂) ≪≫ whiskerLeftIso c₁ (whiskerLeftIso χ₁' N.symm) ≪≫
        whiskerLeftIso c₁ (α_ χ₁' h₁ k).symm ≪≫ (α_ c₁ (χ₁' ≫ h₁) k).symm ≪≫
        whiskerRightIso ω₁ k ≪≫ α_ a₁ (d₁ ≫ χ₁'') k ≪≫ whiskerLeftIso a₁ (α_ d₁ χ₁'' k)).hom =
      (whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso a₂₂₁ (whiskerLeftIso s₃
          (whiskerLeftIso ai ω₂)))) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso a₂₂₁ (whiskerLeftIso s₃
          (α_ ai a₂₂₂ (d₂ ≫ χ₂'')).symm))) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso a₂₂₁ (whiskerLeftIso s₃
          (whiskerRightIso ε (d₂ ≫ χ₂''))))) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso a₂₂₁ (whiskerLeftIso s₃
          (λ_ (d₂ ≫ χ₂''))))) ≪≫
        whiskerLeftIso s₁ (α_ s₂ a₂₂₁ (s₃ ≫ d₂ ≫ χ₂'')).symm ≪≫
        whiskerLeftIso s₁ (whiskerRightIso AN₂ (s₃ ≫ d₂ ≫ χ₂'')) ≪≫
        whiskerLeftIso s₁ (α_ a₂₁₁ s₂' (s₃ ≫ d₂ ≫ χ₂'')) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso a₂₁₁ (whiskerLeftIso s₂' (α_ s₃ d₂ χ₂'').symm)) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso a₂₁₁ (α_ s₂' (s₃ ≫ d₂) χ₂'').symm) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso a₂₁₁ (whiskerRightIso T₂₃ χ₂'')) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso a₂₁₁ (α_ d₁' s₂₃ χ₂'')) ≪≫
        (α_ s₁ a₂₁₁ (d₁' ≫ s₂₃ ≫ χ₂'')).symm ≪≫
        whiskerRightIso AN₁ (d₁' ≫ s₂₃ ≫ χ₂'') ≪≫ α_ a₁ s₁' (d₁' ≫ s₂₃ ≫ χ₂'') ≪≫
        whiskerLeftIso a₁ (α_ s₁' d₁' (s₂₃ ≫ χ₂'')).symm ≪≫
        whiskerLeftIso a₁ (whiskerRightIso F₁₆ (s₂₃ ≫ χ₂'')) ≪≫
        whiskerLeftIso a₁ (α_ d₁ s₁'' (s₂₃ ≫ χ₂'')) ≪≫
        whiskerLeftIso a₁ (whiskerLeftIso d₁
          ((α_ s₁'' s₂₃ χ₂'').symm ≪≫ whiskerRightIso sP'' χ₂'' ≪≫ P''))).hom ↔
    AssocAxiomPrism E₁ P' N ω₁ ω₂ A E₂ P'' := by
  have hk : a₂₂₂ ◁ ε.hom =
      (α_ a₂₂₂ ai a₂₂₂).inv ≫ η.inv ▷ a₂₂₂ ≫ (λ_ a₂₂₂).hom ≫ (ρ_ a₂₂₂).inv := by
    have h₁ : (α_ a₂₂₂ ai a₂₂₂).inv ≫ η.inv ▷ a₂₂₂ ≫ leftZigzag η.hom ε.hom = a₂₂₂ ◁ ε.hom := by
      unfold leftZigzag
      calc _ = 𝟙 _ ⊗≫ (η.inv ▷ a₂₂₂ ≫ η.hom ▷ a₂₂₂) ⊗≫ a₂₂₂ ◁ ε.hom := by bicategory
        _ = _ := by rw [inv_hom_whiskerRight]; bicategory
    rw [← h₁, htri]
  have e₁ : (whiskerLeftIso s₁ (whiskerLeftIso s₂ (α_ a₂₂₁ s₃ (ai ≫ c₂ ≫ χ₂' ≫ h₂)).symm) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerRightIso AN₃.symm (ai ≫ c₂ ≫ χ₂' ≫ h₂))) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (α_ s₃' a₂₂₂ (ai ≫ c₂ ≫ χ₂' ≫ h₂))) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso s₃'
          (α_ a₂₂₂ ai (c₂ ≫ χ₂' ≫ h₂)).symm)) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso s₃'
          (whiskerRightIso η.symm (c₂ ≫ χ₂' ≫ h₂)))) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso s₃' (λ_ (c₂ ≫ χ₂' ≫ h₂)))) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (α_ s₃' c₂ (χ₂' ≫ h₂)).symm) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerRightIso F₈ (χ₂' ≫ h₂))) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (α_ c₂' s₃'' (χ₂' ≫ h₂))) ≪≫
        whiskerLeftIso s₁ (α_ s₂ c₂' (s₃'' ≫ χ₂' ≫ h₂)).symm ≪≫
        (α_ s₁ (s₂ ≫ c₂') (s₃'' ≫ χ₂' ≫ h₂)).symm ≪≫
        whiskerRightIso T₁₂ (s₃'' ≫ χ₂' ≫ h₂) ≪≫ α_ c₁ s₁₂ (s₃'' ≫ χ₂' ≫ h₂) ≪≫
        whiskerLeftIso c₁ (whiskerLeftIso s₁₂ (α_ s₃'' χ₂' h₂).symm) ≪≫
        whiskerLeftIso c₁ (α_ s₁₂ (s₃'' ≫ χ₂') h₂).symm ≪≫
        whiskerLeftIso c₁ (whiskerRightIso
          ((α_ s₁₂ s₃'' χ₂').symm ≪≫ whiskerRightIso sP' χ₂' ≪≫ P') h₂) ≪≫
        whiskerLeftIso c₁ (α_ χ₁' n h₂) ≪≫ whiskerLeftIso c₁ (whiskerLeftIso χ₁' N.symm) ≪≫
        whiskerLeftIso c₁ (α_ χ₁' h₁ k).symm ≪≫ (α_ c₁ (χ₁' ≫ h₁) k).symm ≪≫
        whiskerRightIso ω₁ k ≪≫ α_ a₁ (d₁ ≫ χ₁'') k ≪≫ whiskerLeftIso a₁ (α_ d₁ χ₁'' k)).hom =
      ((α_ s₁ s₂ (a₂₂₁ ≫ s₃ ≫ ai ≫ c₂ ≫ χ₂' ≫ h₂)).inv ≫
        (α_ (s₁ ≫ s₂) a₂₂₁ (s₃ ≫ ai ≫ c₂ ≫ χ₂' ≫ h₂)).inv ≫
        (α_ ((s₁ ≫ s₂) ≫ a₂₂₁) s₃ (ai ≫ c₂ ≫ χ₂' ≫ h₂)).inv ≫
        (α_ (((s₁ ≫ s₂) ≫ a₂₂₁) ≫ s₃) ai (c₂ ≫ χ₂' ≫ h₂)).inv ≫
        ((α_ ((s₁ ≫ s₂) ≫ a₂₂₁) s₃ ai).hom ≫ (α_ (s₁ ≫ s₂) a₂₂₁ (s₃ ≫ ai)).hom ≫
          (α_ s₁ s₂ (a₂₂₁ ≫ s₃ ≫ ai)).hom ≫
          (s₁ ◁ s₂ ◁ ((α_ a₂₂₁ s₃ ai).inv ≫ AN₃.inv ▷ ai ≫ (α_ s₃' a₂₂₂ ai).hom ≫
            s₃' ◁ η.inv ≫ (ρ_ s₃').hom) ≫ J.hom)) ▷ (c₂ ≫ χ₂' ≫ h₂)) ≫
        ((α_ m₃ c₂ (χ₂' ≫ h₂)).inv ≫ E₁.hom ▷ (χ₂' ≫ h₂) ≫ (α_ c₁ m₁₂ (χ₂' ≫ h₂)).hom ≫
          c₁ ◁ ((α_ m₁₂ χ₂' h₂).inv ≫ P'.hom ▷ h₂ ≫ (α_ χ₁' n h₂).hom ≫ χ₁' ◁ N.inv ≫
            (α_ χ₁' h₁ k).inv) ≫
          (α_ c₁ (χ₁' ≫ h₁) k).inv ≫ ω₁.hom ▷ k ≫ (α_ a₁ (d₁ ≫ χ₁'') k).hom ≫
          a₁ ◁ (α_ d₁ χ₁'' k).hom) := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    calc _ = 𝟙 _ ⊗≫ s₁ ◁ s₂ ◁ AN₃.inv ▷ (ai ≫ c₂ ≫ χ₂' ≫ h₂) ⊗≫
            s₁ ◁ s₂ ◁ s₃' ◁ η.inv ▷ (c₂ ≫ χ₂' ≫ h₂) ⊗≫
            (s₁ ◁ s₂ ◁ F₈.hom ≫ s₁ ◁ (α_ s₂ c₂' s₃'').inv ≫ (α_ s₁ (s₂ ≫ c₂') s₃'').inv ≫
        T₁₂.hom ▷ s₃'' ≫ (α_ c₁ s₁₂ s₃'').hom ≫ c₁ ◁ sP'.hom) ▷ (χ₂' ≫ h₂) ⊗≫
            c₁ ◁ P'.hom ▷ h₂ ⊗≫ c₁ ◁ χ₁' ◁ N.inv ⊗≫ ω₁.hom ▷ k ⊗≫
            𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k) := by
          bicategory
      _ = _ := by
          rw [hA1]; bicategory
  have e₂ : (whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso a₂₂₁ (whiskerLeftIso s₃
          (whiskerLeftIso ai ω₂)))) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso a₂₂₁ (whiskerLeftIso s₃
          (α_ ai a₂₂₂ (d₂ ≫ χ₂'')).symm))) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso a₂₂₁ (whiskerLeftIso s₃
          (whiskerRightIso ε (d₂ ≫ χ₂''))))) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso a₂₂₁ (whiskerLeftIso s₃
          (λ_ (d₂ ≫ χ₂''))))) ≪≫
        whiskerLeftIso s₁ (α_ s₂ a₂₂₁ (s₃ ≫ d₂ ≫ χ₂'')).symm ≪≫
        whiskerLeftIso s₁ (whiskerRightIso AN₂ (s₃ ≫ d₂ ≫ χ₂'')) ≪≫
        whiskerLeftIso s₁ (α_ a₂₁₁ s₂' (s₃ ≫ d₂ ≫ χ₂'')) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso a₂₁₁ (whiskerLeftIso s₂' (α_ s₃ d₂ χ₂'').symm)) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso a₂₁₁ (α_ s₂' (s₃ ≫ d₂) χ₂'').symm) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso a₂₁₁ (whiskerRightIso T₂₃ χ₂'')) ≪≫
        whiskerLeftIso s₁ (whiskerLeftIso a₂₁₁ (α_ d₁' s₂₃ χ₂'')) ≪≫
        (α_ s₁ a₂₁₁ (d₁' ≫ s₂₃ ≫ χ₂'')).symm ≪≫
        whiskerRightIso AN₁ (d₁' ≫ s₂₃ ≫ χ₂'') ≪≫ α_ a₁ s₁' (d₁' ≫ s₂₃ ≫ χ₂'') ≪≫
        whiskerLeftIso a₁ (α_ s₁' d₁' (s₂₃ ≫ χ₂'')).symm ≪≫
        whiskerLeftIso a₁ (whiskerRightIso F₁₆ (s₂₃ ≫ χ₂'')) ≪≫
        whiskerLeftIso a₁ (α_ d₁ s₁'' (s₂₃ ≫ χ₂'')) ≪≫
        whiskerLeftIso a₁ (whiskerLeftIso d₁
          ((α_ s₁'' s₂₃ χ₂'').symm ≪≫ whiskerRightIso sP'' χ₂'' ≪≫ P''))).hom =
      ((α_ s₁ s₂ (a₂₂₁ ≫ s₃ ≫ ai ≫ c₂ ≫ χ₂' ≫ h₂)).inv ≫
        (α_ (s₁ ≫ s₂) a₂₂₁ (s₃ ≫ ai ≫ c₂ ≫ χ₂' ≫ h₂)).inv ≫
        (α_ ((s₁ ≫ s₂) ≫ a₂₂₁) s₃ (ai ≫ c₂ ≫ χ₂' ≫ h₂)).inv ≫
        (α_ (((s₁ ≫ s₂) ≫ a₂₂₁) ≫ s₃) ai (c₂ ≫ χ₂' ≫ h₂)).inv ≫
        ((α_ ((s₁ ≫ s₂) ≫ a₂₂₁) s₃ ai).hom ≫ (α_ (s₁ ≫ s₂) a₂₂₁ (s₃ ≫ ai)).hom ≫
          (α_ s₁ s₂ (a₂₂₁ ≫ s₃ ≫ ai)).hom ≫
          (s₁ ◁ s₂ ◁ ((α_ a₂₂₁ s₃ ai).inv ≫ AN₃.inv ▷ ai ≫ (α_ s₃' a₂₂₂ ai).hom ≫
            s₃' ◁ η.inv ≫ (ρ_ s₃').hom) ≫ J.hom)) ▷ (c₂ ≫ χ₂' ≫ h₂)) ≫
        (m₃ ◁ ω₂.hom ≫ (α_ m₃ a₂₂₂ (d₂ ≫ χ₂'')).inv ≫ A.hom ▷ (d₂ ≫ χ₂'') ≫
          (α_ a₁ m₃' (d₂ ≫ χ₂'')).hom ≫
          a₁ ◁ ((α_ m₃' d₂ χ₂'').inv ≫ E₂.hom ▷ χ₂'' ≫ (α_ d₁ m₂₃ χ₂'').hom ≫ d₁ ◁ P''.hom)) := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    calc _ = 𝟙 _ ⊗≫ s₁ ◁ s₂ ◁ a₂₂₁ ◁ s₃ ◁ ai ◁ ω₂.hom ⊗≫
            s₁ ◁ s₂ ◁ a₂₂₁ ◁ s₃ ◁ ε.hom ▷ (d₂ ≫ χ₂'') ⊗≫
            s₁ ◁ AN₂.hom ▷ (s₃ ≫ d₂ ≫ χ₂'') ⊗≫
            ((s₁ ≫ a₂₁₁) ◁ (T₂₃.hom ▷ χ₂'') ≫ AN₁.hom ▷ ((d₁' ≫ s₂₃) ≫ χ₂'')) ⊗≫
            a₁ ◁ F₁₆.hom ▷ (s₂₃ ≫ χ₂'') ⊗≫ a₁ ◁ d₁ ◁ sP''.hom ▷ χ₂'' ⊗≫ a₁ ◁ d₁ ◁ P''.hom ⊗≫
            𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k) := by
          bicategory
      _ = 𝟙 _ ⊗≫ s₁ ◁ s₂ ◁ a₂₂₁ ◁ s₃ ◁ ai ◁ ω₂.hom ⊗≫
            s₁ ◁ s₂ ◁ a₂₂₁ ◁ s₃ ◁ ε.hom ▷ (d₂ ≫ χ₂'') ⊗≫
            s₁ ◁ AN₂.hom ▷ (s₃ ≫ d₂ ≫ χ₂'') ⊗≫ AN₁.hom ▷ (s₂' ≫ s₃ ≫ d₂ ≫ χ₂'') ⊗≫
            a₁ ◁ (s₁' ◁ T₂₃.hom ≫ (α_ s₁' d₁' s₂₃).inv ≫ F₁₆.hom ▷ s₂₃ ≫ (α_ d₁ s₁'' s₂₃).hom ≫
              d₁ ◁ sP''.hom) ▷ χ₂'' ⊗≫
            a₁ ◁ d₁ ◁ P''.hom ⊗≫ 𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k) := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ s₁ ◁ s₂ ◁ a₂₂₁ ◁ s₃ ◁ ai ◁ ω₂.hom ⊗≫
            s₁ ◁ s₂ ◁ a₂₂₁ ◁ s₃ ◁ ε.hom ▷ (d₂ ≫ χ₂'') ⊗≫
            s₁ ◁ s₂ ◁ (AN₃.inv ≫ AN₃.hom) ▷ (d₂ ≫ χ₂'') ⊗≫
            s₁ ◁ AN₂.hom ▷ (s₃ ≫ d₂ ≫ χ₂'') ⊗≫ AN₁.hom ▷ (s₂' ≫ s₃ ≫ d₂ ≫ χ₂'') ⊗≫
            a₁ ◁ J'.hom ▷ (d₂ ≫ χ₂'') ⊗≫ a₁ ◁ E₂.hom ▷ χ₂'' ⊗≫ a₁ ◁ d₁ ◁ P''.hom ⊗≫
            𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k) := by
          rw [hB2, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, whiskerLeft_id]; bicategory
      _ = 𝟙 _ ⊗≫ s₁ ◁ s₂ ◁ a₂₂₁ ◁ s₃ ◁ ai ◁ ω₂.hom ⊗≫
            s₁ ◁ s₂ ◁ ((a₂₂₁ ≫ s₃) ◁ ε.hom ≫ AN₃.inv ▷ 𝟙 O₄) ▷ (d₂ ≫ χ₂'') ⊗≫
            (s₁ ◁ s₂ ◁ AN₃.hom ≫ s₁ ◁ (α_ s₂ a₂₂₁ s₃).inv ≫ s₁ ◁ AN₂.hom ▷ s₃ ≫
              s₁ ◁ (α_ a₂₁₁ s₂' s₃).hom ≫ (α_ s₁ a₂₁₁ (s₂' ≫ s₃)).inv ≫
              AN₁.hom ▷ (s₂' ≫ s₃) ≫ (α_ a₁ s₁' (s₂' ≫ s₃)).hom ≫ a₁ ◁ J'.hom) ▷ (d₂ ≫ χ₂'') ⊗≫
            a₁ ◁ E₂.hom ▷ χ₂'' ⊗≫ a₁ ◁ d₁ ◁ P''.hom ⊗≫
            𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k) := by
          bicategory
      _ = 𝟙 _ ⊗≫ s₁ ◁ s₂ ◁ a₂₂₁ ◁ s₃ ◁ ai ◁ ω₂.hom ⊗≫
            s₁ ◁ s₂ ◁ AN₃.inv ▷ (ai ≫ a₂₂₂ ≫ d₂ ≫ χ₂'') ⊗≫
            s₁ ◁ s₂ ◁ s₃' ◁ (a₂₂₂ ◁ ε.hom) ▷ (d₂ ≫ χ₂'') ⊗≫ J.hom ▷ (a₂₂₂ ≫ d₂ ≫ χ₂'') ⊗≫
            A.hom ▷ (d₂ ≫ χ₂'') ⊗≫ a₁ ◁ E₂.hom ▷ χ₂'' ⊗≫ a₁ ◁ d₁ ◁ P''.hom ⊗≫
            𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k) := by
          rw [whisker_exchange, hB1]; bicategory
      _ = 𝟙 _ ⊗≫ ((s₁ ≫ s₂ ≫ a₂₂₁ ≫ s₃ ≫ ai) ◁ ω₂.hom ≫
              (s₁ ◁ s₂ ◁ ((α_ a₂₂₁ s₃ ai).inv ≫ AN₃.inv ▷ ai ≫ (α_ s₃' a₂₂₂ ai).hom ≫ s₃' ◁ η.inv ≫
              (ρ_ s₃').hom) ≫ J.hom) ▷ (a₂₂₂ ≫ d₂ ≫ χ₂'')) ⊗≫
            A.hom ▷ (d₂ ≫ χ₂'') ⊗≫ a₁ ◁ E₂.hom ▷ χ₂'' ⊗≫ a₁ ◁ d₁ ◁ P''.hom ⊗≫
            𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k) := by
          rw [hk]; bicategory
      _ = _ := by
          rw [whisker_exchange]; bicategory
  rw [e₁, e₂, cancel_epi]
  rfl

end Core

section Tensor

/-- A pseudofunctor carries an equation between two pastings on four composable 1-cells to the
equation of the pasted images (first shape). -/
theorem map₂_four {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D) {a b c d e v w : C}
    {f₁ : a ⟶ b} {f₂ : b ⟶ c} {f₃ : c ⟶ d} {f₄ : d ⟶ e} {g₃ : c ⟶ v} {g₄ : v ⟶ e}
    {k₁ : a ⟶ w} {k₂ : w ⟶ v} {e₁ : a ⟶ d} {e₂ : w ⟶ e}
    (y₈ : f₃ ≫ f₄ ⟶ g₃ ≫ g₄) (y₁₂ : f₁ ≫ f₂ ≫ g₃ ⟶ k₁ ≫ k₂) (z : k₂ ≫ g₄ ⟶ e₂)
    (yJ : f₁ ≫ f₂ ≫ f₃ ⟶ e₁) (yE : e₁ ≫ f₄ ⟶ k₁ ≫ e₂)
    (hyp : f₁ ◁ f₂ ◁ y₈ ≫ f₁ ◁ (α_ f₂ g₃ g₄).inv ≫ (α_ f₁ (f₂ ≫ g₃) g₄).inv ≫ y₁₂ ▷ g₄ ≫
        (α_ k₁ k₂ g₄).hom ≫ k₁ ◁ z =
      f₁ ◁ (α_ f₂ f₃ f₄).inv ≫ (α_ f₁ (f₂ ≫ f₃) f₄).inv ≫ yJ ▷ f₄ ≫ yE) :
    T.map f₁ ◁ T.map f₂ ◁ ((T.mapComp f₃ f₄).inv ≫ T.map₂ y₈ ≫ (T.mapComp g₃ g₄).hom) ≫
        T.map f₁ ◁ (α_ (T.map f₂) (T.map g₃) (T.map g₄)).inv ≫
        (α_ (T.map f₁) (T.map f₂ ≫ T.map g₃) (T.map g₄)).inv ≫
        (T.map f₁ ◁ (T.mapComp f₂ g₃).inv ≫ (T.mapComp f₁ (f₂ ≫ g₃)).inv ≫ T.map₂ y₁₂ ≫
          (T.mapComp k₁ k₂).hom) ▷ T.map g₄ ≫
        (α_ (T.map k₁) (T.map k₂) (T.map g₄)).hom ≫
        T.map k₁ ◁ ((T.mapComp k₂ g₄).inv ≫ T.map₂ z) =
      T.map f₁ ◁ (α_ (T.map f₂) (T.map f₃) (T.map f₄)).inv ≫
        (α_ (T.map f₁) (T.map f₂ ≫ T.map f₃) (T.map f₄)).inv ≫
        (T.map f₁ ◁ (T.mapComp f₂ f₃).inv ≫ (T.mapComp f₁ (f₂ ≫ f₃)).inv ≫ T.map₂ yJ) ▷
          T.map f₄ ≫
        (T.mapComp e₁ f₄).inv ≫ T.map₂ yE ≫ (T.mapComp k₁ e₂).hom := by
  have := congrArg T.map₂ hyp
  simp only [PrelaxFunctor.map₂_comp, aux2_map₂_associator_inv, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_associator, Category.assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_comp, whiskerLeft_inv_hom_assoc] at this
  have hc : T.map f₁ ◁ T.map f₂ ◁ (T.mapComp f₃ f₄).hom ≫
      T.map f₁ ◁ T.map f₂ ◁ (T.mapComp f₃ f₄).inv = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id]
  rw [← cancel_mono (T.mapComp k₁ e₂).inv,
    ← cancel_epi (T.map f₁ ◁ T.map f₂ ◁ (T.mapComp f₃ f₄).hom),
    ← cancel_epi (T.map f₁ ◁ (T.mapComp f₂ (f₃ ≫ f₄)).hom),
    ← cancel_epi (T.mapComp f₁ (f₂ ≫ f₃ ≫ f₄)).hom]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, reassoc_of% hc, whisker_assoc, Iso.inv_hom_id_assoc]
  exact this

/-- A pseudofunctor carries an equation between two pastings on four composable 1-cells to the
equation of the pasted images (second shape). -/
theorem map₂_four' {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D) {a b c d e v w : C}
    {f₁ : a ⟶ b} {f₂ : b ⟶ c} {f₃ : c ⟶ d} {f₄ : d ⟶ e} {g₂ : b ⟶ v} {g₃ : v ⟶ e}
    {k₁ : a ⟶ w} {k₂ : w ⟶ v} {e₁ : a ⟶ d} {e₂ : w ⟶ e}
    (y₂₃ : f₂ ≫ f₃ ≫ f₄ ⟶ g₂ ≫ g₃) (y₁₆ : f₁ ≫ g₂ ⟶ k₁ ≫ k₂) (z : k₂ ≫ g₃ ⟶ e₂)
    (yJ : f₁ ≫ f₂ ≫ f₃ ⟶ e₁) (yE : e₁ ≫ f₄ ⟶ k₁ ≫ e₂)
    (hyp : f₁ ◁ y₂₃ ≫ (α_ f₁ g₂ g₃).inv ≫ y₁₆ ▷ g₃ ≫ (α_ k₁ k₂ g₃).hom ≫ k₁ ◁ z =
      f₁ ◁ (α_ f₂ f₃ f₄).inv ≫ (α_ f₁ (f₂ ≫ f₃) f₄).inv ≫ yJ ▷ f₄ ≫ yE) :
    T.map f₁ ◁ (T.map f₂ ◁ (T.mapComp f₃ f₄).inv ≫ (T.mapComp f₂ (f₃ ≫ f₄)).inv ≫
          T.map₂ y₂₃ ≫ (T.mapComp g₂ g₃).hom) ≫
        (α_ (T.map f₁) (T.map g₂) (T.map g₃)).inv ≫
        ((T.mapComp f₁ g₂).inv ≫ T.map₂ y₁₆ ≫ (T.mapComp k₁ k₂).hom) ▷ T.map g₃ ≫
        (α_ (T.map k₁) (T.map k₂) (T.map g₃)).hom ≫
        T.map k₁ ◁ ((T.mapComp k₂ g₃).inv ≫ T.map₂ z) =
      T.map f₁ ◁ (α_ (T.map f₂) (T.map f₃) (T.map f₄)).inv ≫
        (α_ (T.map f₁) (T.map f₂ ≫ T.map f₃) (T.map f₄)).inv ≫
        (T.map f₁ ◁ (T.mapComp f₂ f₃).inv ≫ (T.mapComp f₁ (f₂ ≫ f₃)).inv ≫ T.map₂ yJ) ▷
          T.map f₄ ≫
        (T.mapComp e₁ f₄).inv ≫ T.map₂ yE ≫ (T.mapComp k₁ e₂).hom := by
  have := congrArg T.map₂ hyp
  simp only [PrelaxFunctor.map₂_comp, aux2_map₂_associator_inv, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_associator, Category.assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_comp, whiskerLeft_inv_hom_assoc] at this
  have hc : T.map f₁ ◁ T.map f₂ ◁ (T.mapComp f₃ f₄).hom ≫
      T.map f₁ ◁ T.map f₂ ◁ (T.mapComp f₃ f₄).inv = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id]
  rw [← cancel_mono (T.mapComp k₁ e₂).inv,
    ← cancel_epi (T.map f₁ ◁ T.map f₂ ◁ (T.mapComp f₃ f₄).hom),
    ← cancel_epi (T.map f₁ ◁ (T.mapComp f₂ (f₃ ≫ f₄)).hom),
    ← cancel_epi (T.mapComp f₁ (f₂ ≫ f₃ ≫ f₄)).hom]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, reassoc_of% hc, whisker_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_hom_inv_assoc]
  exact this

/-- A pseudofunctor carries the vertical pasting of two squares to the pasting of their images,
conjugated by its comparison cells. -/
theorem map₂_vcompSquare {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D)
    {a a' a'' b b' b'' : C} {u₁ : a ⟶ a'} {u₂ : a' ⟶ a''} {uc : a ⟶ a''} {x : a ⟶ b}
    {x' : a' ⟶ b'} {x'' : a'' ⟶ b''} {u₁' : b ⟶ b'} {u₂' : b' ⟶ b''} (s₁ : u₁ ≫ x' ⟶ x ≫ u₁')
    (s₂ : u₂ ≫ x'' ⟶ x' ≫ u₂') (e : uc ⟶ u₁ ≫ u₂) (sc : uc ≫ x'' ⟶ x ≫ u₁' ≫ u₂')
    (hyp : sc = e ▷ x'' ≫ (α_ u₁ u₂ x'').hom ≫ u₁ ◁ s₂ ≫ (α_ u₁ x' u₂').inv ≫ s₁ ▷ u₂' ≫
      (α_ x u₁' u₂').hom) :
    (T.mapComp uc x'').inv ≫ T.map₂ sc ≫ (T.mapComp x (u₁' ≫ u₂')).hom =
      (T.map₂ e ≫ (T.mapComp u₁ u₂).hom) ▷ T.map x'' ≫ (α_ _ _ _).hom ≫
        T.map u₁ ◁ ((T.mapComp u₂ x'').inv ≫ T.map₂ s₂ ≫ (T.mapComp x' u₂').hom) ≫
        (α_ _ _ _).inv ≫ ((T.mapComp u₁ x').inv ≫ T.map₂ s₁ ≫ (T.mapComp x u₁').hom) ▷ T.map u₂' ≫
        (α_ _ _ _).hom ≫ T.map x ◁ (T.mapComp u₁' u₂').inv := by
  subst hyp
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator, aux2_map₂_associator_inv,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

/-- The identity square of a composite is the vertical pasting of the identity squares. -/
theorem idNat_comp {C : Type*} [Bicategory C] {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (idNat (f ≫ g)).hom = (Iso.refl (f ≫ g)).inv ▷ 𝟙 c ≫ (α_ f g (𝟙 c)).hom ≫
      f ◁ (idNat g).hom ≫ (α_ f (𝟙 b) g).inv ≫ (idNat f).hom ▷ g ≫ (α_ (𝟙 a) f g).hom := by
  simp only [idNat, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv]
  bicategory

/-- The tensor of two vertically pasted naturality squares is the vertical pasting of their
tensors, conjugated by the tensorators. -/
theorem tensorNat_vcomp {D : Type*} [Bicategory D] (S : TensorAssociator D)
    {a a' a'' b b' b'' c c' c'' d d' d'' : D} {u₁ : a ⟶ a'} {u₂ : a' ⟶ a''} {uc : a ⟶ a''}
    {x : a ⟶ b} {x' : a' ⟶ b'} {x'' : a'' ⟶ b''} {u₁' : b ⟶ b'} {u₂' : b' ⟶ b''}
    {v₁ : c ⟶ c'} {v₂ : c' ⟶ c''} {vc : c ⟶ c''} {y : c ⟶ d} {y' : c' ⟶ d'} {y'' : c'' ⟶ d''}
    {v₁' : d ⟶ d'} {v₂' : d' ⟶ d''} (σ₁ : u₁ ≫ x' ≅ x ≫ u₁') (σ₂ : u₂ ≫ x'' ≅ x' ≫ u₂')
    (τ₁ : v₁ ≫ y' ≅ y ≫ v₁') (τ₂ : v₂ ≫ y'' ≅ y' ≫ v₂') (eu : u₁ ≫ u₂ ≅ uc) (ev : v₁ ≫ v₂ ≅ vc)
    (σc : uc ≫ x'' ≅ x ≫ u₁' ≫ u₂') (τc : vc ≫ y'' ≅ y ≫ v₁' ≫ v₂')
    (hσ : σc.hom = eu.inv ▷ x'' ≫ (α_ u₁ u₂ x'').hom ≫ u₁ ◁ σ₂.hom ≫ (α_ u₁ x' u₂').inv ≫
      σ₁.hom ▷ u₂' ≫ (α_ x u₁' u₂').hom)
    (hτ : τc.hom = ev.inv ▷ y'' ≫ (α_ v₁ v₂ y'').hom ≫ v₁ ◁ τ₂.hom ≫ (α_ v₁ y' v₂').inv ≫
      τ₁.hom ▷ v₂' ≫ (α_ y v₁' v₂').hom) :
    S.tensorNat σc τc =
      whiskerRightIso (tensorator S.tensor u₁ u₂ v₁ v₂ ≪≫ S.tensorHomIso eu ev).symm _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ (S.tensorNat σ₂ τ₂) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (S.tensorNat σ₁ τ₁) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (tensorator S.tensor u₁' u₂' v₁' v₂') := by
  ext
  exact map₂_vcompSquare S.tensor
    (σ₁.hom ×ₘ τ₁.hom : (u₁ ×ₘ v₁) ≫ (x' ×ₘ y') ⟶ (x ×ₘ y) ≫ (u₁' ×ₘ v₁'))
    (σ₂.hom ×ₘ τ₂.hom : (u₂ ×ₘ v₂) ≫ (x'' ×ₘ y'') ⟶ (x' ×ₘ y') ≫ (u₂' ×ₘ v₂'))
    (eu.inv ×ₘ ev.inv : (uc ×ₘ vc) ⟶ (u₁ ×ₘ v₁) ≫ (u₂ ×ₘ v₂))
    (σc.hom ×ₘ τc.hom : (uc ×ₘ vc) ≫ (x'' ×ₘ y'') ⟶ (x ×ₘ y) ≫ (u₁' ×ₘ v₁') ≫ (u₂' ×ₘ v₂'))
    (Prod.ext hσ hτ)

end Tensor

section Naturality

/-- The naturality squares of a strong transformation at three composable 1-cells paste to its
naturality square at a 1-cell `w` that receives a 2-cell `ξ` from their composite, up to the
images of `ξ` under the two pseudofunctors. -/
theorem naturality_three {B D : Type*} [Bicategory B] [Bicategory D] {F G : B ⥤ᵖ D}
    (a : F ⟶ G) {x₀ x₁ x₂ x₃ : B} (u₁ : x₀ ⟶ x₁) (u₂ : x₁ ⟶ x₂) (u₃ : x₂ ⟶ x₃) {w : x₀ ⟶ x₃}
    (ξ : u₁ ≫ u₂ ≫ u₃ ⟶ w) :
    F.map u₁ ◁ F.map u₂ ◁ (a.naturality u₃).hom ≫ F.map u₁ ◁ (α_ _ _ _).inv ≫
        F.map u₁ ◁ (a.naturality u₂).hom ▷ G.map u₃ ≫ F.map u₁ ◁ (α_ _ _ _).hom ≫
        (α_ _ _ _).inv ≫ (a.naturality u₁).hom ▷ (G.map u₂ ≫ G.map u₃) ≫ (α_ _ _ _).hom ≫
        a.app x₀ ◁ (G.map u₁ ◁ (G.mapComp u₂ u₃).inv ≫ (G.mapComp u₁ (u₂ ≫ u₃)).inv ≫
          G.map₂ ξ) =
      F.map u₁ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
        (F.map u₁ ◁ (F.mapComp u₂ u₃).inv ≫ (F.mapComp u₁ (u₂ ≫ u₃)).inv ≫ F.map₂ ξ) ▷
          a.app x₃ ≫
        (a.naturality w).hom := by
  have h₁ := Pseudofunctor.StrongTrans.naturality_comp_hom a u₁ (u₂ ≫ u₃)
  have h₂ := Pseudofunctor.StrongTrans.naturality_comp_hom a u₂ u₃
  have h₃ := a.naturality_naturality ξ
  symm
  calc _ = 𝟙 _ ⊗≫ F.map u₁ ◁ (F.mapComp u₂ u₃).inv ▷ a.app x₃ ⊗≫
          (F.mapComp u₁ (u₂ ≫ u₃)).inv ▷ a.app x₃ ⊗≫
          (F.map₂ ξ ▷ a.app x₃ ≫ (a.naturality w).hom) := by
        bicategory
    _ = 𝟙 _ ⊗≫ F.map u₁ ◁ (F.mapComp u₂ u₃).inv ▷ a.app x₃ ⊗≫
          ((F.mapComp u₁ (u₂ ≫ u₃)).inv ≫ (F.mapComp u₁ (u₂ ≫ u₃)).hom) ▷ a.app x₃ ⊗≫
          F.map u₁ ◁ ((F.mapComp u₂ u₃).hom ▷ a.app x₃ ≫ (α_ _ _ _).hom ≫
            F.map u₂ ◁ (a.naturality u₃).hom ≫ (α_ _ _ _).inv ≫
            (a.naturality u₂).hom ▷ G.map u₃ ≫ (α_ _ _ _).hom ≫
            a.app x₁ ◁ (G.mapComp u₂ u₃).inv) ⊗≫
          (a.naturality u₁).hom ▷ G.map (u₂ ≫ u₃) ⊗≫
          a.app x₀ ◁ (G.mapComp u₁ (u₂ ≫ u₃)).inv ⊗≫ a.app x₀ ◁ G.map₂ ξ := by
        rw [h₃, h₁, h₂]; bicategory
    _ = 𝟙 _ ⊗≫ F.map u₁ ◁ ((F.mapComp u₂ u₃).inv ≫ (F.mapComp u₂ u₃).hom) ▷ a.app x₃ ⊗≫
          F.map u₁ ◁ F.map u₂ ◁ (a.naturality u₃).hom ⊗≫
          F.map u₁ ◁ (a.naturality u₂).hom ▷ G.map u₃ ⊗≫
          ((F.map u₁ ≫ a.app x₁) ◁ (G.mapComp u₂ u₃).inv ≫
            (a.naturality u₁).hom ▷ G.map (u₂ ≫ u₃)) ⊗≫
          a.app x₀ ◁ (G.mapComp u₁ (u₂ ≫ u₃)).inv ⊗≫ a.app x₀ ◁ G.map₂ ξ := by
        rw [Iso.inv_hom_id, id_whiskerRight]; bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, whisker_exchange]; bicategory

end Naturality

section Assoc

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] (S : TensorAssociator M)

/-- The three legs of a tensor `(f ⊗ g) ⊗ h` merge: the comparison
`((f₁ ⊗ g₁) ⊗ h₁) ≫ ((f₂ ⊗ g₂) ⊗ h₂) ≫ ((f₃ ⊗ g₃) ⊗ h₃) ≅ (f ⊗ g) ⊗ h` of the homomorphism
`(- ⊗ -) ⊗ -`, for 2-cells `fᵢ`, `gᵢ`, `hᵢ` into `f`, `g`, `h`. -/
def mergeLeft {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ Z₀ Z₁ Z₂ Z₃ : M} {f₁ : X₀ ⟶ X₁} {f₂ : X₁ ⟶ X₂}
    {f₃ : X₂ ⟶ X₃} {g₁ : Y₀ ⟶ Y₁} {g₂ : Y₁ ⟶ Y₂} {g₃ : Y₂ ⟶ Y₃} {h₁ : Z₀ ⟶ Z₁} {h₂ : Z₁ ⟶ Z₂}
    {h₃ : Z₂ ⟶ Z₃} {f : X₀ ⟶ X₃} {g : Y₀ ⟶ Y₃} {h : Z₀ ⟶ Z₃} (ξf : f₁ ≫ f₂ ≫ f₃ ≅ f)
    (ξg : g₁ ≫ g₂ ≫ g₃ ≅ g) (ξh : h₁ ≫ h₂ ≫ h₃ ≅ h) :
    S.tensorHom (S.tensorHom f₁ g₁) h₁ ≫ S.tensorHom (S.tensorHom f₂ g₂) h₂ ≫
        S.tensorHom (S.tensorHom f₃ g₃) h₃ ≅ S.tensorHom (S.tensorHom f g) h :=
  whiskerLeftIso _ ((tensorLeftAssoc S.tensor).mapComp ((f₂ ×ₘ g₂) ×ₘ h₂)
      ((f₃ ×ₘ g₃) ×ₘ h₃)).symm ≪≫
    ((tensorLeftAssoc S.tensor).mapComp ((f₁ ×ₘ g₁) ×ₘ h₁)
      (((f₂ ×ₘ g₂) ×ₘ h₂) ≫ ((f₃ ×ₘ g₃) ×ₘ h₃))).symm ≪≫
    (tensorLeftAssoc S.tensor).map₂Iso (Iso.prod (Iso.prod ξf ξg) ξh)

/-- The three legs of a tensor `f ⊗ (g ⊗ h)` merge: the comparison
`(f₁ ⊗ (g₁ ⊗ h₁)) ≫ (f₂ ⊗ (g₂ ⊗ h₂)) ≫ (f₃ ⊗ (g₃ ⊗ h₃)) ≅ f ⊗ (g ⊗ h)` of the homomorphism
`- ⊗ (- ⊗ -)`. -/
def mergeRight {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ Z₀ Z₁ Z₂ Z₃ : M} {f₁ : X₀ ⟶ X₁} {f₂ : X₁ ⟶ X₂}
    {f₃ : X₂ ⟶ X₃} {g₁ : Y₀ ⟶ Y₁} {g₂ : Y₁ ⟶ Y₂} {g₃ : Y₂ ⟶ Y₃} {h₁ : Z₀ ⟶ Z₁} {h₂ : Z₁ ⟶ Z₂}
    {h₃ : Z₂ ⟶ Z₃} {f : X₀ ⟶ X₃} {g : Y₀ ⟶ Y₃} {h : Z₀ ⟶ Z₃} (ξf : f₁ ≫ f₂ ≫ f₃ ≅ f)
    (ξg : g₁ ≫ g₂ ≫ g₃ ≅ g) (ξh : h₁ ≫ h₂ ≫ h₃ ≅ h) :
    S.tensorHom f₁ (S.tensorHom g₁ h₁) ≫ S.tensorHom f₂ (S.tensorHom g₂ h₂) ≫
        S.tensorHom f₃ (S.tensorHom g₃ h₃) ≅ S.tensorHom f (S.tensorHom g h) :=
  whiskerLeftIso _ ((tensorRightAssoc S.tensor).mapComp ((f₂ ×ₘ g₂) ×ₘ h₂)
      ((f₃ ×ₘ g₃) ×ₘ h₃)).symm ≪≫
    ((tensorRightAssoc S.tensor).mapComp ((f₁ ×ₘ g₁) ×ₘ h₁)
      (((f₂ ×ₘ g₂) ×ₘ h₂) ≫ ((f₃ ×ₘ g₃) ×ₘ h₃))).symm ≪≫
    (tensorRightAssoc S.tensor).map₂Iso (Iso.prod (Iso.prod ξf ξg) ξh)

/-- The squares of the associator at three composable triples of 1-cells paste to its square at
a triple receiving 2-cells from their composites, up to the merging of the legs. -/
theorem assocNat_three {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ Z₀ Z₁ Z₂ Z₃ : M} {f₁ : X₀ ⟶ X₁}
    {f₂ : X₁ ⟶ X₂} {f₃ : X₂ ⟶ X₃} {g₁ : Y₀ ⟶ Y₁} {g₂ : Y₁ ⟶ Y₂} {g₃ : Y₂ ⟶ Y₃} {h₁ : Z₀ ⟶ Z₁}
    {h₂ : Z₁ ⟶ Z₂} {h₃ : Z₂ ⟶ Z₃} {f : X₀ ⟶ X₃} {g : Y₀ ⟶ Y₃} {h : Z₀ ⟶ Z₃}
    (ξf : f₁ ≫ f₂ ≫ f₃ ≅ f) (ξg : g₁ ≫ g₂ ≫ g₃ ≅ g) (ξh : h₁ ≫ h₂ ≫ h₃ ≅ h) :
    S.tensorHom (S.tensorHom f₁ g₁) h₁ ◁ S.tensorHom (S.tensorHom f₂ g₂) h₂ ◁
          (S.assocNat f₃ g₃ h₃).hom ≫
        S.tensorHom (S.tensorHom f₁ g₁) h₁ ◁ (α_ _ _ _).inv ≫
        S.tensorHom (S.tensorHom f₁ g₁) h₁ ◁ (S.assocNat f₂ g₂ h₂).hom ▷
          S.tensorHom f₃ (S.tensorHom g₃ h₃) ≫
        S.tensorHom (S.tensorHom f₁ g₁) h₁ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
        (S.assocNat f₁ g₁ h₁).hom ▷
          (S.tensorHom f₂ (S.tensorHom g₂ h₂) ≫ S.tensorHom f₃ (S.tensorHom g₃ h₃)) ≫
        (α_ _ _ _).hom ≫ S.assocApp X₀ Y₀ Z₀ ◁ (mergeRight S ξf ξg ξh).hom =
      S.tensorHom (S.tensorHom f₁ g₁) h₁ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
        (mergeLeft S ξf ξg ξh).hom ▷ S.assocApp X₃ Y₃ Z₃ ≫ (S.assocNat f g h).hom :=
  naturality_three S.associator.hom ((f₁ ×ₘ g₁) ×ₘ h₁) ((f₂ ×ₘ g₂) ×ₘ h₂) ((f₃ ×ₘ g₃) ×ₘ h₃)
    (((ξf.hom ×ₘ ξg.hom) ×ₘ ξh.hom) :
      ((f₁ ×ₘ g₁) ×ₘ h₁) ≫ ((f₂ ×ₘ g₂) ×ₘ h₂) ≫ ((f₃ ×ₘ g₃) ×ₘ h₃) ⟶ ((f ×ₘ g) ×ₘ h))

/-- The comparison cell of `(- ⊗ -) ⊗ -` at a composite, through the tensorators. -/
theorem tensorLeftAssoc_mapComp_hom {M : Type*} [Bicategory M] (T : M × M ⥤ᵖ M)
    {X Y Z X' Y' Z' X'' Y'' Z'' : M} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'')
    (h : Z ⟶ Z') (h' : Z' ⟶ Z'') :
    ((tensorLeftAssoc T).mapComp ((f ×ₘ g) ×ₘ h) ((f' ×ₘ g') ×ₘ h')).hom =
      T.map₂ ((tensorator T f f' g g').inv ×ₘ 𝟙 (h ≫ h')) ≫
        (tensorator T (T.map (f ×ₘ g)) (T.map (f' ×ₘ g')) h h').inv :=
  rfl

/-- The comparison cell of `- ⊗ (- ⊗ -)` at a composite, through the tensorators. -/
theorem tensorRightAssoc_mapComp_inv {M : Type*} [Bicategory M] (T : M × M ⥤ᵖ M)
    {X Y Z X' Y' Z' X'' Y'' Z'' : M} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'')
    (h : Z ⟶ Z') (h' : Z' ⟶ Z'') :
    ((tensorRightAssoc T).mapComp ((f ×ₘ g) ×ₘ h) ((f' ×ₘ g') ×ₘ h')).inv =
      (tensorator T f f' (T.map (g ×ₘ h)) (T.map (g' ×ₘ h'))).hom ≫
        T.map₂ (𝟙 (f ≫ f') ×ₘ (tensorator T g g' h h').hom) := by
  show ((T.mapComp (f ×ₘ T.map (g ×ₘ h)) (f' ×ₘ T.map (g' ×ₘ h'))).inv ≫
      T.map₂ (𝟙 (f ≫ f') ×ₘ (T.mapComp (g ×ₘ h) (g' ×ₘ h')).inv)) ≫
      T.map₂ (((Pseudofunctor.id M).prod T).map₂
        (𝟙 (((f ≫ f') ×ₘ ((g ≫ g') ×ₘ (h ≫ h'))) : (X, (Y, Z)) ⟶ (X'', (Y'', Z''))))) = _
  rw [PrelaxFunctor.map₂_id]
  exact (congrArg (_ ≫ ·) (T.map₂_id _)).trans (Category.comp_id _)

/-- The naturality square of the associator at a composite triple is the vertical pasting of
its squares at the factors, conjugated by the tensorators. -/
theorem assocNat_comp {M : Type*} [Bicategory M] (S : TensorAssociator M)
    {X Y Z X' Y' Z' X'' Y'' Z'' : M} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'')
    (h : Z ⟶ Z') (h' : Z' ⟶ Z'') :
    S.assocNat (f ≫ f') (g ≫ g') (h ≫ h') =
      whiskerRightIso (tensorator S.tensor (S.tensorHom f g) (S.tensorHom f' g') h h' ≪≫
          S.tensorHomIso (tensorator S.tensor f f' g g') (Iso.refl _)).symm _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ (S.assocNat f' g' h') ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (S.assocNat f g h) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (tensorator S.tensor f f' (S.tensorHom g h) (S.tensorHom g' h') ≪≫
          S.tensorHomIso (Iso.refl _) (tensorator S.tensor g g' h h')) := by
  ext
  have := Pseudofunctor.StrongTrans.naturality_comp_hom S.associator.hom
    ((f ×ₘ g) ×ₘ h) ((f' ×ₘ g') ×ₘ h')
  rw [tensorLeftAssoc_mapComp_hom, tensorRightAssoc_mapComp_inv] at this
  exact this

end Assoc

section Merge

/-- The merging cell of three composable 1-cells under a composite of pseudofunctors is the
merging cell of the outer pseudofunctor applied to that of the inner one. -/
theorem merge_comp {B C D : Type*} [Bicategory B] [Bicategory C] [Bicategory D] (P : B ⥤ᵖ C)
    (T : C ⥤ᵖ D) {x₀ x₁ x₂ x₃ : B} (u₁ : x₀ ⟶ x₁) (u₂ : x₁ ⟶ x₂) (u₃ : x₂ ⟶ x₃) {w : x₀ ⟶ x₃}
    (ξ : u₁ ≫ u₂ ≫ u₃ ⟶ w) :
    (P.comp T).map u₁ ◁ ((P.comp T).mapComp u₂ u₃).inv ≫
        ((P.comp T).mapComp u₁ (u₂ ≫ u₃)).inv ≫ (P.comp T).map₂ ξ =
      T.map (P.map u₁) ◁ (T.mapComp (P.map u₂) (P.map u₃)).inv ≫
        (T.mapComp (P.map u₁) (P.map u₂ ≫ P.map u₃)).inv ≫
        T.map₂ (P.map u₁ ◁ (P.mapComp u₂ u₃).inv ≫ (P.mapComp u₁ (u₂ ≫ u₃)).inv ≫ P.map₂ ξ) := by
  show T.map (P.map u₁) ◁ ((T.mapComp (P.map u₂) (P.map u₃)).inv ≫
      T.map₂ (P.mapComp u₂ u₃).inv) ≫
      ((T.mapComp (P.map u₁) (P.map (u₂ ≫ u₃))).inv ≫ T.map₂ (P.mapComp u₁ (u₂ ≫ u₃)).inv) ≫
      T.map₂ (P.map₂ ξ) = _
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Category.assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_comp]

/-- The merging cell of `f`, `g` and an identity is the unit comparison followed by the merging
cell of `f` and `g`. -/
theorem merge_id_right {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D) {a b c : C}
    (f : a ⟶ b) (g : b ⟶ c) {k : a ⟶ c} (ζ : f ≫ g ≫ 𝟙 c ⟶ k) (ζ' : f ≫ g ⟶ k)
    (hyp : ζ = f ◁ (ρ_ g).hom ≫ ζ') :
    T.map f ◁ (T.mapComp g (𝟙 c)).inv ≫ (T.mapComp f (g ≫ 𝟙 c)).inv ≫ T.map₂ ζ =
      T.map f ◁ (T.map g ◁ (T.mapId c).hom ≫ (ρ_ (T.map g)).hom) ≫ (T.mapComp f g).inv ≫
        T.map₂ ζ' := by
  subst hyp
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_right_unitor, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp,
    whiskerLeft_inv_hom_assoc]

/-- The merging cell of an identity, `g` and `h` is the unit comparison followed by the merging
cell of `g` and `h`. -/
theorem merge_id_left {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D) {a b c : C}
    (g : a ⟶ b) (h : b ⟶ c) {k : a ⟶ c} (ζ : 𝟙 a ≫ g ≫ h ⟶ k) (ζ' : g ≫ h ⟶ k)
    (hyp : ζ = (λ_ (g ≫ h)).hom ≫ ζ') :
    T.map (𝟙 a) ◁ (T.mapComp g h).inv ≫ (T.mapComp (𝟙 a) (g ≫ h)).inv ≫ T.map₂ ζ =
      (T.mapId a).hom ▷ (T.map g ≫ T.map h) ≫ (λ_ _).hom ≫ (T.mapComp g h).inv ≫ T.map₂ ζ' := by
  subst hyp
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_left_unitor, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality_assoc]

/-- The first component of the pasting in `M' × M'` that computes `Π ⊗ 1` (left bracketing):
coherence around the split form of `Π`. -/
theorem mbta1_left_fst {C : Type*} [Bicategory C] {a b c d e : C} {p₁ : a ⟶ b} {p₂ : b ⟶ c}
    {i : c ⟶ c} {χ₂ : c ⟶ d} {m : a ⟶ c} {χ₁ : a ⟶ e} {n : e ⟶ d} (t : i ≅ 𝟙 c) (s : p₁ ≫ p₂ ≅ m)
    (P : m ≫ χ₂ ≅ χ₁ ≫ n) (yJ : p₁ ≫ p₂ ≫ i ⟶ m)
    (hJ : yJ = p₁ ◁ (p₂ ◁ t.hom ≫ (ρ_ p₂).hom) ≫ s.hom) :
    p₁ ◁ p₂ ◁ (t.hom ▷ χ₂ ≫ (λ_ χ₂).hom ≫ (ρ_ χ₂).inv) ≫ p₁ ◁ (α_ p₂ χ₂ (𝟙 d)).inv ≫
        (α_ p₁ (p₂ ≫ χ₂) (𝟙 d)).inv ≫ ((α_ p₁ p₂ χ₂).inv ≫ s.hom ▷ χ₂ ≫ P.hom) ▷ 𝟙 d ≫
        (α_ χ₁ n (𝟙 d)).hom ≫ χ₁ ◁ (ρ_ n).hom =
      p₁ ◁ (α_ p₂ i χ₂).inv ≫ (α_ p₁ (p₂ ≫ i) χ₂).inv ≫ yJ ▷ χ₂ ≫ P.hom := by
  subst hJ
  bicategory

/-- The second component of the pasting in `M' × M'` that computes `Π ⊗ 1` (left bracketing):
coherence of unitors. -/
theorem mbta1_left_snd {C : Type*} [Bicategory C] {a b : C} (c : a ⟶ b) (yJ : 𝟙 a ≫ 𝟙 a ≫ c ⟶ c)
    (hJ : yJ = 𝟙 a ◁ (λ_ c).hom ≫ (λ_ c).hom) :
    𝟙 a ◁ 𝟙 a ◁ ((ρ_ c).hom ≫ (λ_ c).inv) ≫ 𝟙 a ◁ (α_ (𝟙 a) (𝟙 a) c).inv ≫
        (α_ (𝟙 a) (𝟙 a ≫ 𝟙 a) c).inv ≫ (𝟙 a ◁ (λ_ (𝟙 a)).hom) ▷ c ≫ (α_ (𝟙 a) (𝟙 a) c).hom ≫
        𝟙 a ◁ (λ_ c).hom =
      𝟙 a ◁ (α_ (𝟙 a) c (𝟙 b)).inv ≫ (α_ (𝟙 a) (𝟙 a ≫ c) (𝟙 b)).inv ≫
        yJ ▷ 𝟙 b ≫ (ρ_ c).hom ≫ (λ_ c).inv := by
  subst hJ
  bicategory

/-- The first component of the pasting in `M' × M'` that computes `1 ⊗ Π` (right bracketing):
coherence of unitors. -/
theorem mbta1_right_fst {C : Type*} [Bicategory C] {a b : C} (c : a ⟶ b) (yJ : c ≫ 𝟙 b ≫ 𝟙 b ⟶ c)
    (hJ : yJ = c ◁ (ρ_ (𝟙 b)).hom ≫ (ρ_ c).hom) :
    c ◁ (𝟙 b ◁ (λ_ (𝟙 b)).hom) ≫ (α_ c (𝟙 b) (𝟙 b)).inv ≫ ((ρ_ c).hom ≫ (λ_ c).inv) ▷ 𝟙 b ≫
        (α_ (𝟙 a) c (𝟙 b)).hom ≫ 𝟙 a ◁ (ρ_ c).hom =
      c ◁ (α_ (𝟙 b) (𝟙 b) (𝟙 b)).inv ≫ (α_ c (𝟙 b ≫ 𝟙 b) (𝟙 b)).inv ≫ yJ ▷ 𝟙 b ≫
        (ρ_ c).hom ≫ (λ_ c).inv := by
  subst hJ
  bicategory

/-- The second component of the pasting in `M' × M'` that computes `1 ⊗ Π` (right bracketing):
coherence around the split form of `Π`, with one interchange. -/
theorem mbta1_right_snd {C : Type*} [Bicategory C] {a b c d e : C} {p₁ : a ⟶ b} {p₂ : b ⟶ c}
    {i : a ⟶ a} {χ₂ : c ⟶ d} {m : a ⟶ c} {χ₁ : a ⟶ e} {n : e ⟶ d} (t : i ≅ 𝟙 a)
    (s : p₁ ≫ p₂ ≅ m) (P : m ≫ χ₂ ≅ χ₁ ≫ n) (yJ : i ≫ p₁ ≫ p₂ ⟶ m)
    (hJ : yJ = t.hom ▷ (p₁ ≫ p₂) ≫ (λ_ (p₁ ≫ p₂)).hom ≫ s.hom) :
    i ◁ ((α_ p₁ p₂ χ₂).inv ≫ s.hom ▷ χ₂ ≫ P.hom) ≫ (α_ i χ₁ n).inv ≫
        (t.hom ▷ χ₁ ≫ (λ_ χ₁).hom ≫ (ρ_ χ₁).inv) ▷ n ≫ (α_ χ₁ (𝟙 e) n).hom ≫
        χ₁ ◁ (λ_ n).hom =
      i ◁ (α_ p₁ p₂ χ₂).inv ≫ (α_ i (p₁ ≫ p₂) χ₂).inv ≫ yJ ▷ χ₂ ≫ P.hom := by
  subst hJ
  calc _ = 𝟙 _ ⊗≫ (i ◁ ((α_ p₁ p₂ χ₂).inv ≫ s.hom ▷ χ₂ ≫ P.hom) ≫ t.hom ▷ (χ₁ ≫ n)) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (t.hom ▷ (p₁ ≫ p₂ ≫ χ₂) ≫ 𝟙 a ◁ ((α_ p₁ p₂ χ₂).inv ≫ s.hom ▷ χ₂ ≫ P.hom)) ⊗≫
        𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end Merge

section Bridge

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}

/-- (MBTA1) of monoidal transformation data in its unsplit form. -/
theorem mbta1_iff_prism (θ : MonoidalTransformationData H₁ H₂) (A B C : M) :
    (θ.mbta1a A B C).hom = (θ.mbta1b A B C).hom ↔
      AssocAxiomPrism (S'.tensorNat (θ.tensorMod A B) (idNat (θ.app C)))
        (θ.tensorMod (S.tensorObj A B) C) (θ.naturality (S.assocApp A B C)) (H₁.ω A B C)
        (H₂.ω A B C) (S'.assocNat (θ.app A) (θ.app B) (θ.app C))
        (S'.tensorNat (idNat (θ.app A)) (θ.tensorMod B C))
        (θ.tensorMod A (S.tensorObj B C)) := by
  refine core_mbta1_iff (S'.assocNat (𝟙 (H₂.obj A)) (𝟙 (H₂.obj B)) (θ.app C))
    (S'.assocUnitIso (H₂.obj A) (H₂.obj B) (H₂.obj C))
    (S'.assocCounitIso (H₂.obj A) (H₂.obj B) (H₂.obj C))
    (S'.assocAdjunction (H₂.obj A) (H₂.obj B) (H₂.obj C)).left_triangle
    _ _
    (tensorator S'.tensor (θ.app (S.tensorObj A B)) (𝟙 _) (𝟙 _) (θ.app C) ≪≫
      S'.tensorHomIso (ρ_ (θ.app (S.tensorObj A B))) (λ_ (θ.app C)))
    (θ.tensorMod (S.tensorObj A B) C) (θ.naturality (S.assocApp A B C)) (H₁.ω A B C)
    (H₂.ω A B C) (S'.assocNat (𝟙 (H₂.obj A)) (θ.app B) (𝟙 (H₁.obj C))) _
    (S'.assocNat (θ.app A) (𝟙 (H₁.obj B)) (𝟙 (H₁.obj C))) _
    (tensorator S'.tensor (θ.app A) (𝟙 _) (𝟙 _) (θ.app (S.tensorObj B C)) ≪≫
      S'.tensorHomIso (ρ_ (θ.app A)) (λ_ (θ.app (S.tensorObj B C))))
    (θ.tensorMod A (S.tensorObj B C))
    (mergeLeft S' (whiskerLeftIso (θ.app A) (ρ_ (𝟙 _)) ≪≫ ρ_ (θ.app A))
      (whiskerLeftIso (𝟙 _) (ρ_ (θ.app B)) ≪≫ λ_ (θ.app B))
      (whiskerLeftIso (𝟙 _) (λ_ (θ.app C)) ≪≫ λ_ (θ.app C)))
    (mergeRight S' (whiskerLeftIso (θ.app A) (ρ_ (𝟙 _)) ≪≫ ρ_ (θ.app A))
      (whiskerLeftIso (𝟙 _) (ρ_ (θ.app B)) ≪≫ λ_ (θ.app B))
      (whiskerLeftIso (𝟙 _) (λ_ (θ.app C)) ≪≫ λ_ (θ.app C)))
    (S'.tensorNat (θ.tensorMod A B) (idNat (θ.app C)))
    (S'.assocNat (θ.app A) (θ.app B) (θ.app C))
    (S'.tensorNat (idNat (θ.app A)) (θ.tensorMod B C)) ?_ ?_ ?_
  · have hJ : (mergeLeft S' (whiskerLeftIso (θ.app A) (ρ_ (𝟙 _)) ≪≫ ρ_ (θ.app A))
        (whiskerLeftIso (𝟙 _) (ρ_ (θ.app B)) ≪≫ λ_ (θ.app B))
        (whiskerLeftIso (𝟙 _) (λ_ (θ.app C)) ≪≫ λ_ (θ.app C))).hom = _ :=
      merge_comp (S'.tensor.prod (Pseudofunctor.id M')) S'.tensor
        ((θ.app A ×ₘ 𝟙 (H₁.obj B)) ×ₘ 𝟙 (H₁.obj C))
        ((𝟙 (H₂.obj A) ×ₘ θ.app B) ×ₘ 𝟙 (H₁.obj C))
        ((𝟙 (H₂.obj A) ×ₘ 𝟙 (H₂.obj B)) ×ₘ θ.app C) _
    rw [hJ]
    refine map₂_four S'.tensor
      (f₁ := (S'.tensorHom (θ.app A) (𝟙 (H₁.obj B)) ×ₘ 𝟙 (H₁.obj C)))
      (f₂ := (S'.tensorHom (𝟙 (H₂.obj A)) (θ.app B) ×ₘ 𝟙 (H₁.obj C)))
      (f₃ := (S'.tensorHom (𝟙 (H₂.obj A)) (𝟙 (H₂.obj B)) ×ₘ θ.app C))
      (f₄ := (H₂.χ.hom.app (A, B) ×ₘ 𝟙 (H₂.obj C)))
      (g₃ := (H₂.χ.hom.app (A, B) ×ₘ 𝟙 (H₁.obj C)))
      (g₄ := (𝟙 (H₂.obj (S.tensorObj A B)) ×ₘ θ.app C))
      (k₁ := (H₁.χ.hom.app (A, B) ×ₘ 𝟙 (H₁.obj C)))
      (k₂ := (θ.app (S.tensorObj A B) ×ₘ 𝟙 (H₁.obj C)))
      (e₁ := (S'.tensorHom (θ.app A) (θ.app B) ×ₘ θ.app C))
      (e₂ := (θ.app (S.tensorObj A B) ×ₘ θ.app C))
      (((S'.tensorIdIso (H₂.obj A) (H₂.obj B) ▷ᵢ H₂.χ.hom.app (A, B) ≪≫
          λ_ (H₂.χ.hom.app (A, B)) ≪≫ (ρ_ (H₂.χ.hom.app (A, B))).symm).hom ×ₘ
        (idNat (θ.app C)).hom))
      (((θ.splitTensorMod A B).hom ×ₘ (𝟙 (H₁.obj C) ◁ᵢ λ_ (𝟙 (H₁.obj C))).hom))
      (((ρ_ (θ.app (S.tensorObj A B))).hom ×ₘ (λ_ (θ.app C)).hom))
      _
      (((θ.tensorMod A B).hom ×ₘ (idNat (θ.app C)).hom)) ?_
    refine Prod.ext ?_ ?_
    · exact mbta1_left_fst (S'.tensorIdIso (H₂.obj A) (H₂.obj B))
        (tensorator S'.tensor (θ.app A) (𝟙 (H₂.obj A)) (𝟙 (H₁.obj B)) (θ.app B) ≪≫
          S'.tensorHomIso (ρ_ (θ.app A)) (λ_ (θ.app B))) (θ.tensorMod A B) _
        (merge_id_right S'.tensor (θ.app A ×ₘ 𝟙 (H₁.obj B)) (𝟙 (H₂.obj A) ×ₘ θ.app B)
          (((whiskerLeftIso (θ.app A) (ρ_ (𝟙 _)) ≪≫ ρ_ (θ.app A)).hom ×ₘ
            (whiskerLeftIso (𝟙 _) (ρ_ (θ.app B)) ≪≫ λ_ (θ.app B)).hom))
          (((ρ_ (θ.app A)).hom ×ₘ (λ_ (θ.app B)).hom)) rfl)
    · refine mbta1_left_snd (θ.app C) _ ?_
      show 𝟙 (H₁.obj C) ◁ 𝟙 (𝟙 (H₁.obj C) ≫ θ.app C) ≫ 𝟙 (𝟙 (H₁.obj C) ≫ 𝟙 (H₁.obj C) ≫ θ.app C) ≫
        (𝟙 (H₁.obj C) ◁ (λ_ (θ.app C)).hom ≫ (λ_ (θ.app C)).hom) = _
      rw [whiskerLeft_id, Category.id_comp, Category.id_comp]
  · have hJ : (mergeRight S' (whiskerLeftIso (θ.app A) (ρ_ (𝟙 _)) ≪≫ ρ_ (θ.app A))
        (whiskerLeftIso (𝟙 _) (ρ_ (θ.app B)) ≪≫ λ_ (θ.app B))
        (whiskerLeftIso (𝟙 _) (λ_ (θ.app C)) ≪≫ λ_ (θ.app C))).hom = _ :=
      (merge_comp (CategoryTheory.Bicategory.Prod.reassoc M' M' M').toPseudofunctor
        (((Pseudofunctor.id M').prod S'.tensor).comp S'.tensor)
        ((θ.app A ×ₘ 𝟙 (H₁.obj B)) ×ₘ 𝟙 (H₁.obj C))
        ((𝟙 (H₂.obj A) ×ₘ θ.app B) ×ₘ 𝟙 (H₁.obj C))
        ((𝟙 (H₂.obj A) ×ₘ 𝟙 (H₂.obj B)) ×ₘ θ.app C) _).trans
      (merge_comp ((Pseudofunctor.id M').prod S'.tensor) S'.tensor
        (θ.app A ×ₘ (𝟙 (H₁.obj B) ×ₘ 𝟙 (H₁.obj C)))
        (𝟙 (H₂.obj A) ×ₘ (θ.app B ×ₘ 𝟙 (H₁.obj C)))
        (𝟙 (H₂.obj A) ×ₘ (𝟙 (H₂.obj B) ×ₘ θ.app C)) _)
    rw [hJ]
    refine map₂_four' S'.tensor
      (f₁ := (θ.app A ×ₘ S'.tensorHom (𝟙 (H₁.obj B)) (𝟙 (H₁.obj C))))
      (f₂ := (𝟙 (H₂.obj A) ×ₘ S'.tensorHom (θ.app B) (𝟙 (H₁.obj C))))
      (f₃ := (𝟙 (H₂.obj A) ×ₘ S'.tensorHom (𝟙 (H₂.obj B)) (θ.app C)))
      (f₄ := (𝟙 (H₂.obj A) ×ₘ H₂.χ.hom.app (B, C)))
      (g₂ := (𝟙 (H₂.obj A) ×ₘ H₁.χ.hom.app (B, C)))
      (g₃ := (𝟙 (H₂.obj A) ×ₘ θ.app (S.tensorObj B C)))
      (k₁ := (𝟙 (H₁.obj A) ×ₘ H₁.χ.hom.app (B, C)))
      (k₂ := (θ.app A ×ₘ 𝟙 (H₁.obj (S.tensorObj B C))))
      (e₁ := (θ.app A ×ₘ S'.tensorHom (θ.app B) (θ.app C)))
      (e₂ := (θ.app A ×ₘ θ.app (S.tensorObj B C)))
      (((𝟙 (H₂.obj A) ◁ᵢ λ_ (𝟙 (H₂.obj A))).hom ×ₘ (θ.splitTensorMod B C).hom))
      (((idNat (θ.app A)).hom ×ₘ
        (S'.tensorIdIso (H₁.obj B) (H₁.obj C) ▷ᵢ H₁.χ.hom.app (B, C) ≪≫
          λ_ (H₁.χ.hom.app (B, C)) ≪≫ (ρ_ (H₁.χ.hom.app (B, C))).symm).hom))
      (((ρ_ (θ.app A)).hom ×ₘ (λ_ (θ.app (S.tensorObj B C))).hom))
      _
      (((idNat (θ.app A)).hom ×ₘ (θ.tensorMod B C).hom)) ?_
    refine Prod.ext ?_ ?_
    · refine mbta1_right_fst (θ.app A) _ ?_
      show θ.app A ◁ 𝟙 (𝟙 (H₂.obj A) ≫ 𝟙 (H₂.obj A)) ≫
        𝟙 (θ.app A ≫ 𝟙 (H₂.obj A) ≫ 𝟙 (H₂.obj A)) ≫
        (θ.app A ◁ 𝟙 (𝟙 (H₂.obj A) ≫ 𝟙 (H₂.obj A)) ≫
          𝟙 (θ.app A ≫ 𝟙 (H₂.obj A) ≫ 𝟙 (H₂.obj A)) ≫
          (θ.app A ◁ (ρ_ (𝟙 (H₂.obj A))).hom ≫ (ρ_ (θ.app A)).hom)) = _
      simp only [whiskerLeft_id, Category.id_comp]
    · refine mbta1_right_snd (S'.tensorIdIso (H₁.obj B) (H₁.obj C))
        ((tensorator S'.tensor (θ.app B) (𝟙 (H₂.obj B)) (𝟙 (H₁.obj C)) (θ.app C) ≪≫
          S'.tensorHomIso (ρ_ (θ.app B)) (λ_ (θ.app C)) :
          S'.tensorHom (θ.app B) (𝟙 (H₁.obj C)) ≫ S'.tensorHom (𝟙 (H₂.obj B)) (θ.app C) ≅
            S'.tensorHom (θ.app B) (θ.app C))) (θ.tensorMod B C) _ ?_
      refine merge_id_left S'.tensor (θ.app B ×ₘ 𝟙 (H₁.obj C)) (𝟙 (H₂.obj B) ×ₘ θ.app C) _
        (((ρ_ (θ.app B)).hom ×ₘ (λ_ (θ.app C)).hom)) (Prod.ext ?_ ?_)
      · show 𝟙 (H₁.obj B) ◁ 𝟙 (θ.app B ≫ 𝟙 (H₂.obj B)) ≫
          𝟙 (𝟙 (H₁.obj B) ≫ θ.app B ≫ 𝟙 (H₂.obj B)) ≫
          (𝟙 (H₁.obj B) ◁ (ρ_ (θ.app B)).hom ≫ (λ_ (θ.app B)).hom) =
          (λ_ (θ.app B ≫ 𝟙 (H₂.obj B))).hom ≫ (ρ_ (θ.app B)).hom
        simp only [whiskerLeft_id, Category.id_comp, leftUnitor_naturality]
      · show 𝟙 (H₁.obj C) ◁ 𝟙 (𝟙 (H₁.obj C) ≫ θ.app C) ≫
          𝟙 (𝟙 (H₁.obj C) ≫ 𝟙 (H₁.obj C) ≫ θ.app C) ≫
          (𝟙 (H₁.obj C) ◁ (λ_ (θ.app C)).hom ≫ (λ_ (θ.app C)).hom) =
          (λ_ (𝟙 (H₁.obj C) ≫ θ.app C)).hom ≫ (λ_ (θ.app C)).hom
        simp only [whiskerLeft_id, Category.id_comp, leftUnitor_naturality]
  · exact assocNat_three S' _ _ _

end Bridge

section Composite

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}

/-- The composite of monoidal transformation data satisfying (MBTA1) satisfies (MBTA1). -/
theorem compMTD_mbta1 (θ : MonoidalTransformationData H₁ H₂)
    (θ' : MonoidalTransformationData H₂ H₃) (h : θ.MBTA1) (h' : θ'.MBTA1) :
    (compMTD θ θ').MBTA1 := by
  intro A B C
  change ((compMTD θ θ').mbta1a A B C).hom = ((compMTD θ θ').mbta1b A B C).hom
  rw [mbta1_iff_prism]
  have key := AssocAxiomPrism.comp ((mbta1_iff_prism θ A B C).1 (h A B C))
    ((mbta1_iff_prism θ' A B C).1 (h' A B C))
    (tensorator S'.tensor (S'.tensorHom (θ.app A) (θ.app B))
        (S'.tensorHom (θ'.app A) (θ'.app B)) (θ.app C) (θ'.app C) ≪≫
      S'.tensorHomIso (tensorator S'.tensor (θ.app A) (θ'.app A) (θ.app B) (θ'.app B))
        (Iso.refl _))
    (tensorator S'.tensor (θ.app (S.tensorObj A B)) (θ'.app (S.tensorObj A B)) (θ.app C)
      (θ'.app C))
    (tensorator S'.tensor (θ.app A) (θ'.app A) (S'.tensorHom (θ.app B) (θ.app C))
        (S'.tensorHom (θ'.app B) (θ'.app C)) ≪≫
      S'.tensorHomIso (Iso.refl _) (tensorator S'.tensor (θ.app B) (θ'.app B) (θ.app C)
        (θ'.app C)))
    (tensorator S'.tensor (θ.app A) (θ'.app A) (θ.app (S.tensorObj B C))
      (θ'.app (S.tensorObj B C)))
  have e₁ := tensorNat_vcomp S' (θ.tensorMod A B) (θ'.tensorMod A B) (idNat (θ.app C))
    (idNat (θ'.app C)) (tensorator S'.tensor (θ.app A) (θ'.app A) (θ.app B) (θ'.app B))
    (Iso.refl _) ((compMTD θ θ').tensorMod A B) (idNat ((compMTD θ θ').app C)) rfl
    (idNat_comp _ _)
  have e₂ := tensorNat_vcomp S' (idNat (θ.app A)) (idNat (θ'.app A)) (θ.tensorMod B C)
    (θ'.tensorMod B C) (Iso.refl _)
    (tensorator S'.tensor (θ.app B) (θ'.app B) (θ.app C) (θ'.app C))
    (idNat ((compMTD θ θ').app A)) ((compMTD θ θ').tensorMod B C) (idNat_comp _ _) rfl
  have eA := assocNat_comp S' (θ.app A) (θ'.app A) (θ.app B) (θ'.app B) (θ.app C) (θ'.app C)
  exact AssocAxiomPrism.congr e₁.symm eA.symm e₂.symm key

/-- The composite of monoidal transformations, with the pasted data, is a monoidal
transformation: the axioms (MBTA1)–(MBTA3) pass to `compMTD`. -/
theorem isMonoidalTransformation_compMTD (θ : MonoidalTransformationData H₁ H₂)
    (θ' : MonoidalTransformationData H₂ H₃) (h : θ.IsMonoidalTransformation)
    (h' : θ'.IsMonoidalTransformation) : (compMTD θ θ').IsMonoidalTransformation :=
  ⟨compMTD_mbta1 θ θ' h.mbta1 h'.mbta1, compMTD_mbta2 θ θ' h.mbta2 h'.mbta2,
    compMTD_mbta3 θ θ' h.mbta3 h'.mbta3⟩

end Composite

end SymBicatGeneral
