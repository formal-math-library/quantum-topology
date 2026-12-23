/-
The first axiom of a monoidal homomorphism as a relation between two pastings of squares.
-/
import Canon.Lemmas.Bicategory.CompositeEnds

/-!
# (HTA1) as a relation between squares

The five associativity squares of the pentagon: `pentagonFirst` and `pentagonLast` are `ω`
tensored with an object, `pentagonMiddle`, `pentagonSecond` and `pentagonFourth` are `ω`
transported along `χ` by `ωSquareAt`.  (HTA1) says that the two pastings of them commute with the
pentagonator of the target and the image of that of the source (`hta1_iff`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- The relation of two pastings of squares, read on the inverse squares. -/
theorem legsComm_iff_inv {D : Type*} [Bicategory D] {a b a' b' : D} {x : a ⟶ b} {x' : a' ⟶ b'}
    {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} (n : u ≫ x' ≅ x ≫ v) (m : u₂ ≫ x' ≅ x ≫ v₂) (s : u ⟶ u₂)
    (t : v ⟶ v₂) : LegsComm n m s t ↔ n.inv ≫ s ▷ x' = x ◁ t ≫ m.inv := by
  unfold LegsComm
  rw [← Iso.inv_comp_eq n, ← Category.assoc, ← Iso.eq_comp_inv m]

/-- A conjugate of a conjugate. -/
theorem conjSquare_trans {D : Type*} [Bicategory D] {a a' b b' : D} {u : a ⟶ a'} {v : b ⟶ b'}
    {x y z : a ⟶ b} {x' y' z' : a' ⟶ b'} (n : u ≫ x' ≅ x ≫ v) (e : x ≅ y) (e' : x' ≅ y')
    (d : y ≅ z) (d' : y' ≅ z') :
    conjSquare (conjSquare n e e') d d' = conjSquare n (e ≪≫ d) (e' ≪≫ d') := by
  ext
  simp [conjSquare]

/-- Isomorphisms whiskered on the right and composed. -/
theorem whiskerRightIso_merge {D : Type*} [Bicategory D] {a b c : D} {u : a ⟶ c} {f g h : a ⟶ b}
    {k : b ⟶ c} (e : u ≅ f ≫ k) (i : f ≅ g) (j : g ≅ h) :
    (e ≪≫ whiskerRightIso i k) ≪≫ whiskerRightIso j k = e ≪≫ whiskerRightIso (i ≪≫ j) k := by
  ext
  simp

section Pastings

variable {D : Type*} [Bicategory D]

/-- The pasting of the first side of the pentagon, over plain cells. -/
theorem core_pentagonLeft
    {P₀ P₁ P₂ P₃ P₅ A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ G₀ G₁ G₂ G₃ : D}
    {x₀ : P₀ ⟶ A₀} {y₀ : A₀ ⟶ B₀} {z₀ : B₀ ⟶ G₀} {x₁ : P₁ ⟶ A₁} {y₁ : A₁ ⟶ B₁} {z₁ : B₁ ⟶ G₁}
    {x₂ : P₂ ⟶ A₂} {y₂ : A₂ ⟶ B₂} {z₂ : B₂ ⟶ G₂} {x₃ : P₃ ⟶ A₃} {y₃ : A₃ ⟶ B₃} {z₃ : B₃ ⟶ G₃}
    {X₀ : P₀ ⟶ B₀} {X₁ : P₁ ⟶ B₁} {X₂ : P₂ ⟶ B₂} {X₃ : P₃ ⟶ B₃}
    {q₁ : G₀ ⟶ G₁} {q₂ : G₁ ⟶ G₂} {q₃ : G₂ ⟶ G₃} {p₁ : P₀ ⟶ P₁} {p₂ : P₁ ⟶ P₂} {p₃ : P₂ ⟶ P₃}
    {p₄ : P₀ ⟶ P₅} {p₅ : P₅ ⟶ P₃} {r₁ r₁' : B₀ ⟶ B₁} {r₃ r₃' : B₂ ⟶ B₃} {aM : A₁ ⟶ A₂}
    (s₀ : x₀ ≫ y₀ ≅ X₀) (s₁ : x₁ ≫ y₁ ≅ X₁) (s₂ : x₂ ≫ y₂ ≅ X₂) (s₃ : x₃ ≫ y₃ ≅ X₃)
    (ν₁ : r₁' ≫ z₁ ≅ z₀ ≫ q₁) (c₁ : r₁' ≅ r₁) (I₁ : x₀ ≫ y₀ ≫ r₁ ≅ p₁ ≫ x₁ ≫ y₁)
    (ω : y₁ ≫ z₁ ≫ q₂ ≅ aM ≫ y₂ ≫ z₂) (aN : x₁ ≫ aM ≅ p₂ ≫ x₂)
    (ν₃ : r₃' ≫ z₃ ≅ z₂ ≫ q₃) (c₃ : r₃' ≅ r₃) (I₃ : x₂ ≫ y₂ ≫ r₃ ≅ p₃ ≫ x₃ ≫ y₃)
    (P : p₁ ≫ p₂ ≫ p₃ ⟶ p₄ ≫ p₅)
    {N₁ : p₁ ≫ X₁ ≅ X₀ ≫ r₁} {N₃ : p₃ ≫ X₃ ≅ X₂ ≫ r₃} {σ₁ : p₁ ≫ X₁ ≅ X₀ ≫ r₁'}
    {σ₃ : p₃ ≫ X₃ ≅ X₂ ≫ r₃'} (hσ₁ : σ₁ = N₁ ≪≫ whiskerLeftIso X₀ c₁.symm)
    (hσ₃ : σ₃ = N₃ ≪≫ whiskerLeftIso X₂ c₃.symm)
    (h₁ : s₀.hom ▷ r₁ ≫ N₁.inv = (α_ _ _ _).hom ≫ I₁.hom ≫ p₁ ◁ s₁.hom)
    (h₃ : s₂.hom ▷ r₃ ≫ N₃.inv = (α_ _ _ _).hom ≫ I₃.hom ≫ p₃ ◁ s₃.hom) :
    (𝟙 (x₀ ≫ y₀ ≫ z₀ ≫ q₁ ≫ q₂ ≫ q₃) ⊗≫
      (x₀ ≫ y₀) ◁ (ν₁.inv ≫ c₁.hom ▷ z₁) ▷ (q₂ ≫ q₃) ⊗≫
      I₁.hom ▷ (z₁ ≫ q₂ ≫ q₃) ⊗≫
      (p₁ ≫ x₁) ◁ ω.hom ▷ q₃ ⊗≫
      p₁ ◁ aN.hom ▷ (y₂ ≫ z₂ ≫ q₃) ⊗≫
      (p₁ ≫ p₂ ≫ x₂ ≫ y₂) ◁ (ν₃.inv ≫ c₃.hom ▷ z₃) ⊗≫
      (p₁ ≫ p₂) ◁ I₃.hom ▷ z₃ ⊗≫
      P ▷ (x₃ ≫ y₃ ≫ z₃) ⊗≫ 𝟙 (p₄ ≫ p₅ ≫ x₃ ≫ y₃ ≫ z₃)) =
    (whiskerLeftIso x₀ (α_ y₀ z₀ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((α_ x₀ y₀ z₀).symm ≪≫ whiskerRightIso s₀ z₀) _).hom ≫
      ((sqVPaste (pasteNat σ₁ ν₁)
        (sqVPaste (conjSquare (pasteNat aN.symm (ω.symm ≪≫ (α_ _ _ _).symm))
          ((α_ x₁ y₁ z₁).symm ≪≫ whiskerRightIso s₁ z₁)
          ((α_ x₂ y₂ z₂).symm ≪≫ whiskerRightIso s₂ z₂)) (pasteNat σ₃ ν₃))).inv ≫
        P ▷ (X₃ ≫ z₃)) ≫
      (α_ _ _ _ ≪≫ whiskerLeftIso p₄ (whiskerLeftIso p₅
        ((α_ x₃ y₃ z₃).symm ≪≫ whiskerRightIso s₃ z₃).symm)).hom := by
  subst hσ₁ hσ₃
  simp only [sqVPaste, pasteNat, conjSquare, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (s₀.hom ▷ (z₀ ≫ q₁) ≫ X₀ ◁ (ν₁.inv ≫ c₁.hom ▷ z₁)) ▷ (q₂ ≫ q₃) ⊗≫
          N₁.inv ▷ (z₁ ≫ q₂ ≫ q₃) ⊗≫
          p₁ ◁ s₁.inv ▷ (z₁ ≫ q₂ ≫ q₃) ⊗≫ (p₁ ≫ x₁) ◁ ω.hom ▷ q₃ ⊗≫
          p₁ ◁ aN.hom ▷ (y₂ ≫ z₂ ≫ q₃) ⊗≫
          (p₁ ≫ p₂) ◁ (s₂.hom ▷ (z₂ ≫ q₃) ≫ X₂ ◁ (ν₃.inv ≫ c₃.hom ▷ z₃)) ⊗≫
          (p₁ ≫ p₂) ◁ N₃.inv ▷ z₃ ⊗≫
          (P ▷ (X₃ ≫ z₃) ≫ (p₄ ≫ p₅) ◁ (s₃.inv ▷ z₃)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (x₀ ≫ y₀) ◁ (ν₁.inv ≫ c₁.hom ▷ z₁) ▷ (q₂ ≫ q₃) ⊗≫
          (s₀.hom ▷ r₁ ≫ N₁.inv) ▷ (z₁ ≫ q₂ ≫ q₃) ⊗≫
          p₁ ◁ s₁.inv ▷ (z₁ ≫ q₂ ≫ q₃) ⊗≫ (p₁ ≫ x₁) ◁ ω.hom ▷ q₃ ⊗≫
          p₁ ◁ aN.hom ▷ (y₂ ≫ z₂ ≫ q₃) ⊗≫
          (p₁ ≫ p₂) ◁ ((x₂ ≫ y₂) ◁ (ν₃.inv ≫ c₃.hom ▷ z₃)) ⊗≫
          (p₁ ≫ p₂) ◁ (s₂.hom ▷ r₃ ≫ N₃.inv) ▷ z₃ ⊗≫
          ((p₁ ≫ p₂ ≫ p₃) ◁ (s₃.inv ▷ z₃) ≫ P ▷ ((x₃ ≫ y₃) ≫ z₃)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange s₂.hom, ← whisker_exchange P]
      bicategory
    _ = 𝟙 _ ⊗≫ (x₀ ≫ y₀) ◁ (ν₁.inv ≫ c₁.hom ▷ z₁) ▷ (q₂ ≫ q₃) ⊗≫
          I₁.hom ▷ (z₁ ≫ q₂ ≫ q₃) ⊗≫
          p₁ ◁ (s₁.hom ≫ s₁.inv) ▷ (z₁ ≫ q₂ ≫ q₃) ⊗≫ (p₁ ≫ x₁) ◁ ω.hom ▷ q₃ ⊗≫
          p₁ ◁ aN.hom ▷ (y₂ ≫ z₂ ≫ q₃) ⊗≫
          (p₁ ≫ p₂) ◁ ((x₂ ≫ y₂) ◁ (ν₃.inv ≫ c₃.hom ▷ z₃)) ⊗≫
          (p₁ ≫ p₂) ◁ I₃.hom ▷ z₃ ⊗≫
          (p₁ ≫ p₂ ≫ p₃) ◁ (s₃.hom ≫ s₃.inv) ▷ z₃ ⊗≫
          P ▷ ((x₃ ≫ y₃) ≫ z₃) ⊗≫ 𝟙 _ := by
      rw [h₁, h₃]; bicategory
    _ = _ := by
      rw [Iso.hom_inv_id, Iso.hom_inv_id]; bicategory

/-- The pasting of the second side of the pentagon, over plain cells. -/
theorem core_pentagonRight
    {P₀ P₃ P₄ A₀ A₃ A₄ A₅ B₀ B₃ B₄ G₀ G₁ G₂ G₃ G₄ : D}
    {x₀ : P₀ ⟶ A₀} {y₀ : A₀ ⟶ B₀} {z₀ : B₀ ⟶ G₀} {x₃ : P₃ ⟶ A₃} {y₃ : A₃ ⟶ B₃} {z₃ : B₃ ⟶ G₃}
    {x₄ l : P₄ ⟶ A₄} {j : A₄ ⟶ B₄} {k : B₄ ⟶ G₄} {m x₅ : P₄ ⟶ A₅} {n : A₅ ⟶ B₄}
    {X₀ : P₀ ⟶ B₀} {X₃ : P₃ ⟶ B₃} {W : P₄ ⟶ B₄} {a₃ : A₀ ⟶ A₄} {a₆ : A₅ ⟶ A₃}
    {q₁ : G₀ ⟶ G₁} {q₂ : G₁ ⟶ G₂} {q₃ : G₂ ⟶ G₃} {q₄ : G₀ ⟶ G₄} {q₅ : G₄ ⟶ G₃}
    {p₄ : P₀ ⟶ P₄} {p₅ : P₄ ⟶ P₃}
    (s₀ : x₀ ≫ y₀ ≅ X₀) (s₃ : x₃ ≫ y₃ ≅ X₃) (S₄ : x₄ ≫ j ≅ W) (S₆ : x₅ ≫ n ≅ W)
    (T : q₁ ≫ q₂ ≫ q₃ ⟶ q₄ ≫ q₅) (ω₃ : y₀ ≫ z₀ ≫ q₄ ≅ a₃ ≫ j ≫ k)
    (aN₃ : x₀ ≫ a₃ ≅ p₄ ≫ x₄) (u : x₄ ≅ l) (I : l ≫ j ≅ m ≫ n)
    (ω₆ : n ≫ k ≫ q₅ ≅ a₆ ≫ y₃ ≫ z₃) (v : m ≅ x₅) (aN₆ : x₅ ≫ a₆ ≅ p₅ ≫ x₃)
    (hI : u.hom ▷ j ≫ I.hom ≫ v.hom ▷ n = S₄.hom ≫ S₆.inv) :
    (𝟙 (x₀ ≫ y₀ ≫ z₀ ≫ q₁ ≫ q₂ ≫ q₃) ⊗≫
      (x₀ ≫ y₀ ≫ z₀) ◁ T ⊗≫
      x₀ ◁ ω₃.hom ▷ q₅ ⊗≫
      (aN₃.hom ≫ p₄ ◁ u.hom) ▷ (j ≫ k ≫ q₅) ⊗≫
      p₄ ◁ I.hom ▷ (k ≫ q₅) ⊗≫
      (p₄ ≫ m) ◁ ω₆.hom ⊗≫
      p₄ ◁ (v.hom ▷ a₆ ≫ aN₆.hom) ▷ (y₃ ≫ z₃) ⊗≫ 𝟙 (p₄ ≫ p₅ ≫ x₃ ≫ y₃ ≫ z₃)) =
    (whiskerLeftIso x₀ (α_ y₀ z₀ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((α_ x₀ y₀ z₀).symm ≪≫ whiskerRightIso s₀ z₀) _).hom ≫
      ((X₀ ≫ z₀) ◁ T ≫
        (sqVPaste
          (conjSquare (pasteNat aN₃.symm (ω₃.symm ≪≫ (α_ _ _ _).symm))
            ((α_ x₀ y₀ z₀).symm ≪≫ whiskerRightIso s₀ z₀)
            ((α_ x₄ j k).symm ≪≫ whiskerRightIso S₄ k))
          (conjSquare (pasteNat aN₆.symm (ω₆.symm ≪≫ (α_ _ _ _).symm))
            ((α_ x₅ n k).symm ≪≫ whiskerRightIso S₆ k)
            ((α_ x₃ y₃ z₃).symm ≪≫ whiskerRightIso s₃ z₃))).inv) ≫
      (α_ _ _ _ ≪≫ whiskerLeftIso p₄ (whiskerLeftIso p₅
        ((α_ x₃ y₃ z₃).symm ≪≫ whiskerRightIso s₃ z₃).symm)).hom := by
  simp only [sqVPaste, pasteNat, conjSquare, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (s₀.hom ▷ (z₀ ≫ q₁ ≫ q₂ ≫ q₃) ≫ X₀ ◁ z₀ ◁ T) ⊗≫
          s₀.inv ▷ (z₀ ≫ q₄ ≫ q₅) ⊗≫ x₀ ◁ ω₃.hom ▷ q₅ ⊗≫ aN₃.hom ▷ (j ≫ k ≫ q₅) ⊗≫
          p₄ ◁ (S₄.hom ≫ S₆.inv) ▷ (k ≫ q₅) ⊗≫
          (p₄ ≫ x₅) ◁ ω₆.hom ⊗≫ p₄ ◁ aN₆.hom ▷ (y₃ ≫ z₃) ⊗≫
          p₄ ◁ p₅ ◁ (s₃.hom ≫ s₃.inv) ▷ z₃ ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (x₀ ≫ y₀) ◁ z₀ ◁ T ⊗≫
          (s₀.hom ≫ s₀.inv) ▷ (z₀ ≫ q₄ ≫ q₅) ⊗≫ x₀ ◁ ω₃.hom ▷ q₅ ⊗≫
          aN₃.hom ▷ (j ≫ k ≫ q₅) ⊗≫
          p₄ ◁ (u.hom ▷ j ≫ I.hom ≫ v.hom ▷ n) ▷ (k ≫ q₅) ⊗≫
          (p₄ ≫ x₅) ◁ ω₆.hom ⊗≫ p₄ ◁ aN₆.hom ▷ (y₃ ≫ z₃) ⊗≫
          p₄ ◁ p₅ ◁ (s₃.hom ≫ s₃.inv) ▷ z₃ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, hI]; bicategory
    _ = 𝟙 _ ⊗≫ (x₀ ≫ y₀) ◁ z₀ ◁ T ⊗≫ x₀ ◁ ω₃.hom ▷ q₅ ⊗≫
          (aN₃.hom ≫ p₄ ◁ u.hom) ▷ (j ≫ k ≫ q₅) ⊗≫ p₄ ◁ I.hom ▷ (k ≫ q₅) ⊗≫
          p₄ ◁ (v.hom ▷ (n ≫ k ≫ q₅) ≫ x₅ ◁ ω₆.hom) ⊗≫ p₄ ◁ aN₆.hom ▷ (y₃ ≫ z₃) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, Iso.hom_inv_id]; bicategory
    _ = _ := by
      rw [← whisker_exchange]; bicategory

/-- The image of a square between merged 1-cells, through the merges. -/
theorem core_tensor_split {D₂ : Type*} [Bicategory D₂] (T : D₂ ⥤ᵖ D) {a b c a' b' c' : D₂}
    {x : a ⟶ b} {y : b ⟶ c} {X : a ⟶ c} {x' : a' ⟶ b'} {y' : b' ⟶ c'} {X' : a' ⟶ c'}
    {q : c ⟶ c'} {p : a ⟶ a'} (u : x ≫ y ⟶ X) (u' : x' ≫ y' ⟶ X') (σ : X ≫ q ⟶ p ≫ X')
    (w : x ≫ y ≫ q ⟶ p ≫ x' ≫ y')
    (h : u ▷ q ≫ σ = (α_ _ _ _).hom ≫ w ≫ p ◁ u') :
    ((T.mapComp x y).inv ≫ T.map₂ u) ▷ T.map q ≫
        (((T.mapComp X q).inv ≫ T.map₂ σ) ≫ (T.mapComp p X').hom) =
      (α_ _ _ _).hom ≫
        (T.map x ◁ (T.mapComp y q).inv ≫ (T.mapComp x (y ≫ q)).inv ≫ T.map₂ w ≫
          (T.mapComp p (x' ≫ y')).hom ≫ T.map p ◁ (T.mapComp x' y').hom) ≫
        T.map p ◁ ((T.mapComp x' y').inv ≫ T.map₂ u') := by
  calc
    _ = (T.mapComp x y).inv ▷ T.map q ≫ (T.mapComp (x ≫ y) q).inv ≫
          T.map₂ (u ▷ q ≫ σ) ≫ (T.mapComp p X').hom := by
      simp [Pseudofunctor.map₂_whisker_right]
    _ = _ := by
      rw [h]
      simp [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_associator]

/-- Images of an interchange through merges and contracted identities. -/
theorem core_tensor_interchange {D₂ : Type*} [Bicategory D₂] (T : D₂ ⥤ᵖ D) {a b b' c : D₂}
    {x l : a ⟶ b} {j : b ⟶ c} {m x' : a ⟶ b'} {n : b' ⟶ c} {W₁ W W₂ : a ⟶ c} (u : x ⟶ l)
    (i : l ≫ j ⟶ m ≫ n) (v : m ⟶ x') (s : x ≫ j ⟶ W₁) (w : W₁ ⟶ W) (w' : W ⟶ W₂)
    (s' : W₂ ⟶ x' ≫ n) (h : u ▷ j ≫ i ≫ v ▷ n = s ≫ w ≫ w' ≫ s') :
    T.map₂ u ▷ T.map j ≫ ((T.mapComp l j).inv ≫ T.map₂ i ≫ (T.mapComp m n).hom) ≫
        T.map₂ v ▷ T.map n =
      (((T.mapComp x j).inv ≫ T.map₂ s) ≫ T.map₂ w) ≫
        T.map₂ w' ≫ T.map₂ s' ≫ (T.mapComp x' n).hom := by
  calc
    _ = (T.mapComp x j).inv ≫ T.map₂ (u ▷ j ≫ i ≫ v ▷ n) ≫ (T.mapComp x' n).hom := by
      simp [Pseudofunctor.map₂_whisker_right]
    _ = _ := by
      rw [h]; simp

/-- A square with a reassociated end, against the cell it is built from. -/
theorem core_pentagon_fst {a b c a' b' c' : D} {x : a ⟶ b} {y : b ⟶ c} {x' : a' ⟶ b'}
    {y' : b' ⟶ c'} {q : c ⟶ c'} {p : a ⟶ a'} (e : p ≫ x' ≫ y' ≅ x ≫ y ≫ q) :
    (Iso.refl (x ≫ y)).hom ▷ q ≫ (e ≪≫ (α_ _ _ _).symm).inv =
      (α_ _ _ _).hom ≫ e.symm.hom ≫ p ◁ (Iso.refl (x' ≫ y')).hom := by
  simp

/-- The unitors of a contracted identity. -/
theorem core_pentagon_snd (a : D) :
    (ρ_ (𝟙 a)).hom ▷ 𝟙 a ≫ (Iso.refl (𝟙 a ≫ 𝟙 a)).inv =
      (α_ _ _ _).hom ≫ (Iso.refl (𝟙 a ≫ 𝟙 a ≫ 𝟙 a)).hom ≫ 𝟙 a ◁ (ρ_ (𝟙 a)).hom := by
  bicategory

end Pastings

namespace MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

section

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S}
  {U' : TensorUnit S'} (H : MonoidalHomomorphismData U U')

/-- The square of `ω_{A,B,C} ⊗ 1`. -/
def pentagonFirst (A B C D : M) :
    S'.tensorHom (S'.assocApp (H.obj A) (H.obj B) (H.obj C)) (𝟙 (H.obj D)) ≫
        H.tensorEnd (H.χRight A B C) (𝟙 (H.obj D)) ≅
      H.tensorEnd (H.χLeft A B C) (𝟙 (H.obj D)) ≫
        H.map (S.tensorHom (S.assocApp A B C) (𝟙 D)) :=
  H.tensorSquare (H.ωSquare A B C) (H.idSquare D)

/-- The square of `ω_{A,B⊗C,D}` along `χ_{B,C}`. -/
def pentagonMiddle (A B C D : M) :
    S'.assocApp (H.obj A) (S'.tensorObj (H.obj B) (H.obj C)) (H.obj D) ≫
        H.tensorEnd (𝟙 (H.obj A)) (H.χLeft B C D) ≅
      H.tensorEnd (H.χRight A B C) (𝟙 (H.obj D)) ≫
        H.map (S.assocApp A (S.tensorObj B C) D) :=
  H.ωSquareAt (𝟙 _) (H.χApp B C) (𝟙 _)

/-- The square of `1 ⊗ ω_{B,C,D}`. -/
def pentagonLast (A B C D : M) :
    S'.tensorHom (𝟙 (H.obj A)) (S'.assocApp (H.obj B) (H.obj C) (H.obj D)) ≫
        H.tensorEnd (𝟙 (H.obj A)) (H.χRight B C D) ≅
      H.tensorEnd (𝟙 (H.obj A)) (H.χLeft B C D) ≫
        H.map (S.tensorHom (𝟙 A) (S.assocApp B C D)) :=
  H.tensorSquare (H.idSquare A) (H.ωSquare B C D)

/-- The square of `ω_{A⊗B,C,D}` along `χ_{A,B}`. -/
def pentagonSecond (A B C D : M) :
    S'.assocApp (S'.tensorObj (H.obj A) (H.obj B)) (H.obj C) (H.obj D) ≫
        H.tensorEnd (H.χApp A B) (H.χApp C D) ≅
      H.tensorEnd (H.χLeft A B C) (𝟙 (H.obj D)) ≫
        H.map (S.assocApp (S.tensorObj A B) C D) :=
  conjSquare (H.ωSquareAt (H.χApp A B) (𝟙 _) (𝟙 _)) (Iso.refl _)
    (H.tensorEndIso (Iso.refl _) (H.unitEnd C D))

/-- The square of `ω_{A,B,C⊗D}` along `χ_{C,D}`. -/
def pentagonFourth (A B C D : M) :
    S'.assocApp (H.obj A) (H.obj B) (S'.tensorObj (H.obj C) (H.obj D)) ≫
        H.tensorEnd (𝟙 (H.obj A)) (H.χRight B C D) ≅
      H.tensorEnd (H.χApp A B) (H.χApp C D) ≫
        H.map (S.assocApp A B (S.tensorObj C D)) :=
  conjSquare (H.ωSquareAt (𝟙 _) (𝟙 _) (H.χApp C D))
    (H.tensorEndIso (H.unitEnd A B) (Iso.refl _)) (Iso.refl _)

theorem pentagonSecond_eq (A B C D : M) :
    H.pentagonSecond A B C D =
      conjSquare (pasteNat (S'.assocNat (H.χApp A B) (𝟙 (H.obj C)) (𝟙 (H.obj D))).symm
          ((H.ω (S.tensorObj A B) C D).symm ≪≫ (α_ _ _ _).symm))
        (H.splitLeft (H.χApp A B) (𝟙 _) (𝟙 _))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso ((tensorator S'.tensor _ _ _ _ ≪≫
          S'.tensorHomIso (ρ_ (H.χApp A B)) (Iso.refl _)) ≪≫
            S'.tensorHomIso (Iso.refl _) (H.unitEnd C D)) _) := by
  refine (conjSquare_trans _ _ _ _ _).trans ?_
  congr 1
  · exact Iso.trans_refl _
  · exact whiskerRightIso_merge _ _ _

theorem pentagonFourth_eq (A B C D : M) :
    H.pentagonFourth A B C D =
      conjSquare (pasteNat (S'.assocNat (𝟙 (H.obj A)) (𝟙 (H.obj B)) (H.χApp C D)).symm
          ((H.ω A B (S.tensorObj C D)).symm ≪≫ (α_ _ _ _).symm))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso ((tensorator S'.tensor _ _ _ _ ≪≫
          S'.tensorHomIso (Iso.refl _) (ρ_ (H.χApp C D))) ≪≫
            S'.tensorHomIso (H.unitEnd A B) (Iso.refl _)) _)
        (H.splitRight (𝟙 _) (𝟙 _) (H.χApp C D)) := by
  refine (conjSquare_trans _ _ _ _ _).trans ?_
  congr 1
  · exact whiskerRightIso_merge _ _ _
  · exact Iso.trans_refl _

/-- The first component of the interchange of two unit ends. -/
theorem unitEnd_interchange_fst (A B : M) :
    𝟙 (H.χApp A B) ▷ 𝟙 _ ≫ (idNat (H.χApp A B)).hom ≫
        (S'.tensorIdIso (H.obj A) (H.obj B)).inv ▷ H.χApp A B =
      (ρ_ (H.χApp A B)).hom ≫ 𝟙 _ ≫ (H.unitEnd A B).inv ≫ 𝟙 _ := by
  simp [idNat, unitEnd]

/-- The second component of the interchange of two unit ends. -/
theorem unitEnd_interchange_snd (C D : M) :
    (S'.tensorIdIso (H.obj C) (H.obj D)).hom ▷ H.χApp C D ≫ (idNat (H.χApp C D)).inv ≫
        𝟙 (H.χApp C D) ▷ 𝟙 _ =
      𝟙 _ ≫ (H.unitEnd C D).hom ≫ 𝟙 _ ≫ (ρ_ (H.χApp C D)).inv := by
  simp [idNat, unitEnd]

/-- The outer paths of (HTA1) and the ends of the pasted squares. -/
def pentagonSourceIso (A B C D : M) :
    H.hta1Source A B C D ≅ H.tensorEnd (H.χLeft A B C) (𝟙 (H.obj D)) ≫
      H.map (S.tensorHom (S.assocApp A B C) (𝟙 D)) ≫
        H.map (S.assocApp A (S.tensorObj B C) D) ≫
          H.map (S.tensorHom (𝟙 A) (S.assocApp B C D)) :=
  whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (H.splitLeft (H.χApp A B) (𝟙 _) (𝟙 _)) _

/-- The end of the pasted squares and the lower path of (HTA1). -/
def pentagonTargetIso (A B C D : M) :
    (S'.assocApp (S'.tensorObj (H.obj A) (H.obj B)) (H.obj C) (H.obj D) ≫
        S'.assocApp (H.obj A) (H.obj B) (S'.tensorObj (H.obj C) (H.obj D))) ≫
      H.tensorEnd (𝟙 (H.obj A)) (H.χRight B C D) ≅ H.hta1Target A B C D :=
  α_ _ _ _ ≪≫ whiskerLeftIso _
    (whiskerLeftIso _ (H.splitRight (𝟙 _) (𝟙 _) (H.χApp C D)).symm)

theorem hta1Left_eq (π' : Pentagonator S') (A B C D : M) :
    H.hta1Left π' A B C D = (H.pentagonSourceIso A B C D).hom ≫
      ((sqVPaste (H.pentagonFirst A B C D)
          (sqVPaste (H.pentagonMiddle A B C D) (H.pentagonLast A B C D))).inv ≫
        (π'.app (H.obj A) (H.obj B) (H.obj C) (H.obj D)).hom ▷
          H.tensorEnd (𝟙 (H.obj A)) (H.χRight B C D)) ≫
      (H.pentagonTargetIso A B C D).hom := by
  exact core_pentagonLeft _ _ _ _ (H.χNat (S.assocApp A B C) (𝟙 D))
    (S'.tensorHomIso (Iso.refl _) (H.mapId D)) _ (H.ω A (S.tensorObj B C) D)
    (S'.assocNat (𝟙 (H.obj A)) (H.χApp B C) (𝟙 (H.obj D))) (H.χNat (𝟙 A) (S.assocApp B C D))
    (S'.tensorHomIso (H.mapId A) (Iso.refl _)) _ _
    (H.tensorNat_idSquare_right (H.ωSquare A B C) D)
    (H.tensorNat_idSquare_left A (H.ωSquare B C D))
    (core_tensor_split S'.tensor
      (x := (S'.tensorHom (H.χApp A B) (𝟙 (H.obj C)) ×ₘ 𝟙 (H.obj D)))
      (y := (H.χApp (S.tensorObj A B) C ×ₘ 𝟙 (H.obj D)))
      (X := (H.χLeft A B C ×ₘ 𝟙 (H.obj D)))
      (x' := (S'.tensorHom (𝟙 (H.obj A)) (H.χApp B C) ×ₘ 𝟙 (H.obj D)))
      (y' := (H.χApp A (S.tensorObj B C) ×ₘ 𝟙 (H.obj D)))
      (X' := (H.χRight A B C ×ₘ 𝟙 (H.obj D)))
      (q := (H.map (S.assocApp A B C) ×ₘ 𝟙 (H.obj D)))
      (p := (S'.assocApp (H.obj A) (H.obj B) (H.obj C) ×ₘ 𝟙 (H.obj D)))
      (Iso.prod (Iso.refl _) (ρ_ (𝟙 (H.obj D)))).hom
      (Iso.prod (Iso.refl _) (ρ_ (𝟙 (H.obj D)))).hom
      (Iso.prod (H.ωSquare A B C) (Iso.refl _)).inv
      (Iso.prod (H.ωFig A B C).symm (Iso.refl _)).hom
      (Prod.ext (core_pentagon_fst _) (core_pentagon_snd _)))
    (core_tensor_split S'.tensor
      (x := (𝟙 (H.obj A) ×ₘ S'.tensorHom (H.χApp B C) (𝟙 (H.obj D))))
      (y := (𝟙 (H.obj A) ×ₘ H.χApp (S.tensorObj B C) D))
      (X := (𝟙 (H.obj A) ×ₘ H.χLeft B C D))
      (x' := (𝟙 (H.obj A) ×ₘ S'.tensorHom (𝟙 (H.obj B)) (H.χApp C D)))
      (y' := (𝟙 (H.obj A) ×ₘ H.χApp B (S.tensorObj C D)))
      (X' := (𝟙 (H.obj A) ×ₘ H.χRight B C D))
      (q := (𝟙 (H.obj A) ×ₘ H.map (S.assocApp B C D)))
      (p := (𝟙 (H.obj A) ×ₘ S'.assocApp (H.obj B) (H.obj C) (H.obj D)))
      (Iso.prod (ρ_ (𝟙 (H.obj A))) (Iso.refl _)).hom
      (Iso.prod (ρ_ (𝟙 (H.obj A))) (Iso.refl _)).hom
      (Iso.prod (Iso.refl _) (H.ωSquare B C D)).inv
      (Iso.prod (Iso.refl _) (H.ωFig B C D).symm).hom
      (Prod.ext (core_pentagon_snd _) (core_pentagon_fst _)))

theorem hta1Right_eq (π : Pentagonator S) (A B C D : M) :
    H.hta1Right π A B C D = (H.pentagonSourceIso A B C D).hom ≫
      (H.tensorEnd (H.χLeft A B C) (𝟙 (H.obj D)) ◁
          ((H.mapComp₃ _ _ _).symm ≪≫ H.map₂Iso (π.app A B C D) ≪≫ H.mapComp _ _).hom ≫
        (sqVPaste (H.pentagonSecond A B C D) (H.pentagonFourth A B C D)).inv) ≫
      (H.pentagonTargetIso A B C D).hom := by
  rw [pentagonSecond_eq, pentagonFourth_eq]
  exact core_pentagonRight _ _ _ _ _ (H.ω (S.tensorObj A B) C D)
    (S'.assocNat (H.χApp A B) (𝟙 (H.obj C)) (𝟙 (H.obj D)))
    (S'.tensorHomIso (Iso.refl (H.χApp A B)) (S'.tensorIdIso (H.obj C) (H.obj D)))
    (S'.tensorNat (idNat (H.χApp A B)) (idNat (H.χApp C D)).symm)
    (H.ω A B (S.tensorObj C D))
    (S'.tensorHomIso (S'.tensorIdIso (H.obj A) (H.obj B)).symm (Iso.refl (H.χApp C D)))
    (S'.assocNat (𝟙 (H.obj A)) (𝟙 (H.obj B)) (H.χApp C D))
    (core_tensor_interchange S'.tensor
      (x := (H.χApp A B ×ₘ S'.tensorHom (𝟙 (H.obj C)) (𝟙 (H.obj D))))
      (l := (H.χApp A B ×ₘ 𝟙 (S'.tensorObj (H.obj C) (H.obj D))))
      (j := (𝟙 (H.obj (S.tensorObj A B)) ×ₘ H.χApp C D))
      (m := (𝟙 (S'.tensorObj (H.obj A) (H.obj B)) ×ₘ H.χApp C D))
      (x' := (S'.tensorHom (𝟙 (H.obj A)) (𝟙 (H.obj B)) ×ₘ H.χApp C D))
      (n := (H.χApp A B ×ₘ 𝟙 (H.obj (S.tensorObj C D))))
      (Iso.prod (Iso.refl _) (S'.tensorIdIso (H.obj C) (H.obj D))).hom
      (Iso.prod (idNat (H.χApp A B)) (idNat (H.χApp C D)).symm).hom
      (Iso.prod (S'.tensorIdIso (H.obj A) (H.obj B)).symm (Iso.refl _)).hom
      (Iso.prod (ρ_ (H.χApp A B)) (Iso.refl _)).hom
      (Iso.prod (Iso.refl _) (H.unitEnd C D)).hom
      (Iso.prod (H.unitEnd A B) (Iso.refl _)).inv
      (Iso.prod (Iso.refl _) (ρ_ (H.χApp C D))).inv
      (Prod.ext (H.unitEnd_interchange_fst A B) (H.unitEnd_interchange_snd C D)))

end

/-- (HTA1) is the relation of the two pastings of squares with the two pentagonators. -/
theorem hta1_iff {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
    (H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit) :
    H.HTA1 MB MB' ↔ ∀ A B C D : M,
      LegsComm
        (sqVPaste (H.pentagonFirst A B C D)
          (sqVPaste (H.pentagonMiddle A B C D) (H.pentagonLast A B C D)))
        (sqVPaste (H.pentagonSecond A B C D) (H.pentagonFourth A B C D))
        (MB'.pentagonator.app (H.obj A) (H.obj B) (H.obj C) (H.obj D)).hom
        ((H.mapComp₃ _ _ _).symm ≪≫ H.map₂Iso (MB.pentagonator.app A B C D) ≪≫
          H.mapComp _ _).hom := by
  refine forall₄_congr fun A B C D => ?_
  change H.hta1Left MB'.pentagonator A B C D = H.hta1Right MB.pentagonator A B C D ↔ _
  rw [hta1Left_eq, hta1Right_eq, Iso.cancel_iso_hom_left, Iso.cancel_iso_hom_right,
    legsComm_iff_inv]

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
