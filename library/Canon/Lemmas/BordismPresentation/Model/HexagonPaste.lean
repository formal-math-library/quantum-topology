/-
The pasting which normalises the two sides of a hexagon equation.
-/
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The pasting of the hexagon equation

In a bicategory, the two sides of the hexagon equation of a braided multiplication are compared
after all structure 1-cells are contracted to one: each side becomes a composite of three cells,
each into one contracted structure 1-cell followed by the next composite.

## Main results

* `BordismPresentation.Model.paste_hexagon`: the equation follows from that of the composites.
-/

open CategoryTheory Bicategory

namespace BordismPresentation

namespace Model

variable {B : Type*} [Bicategory B] {x₀ x₁ x₂ x₃ y₀ y₁ w : B}

/-- **The hexagon pasting.** The 1-cells `a`, `s`, `a'` are the three structure cells of one
side, which `c₁`, `c₂` contract; `p`, `a''`, `q` are those of the other side, and `p`, `q` are
first replaced by `p'`, `q'` by `k₁`, `k₃`, then contracted by `c₄`, `c₃`.  The cell `H` compares
the two sides, and `e` their contractions. -/
theorem paste_hexagon {a : x₀ ⟶ x₁} {s : x₁ ⟶ x₂} {a' : x₂ ⟶ x₃} {p p' : x₀ ⟶ y₀}
    {a'' : y₀ ⟶ y₁} {q q' : y₁ ⟶ x₃} {sa : x₁ ⟶ x₃} {C : x₀ ⟶ x₃} {aq : y₀ ⟶ x₃}
    {C' : x₀ ⟶ x₃} {M : x₁ ⟶ w} {M' : x₃ ⟶ w} {L : x₀ ⟶ w} {L' : x₂ ⟶ w} {Lp : y₀ ⟶ w}
    {Mq : y₁ ⟶ w} (α₁ : L ⟶ a ≫ M) (R : M ⟶ s ≫ L') (α₂ : L' ⟶ a' ≫ M')
    (S₁ : L ⟶ p ≫ Lp) (α₃ : Lp ⟶ a'' ≫ Mq) (S₃ : Mq ⟶ q ≫ M')
    (k₁ : p ⟶ p') (k₃ : q ⟶ q') (c₂ : s ≫ a' ≅ sa) (c₁ : a ≫ sa ≅ C)
    (c₄ : a'' ≫ q' ⟶ aq) (c₃ : p' ≫ aq ⟶ C') (e : C' ⟶ C)
    (H : p ≫ a'' ≫ q ⟶ a ≫ s ≫ a')
    (hH : H ≫ a ◁ c₂.hom ≫ c₁.hom = k₁ ▷ (a'' ≫ q) ≫ p' ◁ (a'' ◁ k₃ ≫ c₄) ≫ c₃ ≫ e)
    (h : α₁ ≫ a ◁ (R ≫ s ◁ α₂ ≫ (α_ _ _ _).inv ≫ c₂.hom ▷ M') ≫ (α_ _ _ _).inv ≫ c₁.hom ▷ M' =
      ((S₁ ≫ k₁ ▷ Lp) ≫ p' ◁ (α₃ ≫ a'' ◁ (S₃ ≫ k₃ ▷ M') ≫ (α_ _ _ _).inv ≫ c₄ ▷ M') ≫
        (α_ _ _ _).inv ≫ c₃ ▷ M') ≫ e ▷ M') :
    α₁ ≫ a ◁ R ⊗≫ (a ≫ s) ◁ α₂ ⊗≫ 𝟙 (a ≫ s ≫ a' ≫ M') =
      S₁ ≫ p ◁ α₃ ⊗≫ (p ≫ a'') ◁ S₃ ⊗≫ H ▷ M' ⊗≫ 𝟙 (a ≫ s ≫ a' ≫ M') := by
  let F : a ≫ s ≫ a' ≫ M' ≅ C ≫ M' :=
    whiskerLeftIso a ((α_ s a' M').symm ≪≫ whiskerRightIso c₂ M') ≪≫ (α_ a sa M').symm ≪≫
      whiskerRightIso c₁ M'
  rw [← cancel_mono F.hom]
  simp only [F, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  calc _ = α₁ ≫ a ◁ (R ≫ s ◁ α₂ ≫ (α_ _ _ _).inv ≫ c₂.hom ▷ M') ≫ (α_ _ _ _).inv ≫
        c₁.hom ▷ M' := by bicategory
    _ = ((S₁ ≫ k₁ ▷ Lp) ≫ p' ◁ (α₃ ≫ a'' ◁ (S₃ ≫ k₃ ▷ M') ≫ (α_ _ _ _).inv ≫ c₄ ▷ M') ≫
        (α_ _ _ _).inv ≫ c₃ ▷ M') ≫ e ▷ M' := h
    _ = S₁ ≫ (k₁ ▷ Lp ≫ p' ◁ (α₃ ≫ a'' ◁ S₃)) ⊗≫
        (p' ◁ (a'' ◁ k₃ ≫ c₄) ≫ c₃ ≫ e) ▷ M' := by bicategory
    _ = S₁ ≫ (p ◁ (α₃ ≫ a'' ◁ S₃) ≫ k₁ ▷ (a'' ≫ q ≫ M')) ⊗≫
        (p' ◁ (a'' ◁ k₃ ≫ c₄) ≫ c₃ ≫ e) ▷ M' := by rw [← whisker_exchange]
    _ = S₁ ≫ p ◁ α₃ ⊗≫ (p ≫ a'') ◁ S₃ ⊗≫
        (k₁ ▷ (a'' ≫ q) ≫ p' ◁ (a'' ◁ k₃ ≫ c₄) ≫ c₃ ≫ e) ▷ M' := by bicategory
    _ = S₁ ≫ p ◁ α₃ ⊗≫ (p ≫ a'') ◁ S₃ ⊗≫ (H ≫ a ◁ c₂.hom ≫ c₁.hom) ▷ M' := by rw [hH]
    _ = _ := by bicategory

/-- **The hexagon pasting for a multiplication.** The same, with the cells on `m` written as in
the hexagon law: `β` and `N` make the middle cell, and `X₁`, `X₃` are whiskered by `m`. -/
theorem paste_hexagon_mul {a : x₀ ⟶ x₁} {s : x₁ ⟶ x₂} {a' : x₂ ⟶ x₃} {p p' : x₀ ⟶ y₀}
    {a'' : y₀ ⟶ y₁} {q q' : y₁ ⟶ x₃} {sa : x₁ ⟶ x₃} {C : x₀ ⟶ x₃} {aq : y₀ ⟶ x₃}
    {C' : x₀ ⟶ x₃} {z : B} {m₀ : x₁ ⟶ z} {b : z ⟶ z} {m : z ⟶ w} {m₁ : x₂ ⟶ z}
    {n₀ : x₀ ⟶ z} {n₁ : y₀ ⟶ z} {n₂ : y₁ ⟶ z} {n₃ : x₃ ⟶ z}
    (α₁ : n₀ ≫ m ⟶ a ≫ m₀ ≫ m) (β : m ⟶ b ≫ m) (N : m₀ ≫ b ⟶ s ≫ m₁)
    (α₂ : m₁ ≫ m ⟶ a' ≫ n₃ ≫ m)
    (X₁ : n₀ ⟶ p ≫ n₁) (α₃ : n₁ ≫ m ⟶ a'' ≫ n₂ ≫ m) (X₃ : n₂ ⟶ q ≫ n₃)
    (k₁ : p ⟶ p') (k₃ : q ⟶ q') (c₂ : s ≫ a' ≅ sa) (c₁ : a ≫ sa ≅ C)
    (c₄ : a'' ≫ q' ⟶ aq) (c₃ : p' ≫ aq ⟶ C') (e : C' ⟶ C)
    (H : p ≫ a'' ≫ q ⟶ a ≫ s ≫ a')
    (hH : H ≫ a ◁ c₂.hom ≫ c₁.hom = k₁ ▷ (a'' ≫ q) ≫ p' ◁ (a'' ◁ k₃ ≫ c₄) ≫ c₃ ≫ e)
    (h : α₁ ≫ a ◁ ((m₀ ◁ β ≫ (α_ _ _ _).inv ≫ N ▷ m ≫ (α_ _ _ _).hom) ≫ s ◁ α₂ ≫
          (α_ _ _ _).inv ≫ c₂.hom ▷ (n₃ ≫ m)) ≫ (α_ _ _ _).inv ≫ c₁.hom ▷ (n₃ ≫ m) =
      (((X₁ ▷ m ≫ (α_ _ _ _).hom) ≫ k₁ ▷ (n₁ ≫ m)) ≫
          p' ◁ (α₃ ≫ a'' ◁ ((X₃ ▷ m ≫ (α_ _ _ _).hom) ≫ k₃ ▷ (n₃ ≫ m)) ≫
            (α_ _ _ _).inv ≫ c₄ ▷ (n₃ ≫ m)) ≫
        (α_ _ _ _).inv ≫ c₃ ▷ (n₃ ≫ m)) ≫ e ▷ (n₃ ≫ m)) :
    α₁ ⊗≫ (a ≫ m₀) ◁ β ⊗≫ a ◁ N ▷ m ⊗≫ (a ≫ s) ◁ α₂ ⊗≫ 𝟙 (a ≫ s ≫ a' ≫ (n₃ ≫ m)) =
      X₁ ▷ m ⊗≫ p ◁ α₃ ⊗≫ (p ≫ a'') ◁ X₃ ▷ m ⊗≫
        H ▷ (n₃ ≫ m) ⊗≫ 𝟙 (a ≫ s ≫ a' ≫ n₃ ≫ m) := by
  calc _ = α₁ ≫ a ◁ (m₀ ◁ β ≫ (α_ _ _ _).inv ≫ N ▷ m ≫ (α_ _ _ _).hom) ⊗≫
        (a ≫ s) ◁ α₂ ⊗≫ 𝟙 (a ≫ s ≫ a' ≫ n₃ ≫ m) := by bicategory
    _ = (X₁ ▷ m ≫ (α_ _ _ _).hom) ≫ p ◁ α₃ ⊗≫ (p ≫ a'') ◁ (X₃ ▷ m ≫ (α_ _ _ _).hom) ⊗≫
        H ▷ (n₃ ≫ m) ⊗≫ 𝟙 (a ≫ s ≫ a' ≫ n₃ ≫ m) :=
      paste_hexagon α₁ _ α₂ _ α₃ _ k₁ k₃ c₂ c₁ c₄ c₃ e H hH h
    _ = _ := by bicategory

/-- A bicategorical pasting: the inverse of a comparison of two contractions. -/
theorem paste_compare_inv {a : x₀ ⟶ x₁} {s : x₁ ⟶ x₂} {a' : x₂ ⟶ x₃} {p p' : x₀ ⟶ y₀}
    {a'' : y₀ ⟶ y₁} {q q' : y₁ ⟶ x₃} {sa : x₁ ⟶ x₃} {C : x₀ ⟶ x₃} {aq : y₀ ⟶ x₃}
    {C' : x₀ ⟶ x₃} (k₁ : p ⟶ p') (k₃ : q ⟶ q') (c₂ : s ≫ a' ≅ sa) (c₁ : a ≫ sa ≅ C)
    (c₄ : a'' ≫ q' ⟶ aq) (c₃ : p' ≫ aq ⟶ C') (e : C' ⟶ C)
    (H : p ≫ a'' ≫ q ⟶ a ≫ s ≫ a') {I : a ≫ s ≫ a' ≅ C}
    (hI : I.hom = 𝟙 a ▷ (s ≫ a') ≫ a ◁ (𝟙 s ▷ a' ≫ s ◁ 𝟙 a' ≫ c₂.hom) ≫ c₁.hom)
    (hH : H = (k₁ ▷ (a'' ≫ q) ≫ p' ◁ (𝟙 a'' ▷ q ≫ a'' ◁ k₃ ≫ c₄) ≫ c₃) ≫ e ≫ I.inv) :
    H ≫ a ◁ c₂.hom ≫ c₁.hom = k₁ ▷ (a'' ≫ q) ≫ p' ◁ (a'' ◁ k₃ ≫ c₄) ≫ c₃ ≫ e := by
  have hI' : I.hom = a ◁ c₂.hom ≫ c₁.hom := by
    rw [hI]; simp
  rw [← hI', hH]
  simp

end Model

end BordismPresentation
