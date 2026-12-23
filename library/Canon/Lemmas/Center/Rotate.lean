/-
Rotating a tensor factor around an object with a half-braiding.
-/
import Canon.Lemmas.Center.LaxHalfBraiding
import Canon.Lemmas.Pivotal.Trace

/-!
# Rotation around an object of the centre

Let `b` be a half-braiding on an object `X` of a monoidal category and let `V'` be a two-sided
dual of `V` (`ExactPairing V V'` and `ExactPairing V' V`; no compatibility between the two
pairings is assumed).

* `HalfBraiding.whiskerLeft_comp_β`: a morphism `𝟙 ⟶ A ⊗ B` created on the right of `X`, whose
  `A` strand then crosses `X`, is the same morphism created on the left of `X`, whose `B` strand
  then crosses `X` backwards.
* `HalfBraiding.rotateEquiv b V V' T : (X ⟶ V ⊗ T) ≃ (X ⟶ T ⊗ V)`: the bijection that carries
  the first tensor factor `V` to the last place, around `X`.  Both directions are given by
  explicit composites (`HalfBraiding.rotateEquiv_apply`, `HalfBraiding.rotateEquiv_symm_apply`).
* `HalfBraiding.rotateEquiv_unit`: when nothing else is left (`T = 𝟙`), the rotation composes
  with a kink of the inverse half-braiding of `X` at `X` itself, for two-sided duals for which
  the two mates of the morphism agree.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

namespace HalfBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} (b : HalfBraiding X)

/-- Sliding a morphism `e : 𝟙 ⟶ A ⊗ B` through an object with a half-braiding: creating `A ⊗ B`
on the right of `X` and carrying `A` to the left of `X` is the same as creating `A ⊗ B` on the
left of `X` and carrying `B` to the right of `X`. -/
theorem whiskerLeft_comp_β {A B : C} (e : 𝟙_ C ⟶ A ⊗ B) :
    X ◁ e ≫ (α_ X A B).inv ≫ (b.β A).hom ▷ B ≫ (α_ A X B).hom =
      (ρ_ X).hom ≫ (λ_ X).inv ≫ e ▷ X ≫ (α_ A B X).hom ≫ A ◁ (b.β B).inv := by
  have h := b.naturality e
  rw [b.monoidal, b.β_unit_hom] at h
  calc
    _ = (X ◁ e ≫ (α_ X A B).inv ≫ (b.β A).hom ▷ B ≫ (α_ A X B).hom ≫ A ◁ (b.β B).hom ≫
          (α_ A B X).inv) ≫ (α_ A B X).hom ≫ A ◁ (b.β B).inv := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
        whiskerLeft_id, Category.comp_id]
    _ = _ := by
      rw [h]
      simp only [Category.assoc]

variable (V V' T : C) [ExactPairing V V'] [ExactPairing V' V]

/-- The bijection `(X ⟶ V ⊗ T) ≃ (X ⟶ T ⊗ V)` that carries the first tensor factor to the last
place, around an object `X` with a half-braiding: bend `V` up on the left, carry the resulting
`V'` strand through `X`, and bend it down on the right. -/
def rotateEquiv : (X ⟶ V ⊗ T) ≃ (X ⟶ T ⊗ V) :=
  ((tensorLeftHomEquiv X V V' T).symm.trans
    ((b.β V').homCongr (Iso.refl T)).symm).trans (tensorRightHomEquiv X V' V T)

/-- The rotation `rotateEquiv` as an explicit composite
`X ⟶ (V' ⊗ V) ⊗ X ⟶ V' ⊗ (X ⊗ V) ⟶ V' ⊗ ((V ⊗ T) ⊗ V) ⟶ T ⊗ V`: the coevaluation `𝟙 ⟶ V' ⊗ V`,
the inverse half-braiding, the morphism, and the evaluation `V' ⊗ V ⟶ 𝟙`. -/
theorem rotateEquiv_apply (f : X ⟶ V ⊗ T) :
    b.rotateEquiv V V' T f =
      (λ_ X).inv ≫ η_ V' V ▷ X ≫ (α_ V' V X).hom ≫
        V' ◁ ((b.β V).inv ≫ f ▷ V ≫ (α_ V T V).hom) ≫
        (α_ V' V (T ⊗ V)).inv ≫ ε_ V V' ▷ (T ⊗ V) ≫ (λ_ (T ⊗ V)).hom := by
  have h := b.whiskerLeft_comp_β (η_ V' V)
  dsimp only [rotateEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, tensorLeftHomEquiv,
    tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Iso.homCongr, Iso.refl_hom,
    Iso.refl_inv, Iso.symm_hom, Iso.symm_inv]
  calc
    _ = (ρ_ X).inv ≫ (X ◁ η_ V' V ≫ (α_ X V' V).inv ≫ (b.β V').hom ▷ V ≫ (α_ V' X V).hom) ≫
          (α_ V' X V).inv ≫ (V' ◁ f ≫ (α_ V' V T).inv ≫ ε_ V V' ▷ T ≫ (λ_ T).hom) ▷ V := by
      simp
    _ = _ := by
      rw [h]
      monoidal

/-- The inverse of the rotation `rotateEquiv` as an explicit composite
`X ⟶ X ⊗ (V ⊗ V') ⟶ (V ⊗ X) ⊗ V' ⟶ (V ⊗ (T ⊗ V)) ⊗ V' ⟶ V ⊗ T`: the coevaluation `𝟙 ⟶ V ⊗ V'`,
the half-braiding, the morphism, and the evaluation `V ⊗ V' ⟶ 𝟙`. -/
theorem rotateEquiv_symm_apply (g : X ⟶ T ⊗ V) :
    (b.rotateEquiv V V' T).symm g =
      (ρ_ X).inv ≫ X ◁ η_ V V' ≫ (α_ X V V').inv ≫
        ((b.β V).hom ≫ V ◁ g ≫ (α_ V T V).inv) ▷ V' ≫
        (α_ (V ⊗ T) V V').hom ≫ (V ⊗ T) ◁ ε_ V' V ≫ (ρ_ (V ⊗ T)).hom := by
  have h := b.whiskerLeft_comp_β (η_ V V')
  dsimp only [rotateEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, tensorLeftHomEquiv,
    tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Iso.homCongr, Iso.refl_hom,
    Iso.refl_inv, Iso.symm_hom, Iso.symm_inv]
  symm
  calc
    _ = (ρ_ X).inv ≫ (X ◁ η_ V V' ≫ (α_ X V V').inv ≫ (b.β V).hom ▷ V' ≫ (α_ V X V').hom) ≫
          (α_ V X V').inv ≫ (V ◁ g ≫ (α_ V T V).inv) ▷ V' ≫
          (α_ (V ⊗ T) V V').hom ≫ (V ⊗ T) ◁ ε_ V' V ≫ (ρ_ (V ⊗ T)).hom := by
      monoidal
    _ = _ := by
      rw [h]
      monoidal

/-- Rotating the only tensor factor around `X`: for `g : X ⟶ A`, seen as a morphism to `A ⊗ 𝟙`,
the rotation is `g` preceded by the left partial trace of the inverse half-braiding
`X ⊗ X ⟶ X ⊗ X` of `X` at `X`, provided that the two mates of `g` agree. -/
theorem rotateEquiv_unit (X' A A' : C) [ExactPairing X X'] [ExactPairing X' X]
    [ExactPairing A A'] [ExactPairing A' A] (g : X ⟶ A) (hg : Pivotal.MatesAgree X X' A A' g) :
    b.rotateEquiv A A' (𝟙_ C) (g ≫ (ρ_ A).inv) =
      Pivotal.leftPartialTrace X X' (b.β X).inv ≫ g ≫ (λ_ A).inv := by
  rw [rotateEquiv_apply]
  have h1 := Pivotal.rightMate_evaluation X X' A A' g
  have h2 := Pivotal.coevaluation_leftMate X X' A A' g
  dsimp only [Pivotal.MatesAgree] at hg
  rw [← hg] at h2
  have h3 : g ▷ X ≫ (b.β A).inv = (b.β X).inv ≫ X ◁ g := by
    rw [Iso.comp_inv_eq, Category.assoc, b.naturality g, Iso.inv_hom_id_assoc]
  dsimp only [Pivotal.leftPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ η_ A' A ▷ X ⊗≫ A' ◁ (b.β A).inv ⊗≫ (A' ◁ g ≫ ε_ A A') ▷ A ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ A' A ▷ X ⊗≫
          (A' ◁ (b.β A).inv ≫ Pivotal.rightMate X X' A A' g ▷ (X ⊗ A)) ⊗≫
          ε_ X X' ▷ A ⊗≫ 𝟙 _ := by
      rw [← h1]; monoidal
    _ = 𝟙 _ ⊗≫ η_ A' A ▷ X ⊗≫
          (Pivotal.rightMate X X' A A' g ▷ (A ⊗ X) ≫ X' ◁ (b.β A).inv) ⊗≫
          ε_ X X' ▷ A ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (η_ A' A ≫ Pivotal.rightMate X X' A A' g ▷ A) ▷ X ⊗≫ X' ◁ (b.β A).inv ⊗≫
          ε_ X X' ▷ A ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ X' X ▷ X ⊗≫ X' ◁ (g ▷ X ≫ (b.β A).inv) ⊗≫ ε_ X X' ▷ A ⊗≫ 𝟙 _ := by
      rw [h2]; monoidal
    _ = 𝟙 _ ⊗≫ η_ X' X ▷ X ⊗≫ X' ◁ (b.β X).inv ⊗≫ ((X' ⊗ X) ◁ g ≫ ε_ X X' ▷ A) ⊗≫ 𝟙 _ := by
      rw [h3]; monoidal
    _ = 𝟙 _ ⊗≫ η_ X' X ▷ X ⊗≫ X' ◁ (b.β X).inv ⊗≫ (ε_ X X' ▷ X ≫ 𝟙_ C ◁ g) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

end HalfBraiding

end CategoryTheory
