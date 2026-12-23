/-
Adjoint equivalences of pseudofunctors from componentwise adjoint equivalences.
-/
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Adjoint equivalences of pseudofunctors

A strong transformation whose components are the 1-morphisms of chosen adjoint equivalences is
the 1-morphism of an adjoint equivalence of pseudofunctors with those inverses, units and
counits; the naturality cells of the inverse are the mates of those of the transformation.

## Main definitions

* `CategoryTheory.Pseudofunctor.StrongTrans.invCell`: the mate of a naturality cell.
* `CategoryTheory.Pseudofunctor.equivalenceOfApp`: the adjoint equivalence of pseudofunctors.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

namespace StrongTrans

variable {a a' b b' : C}

/-- The mate of an invertible square along two adjoint equivalences. -/
def invCell (e : a ≌ a') (e' : b ≌ b') {f : a ⟶ b} {g : a' ⟶ b'}
    (n : f ≫ e'.hom ≅ e.hom ≫ g) : g ≫ e'.inv ≅ e.inv ≫ f :=
  (λ_ _).symm ≪⊗≫ whiskerRightIso e.counit.symm (g ≫ e'.inv) ≪⊗≫
    whiskerLeftIso e.inv (whiskerRightIso n.symm e'.inv) ≪⊗≫
    whiskerLeftIso e.inv (whiskerLeftIso f e'.unit.symm) ≪⊗≫ Iso.refl (e.inv ≫ f)

/-- The left triangle law, solved for the inverse of the counit. -/
theorem hom_whiskerLeft_counit_inv (e : a ≌ a') :
    e.hom ◁ e.counit.inv ⊗≫ 𝟙 (e.hom ≫ e.inv ≫ e.hom) =
      𝟙 (e.hom ≫ 𝟙 a') ⊗≫ e.unit.hom ▷ e.hom ⊗≫ 𝟙 (e.hom ≫ e.inv ≫ e.hom) := by
  calc _ = 𝟙 (e.hom ≫ 𝟙 a') ⊗≫ ((λ_ e.hom).hom ≫ (ρ_ e.hom).inv) ⊗≫ e.hom ◁ e.counit.inv ⊗≫
        𝟙 (e.hom ≫ e.inv ≫ e.hom) := by bicategory
    _ = 𝟙 (e.hom ≫ 𝟙 a') ⊗≫ e.unit.hom ▷ e.hom ⊗≫
        e.hom ◁ (e.counit.hom ≫ e.counit.inv) ⊗≫ 𝟙 (e.hom ≫ e.inv ≫ e.hom) := by
        rw [← e.left_triangle_hom]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The right triangle law, solved for the inverse of the unit. -/
theorem inv_whiskerLeft_unit_inv (e : a ≌ a') :
    e.inv ◁ e.unit.inv ⊗≫ 𝟙 e.inv =
      𝟙 (e.inv ≫ e.hom ≫ e.inv) ⊗≫ e.counit.hom ▷ e.inv ⊗≫ 𝟙 e.inv := by
  calc _ = 𝟙 _ ⊗≫ e.inv ◁ e.unit.inv ⊗≫ ((ρ_ e.inv).hom ≫ (λ_ e.inv).inv) ⊗≫
        𝟙 e.inv := by bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (e.unit.inv ≫ e.unit.hom) ⊗≫ e.counit.hom ▷ e.inv ⊗≫ 𝟙 e.inv := by
        rw [← e.right_triangle_hom]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The left triangle law, solved for the inverse of the unit. -/
theorem unit_inv_whiskerRight_hom (e : a ≌ a') :
    e.unit.inv ▷ e.hom ⊗≫ 𝟙 e.hom =
      𝟙 ((e.hom ≫ e.inv) ≫ e.hom) ⊗≫ e.hom ◁ e.counit.hom ⊗≫ 𝟙 e.hom := by
  calc _ = 𝟙 _ ⊗≫ e.unit.inv ▷ e.hom ⊗≫ ((λ_ e.hom).hom ≫ (ρ_ e.hom).inv) ⊗≫
        𝟙 e.hom := by bicategory
    _ = 𝟙 _ ⊗≫ (e.unit.inv ≫ e.unit.hom) ▷ e.hom ⊗≫ e.hom ◁ e.counit.hom ⊗≫ 𝟙 e.hom := by
        rw [← e.left_triangle_hom]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- An invertible square and its mate compose to the identity through the units. -/
theorem unit_invCell (e : a ≌ a') (e' : b ≌ b') {f : a ⟶ b} {g : a' ⟶ b'}
    (n : f ≫ e'.hom ≅ e.hom ≫ g) :
    f ◁ e'.unit.hom ⊗≫ n.hom ▷ e'.inv ⊗≫ e.hom ◁ (invCell e e' n).hom ⊗≫
        𝟙 ((e.hom ≫ e.inv) ≫ f) =
      𝟙 (f ≫ 𝟙 b) ⊗≫ e.unit.hom ▷ f ⊗≫ 𝟙 ((e.hom ≫ e.inv) ≫ f) := by
  calc _ = 𝟙 _ ⊗≫ (f ◁ e'.unit.hom ⊗≫ n.hom ▷ e'.inv) ⊗≫
        (e.hom ◁ e.counit.inv ⊗≫ 𝟙 (e.hom ≫ e.inv ≫ e.hom)) ▷ (g ≫ e'.inv) ⊗≫
        (e.hom ≫ e.inv) ◁ (n.inv ▷ e'.inv ⊗≫ f ◁ e'.unit.inv) ⊗≫
        𝟙 ((e.hom ≫ e.inv) ≫ f) := by
        simp only [invCell, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ (f ◁ e'.unit.hom ⊗≫ n.hom ▷ e'.inv) ≫
        e.unit.hom ▷ ((e.hom ≫ g) ≫ e'.inv)) ⊗≫
        (e.hom ≫ e.inv) ◁ (n.inv ▷ e'.inv ⊗≫ f ◁ e'.unit.inv) ⊗≫
        𝟙 ((e.hom ≫ e.inv) ≫ f) := by
        rw [hom_whiskerLeft_counit_inv]; bicategory
    _ = 𝟙 _ ⊗≫ e.unit.hom ▷ (f ≫ 𝟙 b) ⊗≫ (e.hom ≫ e.inv) ◁ (f ◁ e'.unit.hom ⊗≫
        (n.hom ≫ n.inv) ▷ e'.inv ⊗≫ f ◁ e'.unit.inv) ⊗≫ 𝟙 ((e.hom ≫ e.inv) ≫ f) := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e.unit.hom ▷ (f ≫ 𝟙 b) ⊗≫
        (e.hom ≫ e.inv) ◁ f ◁ (e'.unit.hom ≫ e'.unit.inv) ⊗≫
        𝟙 ((e.hom ≫ e.inv) ≫ f) := by
        rw [n.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The mate and the square compose to the identity through the counits. -/
theorem counit_invCell (e : a ≌ a') (e' : b ≌ b') {f : a ⟶ b} {g : a' ⟶ b'}
    (n : f ≫ e'.hom ≅ e.hom ≫ g) :
    g ◁ e'.counit.hom ⊗≫ 𝟙 g =
      𝟙 (g ≫ e'.inv ≫ e'.hom) ⊗≫ (invCell e e' n).hom ▷ e'.hom ⊗≫ e.inv ◁ n.hom ⊗≫
        e.counit.hom ▷ g ⊗≫ 𝟙 g := by
  symm
  calc _ = 𝟙 _ ⊗≫ e.counit.inv ▷ (g ≫ e'.inv ≫ e'.hom) ⊗≫
        e.inv ◁ n.inv ▷ (e'.inv ≫ e'.hom) ⊗≫
        (e.inv ≫ f) ◁ (e'.unit.inv ▷ e'.hom ⊗≫ 𝟙 e'.hom) ⊗≫ e.inv ◁ n.hom ⊗≫
        e.counit.hom ▷ g ⊗≫ 𝟙 g := by
        simp only [invCell, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ e.counit.inv ▷ (g ≫ e'.inv ≫ e'.hom) ⊗≫
        e.inv ◁ (n.inv ▷ (e'.inv ≫ e'.hom) ≫ (f ≫ e'.hom) ◁ e'.counit.hom) ⊗≫
        e.inv ◁ n.hom ⊗≫ e.counit.hom ▷ g ⊗≫ 𝟙 g := by
        rw [unit_inv_whiskerRight_hom]; bicategory
    _ = 𝟙 _ ⊗≫ (e.counit.inv ▷ (g ≫ e'.inv ≫ e'.hom) ≫
        (e.inv ≫ e.hom) ◁ (g ◁ e'.counit.hom)) ⊗≫
        e.inv ◁ (n.inv ≫ n.hom) ⊗≫ e.counit.hom ▷ g ⊗≫ 𝟙 g := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ e'.counit.hom ⊗≫ e.counit.inv ▷ g ⊗≫
        e.counit.hom ▷ g ⊗≫ 𝟙 g := by
        rw [← whisker_exchange, n.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ e'.counit.hom ⊗≫ (e.counit.inv ≫ e.counit.hom) ▷ g ⊗≫ 𝟙 g := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory


/-- The mate of a square, followed by the 1-morphism of the target equivalence. -/
theorem invCell_whiskerRight (e : a ≌ a') (e' : b ≌ b') {f : a ⟶ b} {g : a' ⟶ b'}
    (n : f ≫ e'.hom ≅ e.hom ≫ g) :
    𝟙 (g ≫ e'.inv ≫ e'.hom) ⊗≫ (invCell e e' n).hom ▷ e'.hom ⊗≫ 𝟙 (e.inv ≫ f ≫ e'.hom) =
      g ◁ e'.counit.hom ⊗≫ e.counit.inv ▷ g ⊗≫ e.inv ◁ n.inv := by
  symm
  calc _ = (g ◁ e'.counit.hom ⊗≫ 𝟙 g) ⊗≫ e.counit.inv ▷ g ⊗≫ e.inv ◁ n.inv := by bicategory
    _ = 𝟙 _ ⊗≫ (invCell e e' n).hom ▷ e'.hom ⊗≫ e.inv ◁ n.hom ⊗≫
        (e.counit.hom ≫ e.counit.inv) ▷ g ⊗≫ e.inv ◁ n.inv := by
        rw [counit_invCell e e' n]; bicategory
    _ = 𝟙 _ ⊗≫ (invCell e e' n).hom ▷ e'.hom ⊗≫ e.inv ◁ (n.hom ≫ n.inv) := by
        rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- Mates respect 2-cells. -/
theorem invCell_naturality (e : a ≌ a') (e' : b ≌ b') {f f₁ : a ⟶ b} {g g₁ : a' ⟶ b'}
    (n : f ≫ e'.hom ≅ e.hom ≫ g) (n₁ : f₁ ≫ e'.hom ≅ e.hom ≫ g₁) (μ : f ⟶ f₁) (μ' : g ⟶ g₁)
    (h : μ ▷ e'.hom ≫ n₁.hom = n.hom ≫ e.hom ◁ μ') :
    μ' ▷ e'.inv ≫ (invCell e e' n₁).hom = (invCell e e' n).hom ≫ e.inv ◁ μ := by
  have h' : e.hom ◁ μ' ≫ n₁.inv = n.inv ≫ μ ▷ e'.hom := by
    rw [← cancel_epi n.hom, Iso.hom_inv_id_assoc, ← reassoc_of% h, Iso.hom_inv_id,
      Category.comp_id]
  simp only [invCell, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (𝟙 a' ◁ (μ' ▷ e'.inv) ≫ e.counit.inv ▷ (g₁ ≫ e'.inv)) ⊗≫
        e.inv ◁ n₁.inv ▷ e'.inv ⊗≫ e.inv ◁ f₁ ◁ e'.unit.inv ⊗≫ 𝟙 (e.inv ≫ f₁) := by bicategory
    _ = 𝟙 _ ⊗≫ e.counit.inv ▷ (g ≫ e'.inv) ⊗≫ e.inv ◁ (e.hom ◁ μ' ≫ n₁.inv) ▷ e'.inv ⊗≫
        e.inv ◁ f₁ ◁ e'.unit.inv ⊗≫ 𝟙 (e.inv ≫ f₁) := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e.counit.inv ▷ (g ≫ e'.inv) ⊗≫ e.inv ◁ n.inv ▷ e'.inv ⊗≫
        e.inv ◁ (μ ▷ (e'.hom ≫ e'.inv) ≫ f₁ ◁ e'.unit.inv) ⊗≫ 𝟙 (e.inv ≫ f₁) := by
        rw [h']; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The mate of a square over two identities. -/
theorem invCell_id (e : a ≌ a') {f : a ⟶ a} {g : a' ⟶ a'} (n : f ≫ e.hom ≅ e.hom ≫ g)
    (p : f ≅ 𝟙 a) (q : g ≅ 𝟙 a')
    (h : n.hom ≫ e.hom ◁ q.hom = p.hom ▷ e.hom ≫ (λ_ e.hom).hom ≫ (ρ_ e.hom).inv) :
    (invCell e e n).hom ≫ e.inv ◁ p.hom =
      q.hom ▷ e.inv ≫ (λ_ e.inv).hom ≫ (ρ_ e.inv).inv := by
  have h' : n.inv = e.hom ◁ q.hom ≫ (ρ_ e.hom).hom ≫ (λ_ e.hom).inv ≫ p.inv ▷ e.hom := by
    rw [← cancel_epi n.hom, Iso.hom_inv_id, reassoc_of% h]
    simp
  simp only [invCell, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [h']
  calc _ = 𝟙 _ ⊗≫ (e.counit.inv ▷ (g ≫ e.inv) ≫ (e.inv ≫ e.hom) ◁ (q.hom ▷ e.inv)) ⊗≫
        e.inv ◁ (p.inv ▷ (e.hom ≫ e.inv) ≫ f ◁ e.unit.inv) ⊗≫ e.inv ◁ p.hom := by bicategory
    _ = 𝟙 _ ⊗≫ q.hom ▷ e.inv ⊗≫ e.counit.inv ▷ e.inv ⊗≫ (e.inv ◁ e.unit.inv ⊗≫ 𝟙 e.inv) ⊗≫
        e.inv ◁ (p.inv ≫ p.hom) := by
        rw [← whisker_exchange, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ q.hom ▷ e.inv ⊗≫ (e.counit.inv ≫ e.counit.hom) ▷ e.inv ⊗≫
        𝟙 (e.inv ≫ 𝟙 a) := by
        rw [inv_whiskerLeft_unit_inv, p.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable {c c' : C}

/-- The mate of a square over two composites. -/
theorem invCell_comp (e : a ≌ a') (e' : b ≌ b') (e'' : c ≌ c') {f₁ : a ⟶ b} {f₂ : b ⟶ c}
    {f : a ⟶ c} {g₁ : a' ⟶ b'} {g₂ : b' ⟶ c'} {g : a' ⟶ c'}
    (n₁ : f₁ ≫ e'.hom ≅ e.hom ≫ g₁) (n₂ : f₂ ≫ e''.hom ≅ e'.hom ≫ g₂)
    (n : f ≫ e''.hom ≅ e.hom ≫ g) (p : f ≅ f₁ ≫ f₂) (q : g ≅ g₁ ≫ g₂)
    (h : n.hom ≫ e.hom ◁ q.hom = p.hom ▷ e''.hom ≫ (α_ _ _ _).hom ≫ f₁ ◁ n₂.hom ≫
      (α_ _ _ _).inv ≫ n₁.hom ▷ g₂ ≫ (α_ _ _ _).hom) :
    (invCell e e'' n).hom ≫ e.inv ◁ p.hom = q.hom ▷ e''.inv ≫ (α_ _ _ _).hom ≫
      g₁ ◁ (invCell e' e'' n₂).hom ≫ (α_ _ _ _).inv ≫ (invCell e e' n₁).hom ▷ f₂ ≫
      (α_ _ _ _).hom := by
  have h' : n.inv = e.hom ◁ q.hom ≫ (α_ _ _ _).inv ≫ n₁.inv ▷ g₂ ≫ (α_ _ _ _).hom ≫
      f₁ ◁ n₂.inv ≫ (α_ _ _ _).inv ≫ p.inv ▷ e''.hom := by
    rw [← cancel_epi n.hom, Iso.hom_inv_id, reassoc_of% h]
    simp
  have h₂ : (invCell e' e'' n₂).hom = 𝟙 (g₂ ≫ e''.inv) ⊗≫
      e'.counit.inv ▷ (g₂ ≫ e''.inv) ⊗≫ e'.inv ◁ n₂.inv ▷ e''.inv ⊗≫
      e'.inv ◁ f₂ ◁ e''.unit.inv ⊗≫ 𝟙 (e'.inv ≫ f₂) := by
    simp only [invCell, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  symm
  calc _ = 𝟙 _ ⊗≫ q.hom ▷ e''.inv ⊗≫ g₁ ◁ e'.counit.inv ▷ (g₂ ≫ e''.inv) ⊗≫
        ((g₁ ≫ e'.inv) ◁ (n₂.inv ▷ e''.inv ⊗≫ f₂ ◁ e''.unit.inv ⊗≫ 𝟙 f₂) ≫
          (invCell e e' n₁).hom ▷ f₂) ⊗≫ 𝟙 (e.inv ≫ f₁ ≫ f₂) := by
        rw [h₂]; bicategory
    _ = 𝟙 _ ⊗≫ q.hom ▷ e''.inv ⊗≫ g₁ ◁ e'.counit.inv ▷ (g₂ ≫ e''.inv) ⊗≫
        (𝟙 (g₁ ≫ e'.inv ≫ e'.hom) ⊗≫ (invCell e e' n₁).hom ▷ e'.hom ⊗≫
          𝟙 (e.inv ≫ f₁ ≫ e'.hom)) ▷ (g₂ ≫ e''.inv) ⊗≫
        (e.inv ≫ f₁) ◁ (n₂.inv ▷ e''.inv ⊗≫ f₂ ◁ e''.unit.inv ⊗≫ 𝟙 f₂) ⊗≫
        𝟙 (e.inv ≫ f₁ ≫ f₂) := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ q.hom ▷ e''.inv ⊗≫
        g₁ ◁ (e'.counit.inv ≫ e'.counit.hom) ▷ (g₂ ≫ e''.inv) ⊗≫
        e.counit.inv ▷ (g₁ ≫ g₂ ≫ e''.inv) ⊗≫ e.inv ◁ n₁.inv ▷ (g₂ ≫ e''.inv) ⊗≫
        (e.inv ≫ f₁) ◁ (n₂.inv ▷ e''.inv ⊗≫ f₂ ◁ e''.unit.inv ⊗≫ 𝟙 f₂) ⊗≫
        𝟙 (e.inv ≫ f₁ ≫ f₂) := by
        rw [invCell_whiskerRight]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 a' ◁ (q.hom ▷ e''.inv) ≫ e.counit.inv ▷ ((g₁ ≫ g₂) ≫ e''.inv)) ⊗≫
        e.inv ◁ n₁.inv ▷ (g₂ ≫ e''.inv) ⊗≫ (e.inv ≫ f₁) ◁ n₂.inv ▷ e''.inv ⊗≫
        (e.inv ≫ f₁ ≫ f₂) ◁ e''.unit.inv ⊗≫ 𝟙 (e.inv ≫ f₁ ≫ f₂) := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ e.counit.inv ▷ (g ≫ e''.inv) ⊗≫ e.inv ◁ (e.hom ◁ q.hom ≫ (α_ _ _ _).inv ≫
          n₁.inv ▷ g₂ ≫ (α_ _ _ _).hom ≫ f₁ ◁ n₂.inv) ▷ e''.inv ⊗≫
        (e.inv ≫ f₁ ≫ f₂) ◁ e''.unit.inv ⊗≫ 𝟙 (e.inv ≫ f₁ ≫ f₂) := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e.counit.inv ▷ (g ≫ e''.inv) ⊗≫ e.inv ◁ (e.hom ◁ q.hom ≫ (α_ _ _ _).inv ≫
          n₁.inv ▷ g₂ ≫ (α_ _ _ _).hom ≫ f₁ ◁ n₂.inv) ▷ e''.inv ⊗≫
        (e.inv ≫ f₁ ≫ f₂) ◁ e''.unit.inv ⊗≫ e.inv ◁ (p.inv ≫ p.hom) := by
        rw [p.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ e.counit.inv ▷ (g ≫ e''.inv) ⊗≫ e.inv ◁ (e.hom ◁ q.hom ≫ (α_ _ _ _).inv ≫
          n₁.inv ▷ g₂ ≫ (α_ _ _ _).hom ≫ f₁ ◁ n₂.inv) ▷ e''.inv ⊗≫
        e.inv ◁ ((f₁ ≫ f₂) ◁ e''.unit.inv ≫ p.inv ▷ 𝟙 c) ⊗≫ e.inv ◁ p.hom := by bicategory
    _ = _ := by
        simp only [invCell, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom]
        rw [whisker_exchange, h']
        bicategory

end StrongTrans

section Equivalence

variable {F G : B ⥤ᵖ C} (e : ∀ x, F.obj x ≌ G.obj x)
  (n : ∀ {x y : B} (f : x ⟶ y), F.map f ≫ (e y).hom ≅ (e x).hom ≫ G.map f)
  (hn : ∀ {x y : B} {f g : x ⟶ y} (η : f ⟶ g),
    F.map₂ η ▷ (e y).hom ≫ (n g).hom = (n f).hom ≫ (e x).hom ◁ G.map₂ η)
  (hid : ∀ x : B, (n (𝟙 x)).hom ≫ (e x).hom ◁ (G.mapId x).hom =
    (F.mapId x).hom ▷ (e x).hom ≫ (λ_ (e x).hom).hom ≫ (ρ_ (e x).hom).inv)
  (hcomp : ∀ {x y z : B} (f : x ⟶ y) (g : y ⟶ z),
    (n (f ≫ g)).hom ≫ (e x).hom ◁ (G.mapComp f g).hom =
      (F.mapComp f g).hom ▷ (e z).hom ≫ (α_ _ _ _).hom ≫ F.map f ◁ (n g).hom ≫
        (α_ _ _ _).inv ≫ (n f).hom ▷ G.map g ≫ (α_ _ _ _).hom)

/-- The strong transformation with the 1-morphisms of componentwise adjoint equivalences. -/
def transOfApp : F ⟶ G where
  app x := (e x).hom
  naturality f := n f
  naturality_naturality η := hn η
  naturality_id x := hid x
  naturality_comp f g := hcomp f g

/-- The strong transformation with the inverses of componentwise adjoint equivalences. -/
def invTransOfApp : G ⟶ F where
  app x := (e x).inv
  naturality {x y} f := StrongTrans.invCell (e x) (e y) (n f)
  naturality_naturality η := StrongTrans.invCell_naturality _ _ _ _ _ _ (hn η)
  naturality_id x := StrongTrans.invCell_id _ _ _ _ (hid x)
  naturality_comp f g := StrongTrans.invCell_comp _ _ _ _ _ _ _ _ (hcomp f g)

/-- The adjoint equivalence of pseudofunctors with the given componentwise adjoint equivalences
and naturality cells. -/
def equivalenceOfApp : F ≌ G where
  hom := transOfApp e n hn hid hcomp
  inv := invTransOfApp e n hn hid hcomp
  unit := StrongTrans.isoMk (fun x => (e x).unit) fun {x y} f => by
    simp only [transOfApp, invTransOfApp, StrongTrans.categoryStruct_comp_naturality_hom,
      StrongTrans.categoryStruct_id_naturality_hom]
    calc _ = (F.map f ◁ (e y).unit.hom ⊗≫ (n f).hom ▷ (e y).inv ⊗≫
          (e x).hom ◁ (StrongTrans.invCell (e x) (e y) (n f)).hom ⊗≫
          𝟙 (((e x).hom ≫ (e x).inv) ≫ F.map f)) := by bicategory
      _ = _ := by rw [StrongTrans.unit_invCell]; bicategory
  counit := StrongTrans.isoMk (fun x => (e x).counit) fun {x y} f => by
    simp only [transOfApp, invTransOfApp, StrongTrans.categoryStruct_comp_naturality_hom,
      StrongTrans.categoryStruct_id_naturality_hom]
    calc _ = (G.map f ◁ (e y).counit.hom ⊗≫ 𝟙 (G.map f)) ⊗≫ 𝟙 (𝟙 (G.obj x) ≫ G.map f) := by
          bicategory
      _ = _ := by rw [StrongTrans.counit_invCell (e x) (e y) (n f)]; bicategory
  left_triangle := by
    ext x
    exact (e x).left_triangle_hom

end Equivalence

end CategoryTheory.Pseudofunctor
