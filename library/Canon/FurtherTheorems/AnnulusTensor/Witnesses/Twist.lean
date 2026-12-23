/-
Module categories over the annulus and braided module categories of a balanced category.
-/
import Canon.Lemmas.FactorizationHomology.AnnulusLoops
import Canon.FurtherTheorems.AnnulusTensor
import Canon.TensorCat.Ribbon

/-!
# Changing the framing of the annulus

On a right module category a disc that is carried round an annulus acts by natural automorphisms
`Γ m a`.  They determine each other on `(m ⊙ᵣ a) ⊙ᵣ b` and on `m ⊙ᵣ (a ⊗ b)`, where the double
braiding enters as often as the disc is turned on its way.  A twist turns it once more or less.

* `Supplements.AnnulusTensor.IsLoop Γ c`: the laws, with the correction `c` for two discs.
* `Supplements.AnnulusTensor.IsLoop.twist`: the loops followed by a twist.
* `Supplements.AnnulusTensor.isAnnulusModule_iff_isLoop`: module categories over the annulus in
  terms of the right action.
-/

open CategoryTheory MonoidalCategory MonoidalRightAction TensorCat
open FactorizationHomology.Bridge (leftActionOfRight)
open scoped MonoidalLeftAction

namespace Supplements.AnnulusTensor

variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type*} [Category* M] [MonoidalRightAction A M] {Γ Γ' : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}

/-- The laws of the loops `Γ` on a right module category, where two discs that are carried round
together differ by `c` from two discs that are carried round one after the other. -/
structure IsLoop (Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a) (c : ∀ a b : A, a ⊗ b ⟶ a ⊗ b) :
    Prop where
  /-- The loops are natural. -/
  naturality {m n : M} {a b : A} (f : m ⟶ n) (g : a ⟶ b) :
    (f ⊙ᵣₘ g) ≫ (Γ n b).hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g)
  /-- The loop of the disc `b` on `m ⊙ᵣ a` is that on `m`, after `b` has passed `a`. -/
  action (m : M) (a b : A) : (Γ (m ⊙ᵣ a) b).hom = (αᵣ m a b).inv ≫ m ⊴ᵣ (β_ b a).inv ≫
    (αᵣ m b a).hom ≫ (Γ m b).hom ⊵ᵣ a ≫ (αᵣ m b a).inv ≫ m ⊴ᵣ (β_ a b).inv ≫ (αᵣ m a b).hom
  /-- The loop of two discs is made of their loops and of the correction. -/
  tensor (m : M) (a b : A) : (Γ m (a ⊗ b)).hom = m ⊴ᵣ c a b ≫ (αᵣ m a b).hom ≫
    (Γ (m ⊙ᵣ a) b).hom ≫ (Γ m a).hom ⊵ᵣ b ≫ (αᵣ m a b).inv

/-- The loops of a braided module category, with the double braiding as correction. -/
theorem isLoop_aut (E : BraidedModuleCategory A M) :
    IsLoop E.aut fun a b => (β_ a b).hom ≫ (β_ b a).hom where
  naturality := E.aut_naturality
  action := E.aut_action
  tensor m a b := by rw [E.aut_tensor, actionHomRight_comp, Category.assoc]

/-- If each disc is turned by `t` before it is carried round, the correction changes by what `t`
does to two discs. -/
theorem IsLoop.twist {c c' : ∀ a b : A, a ⊗ b ⟶ a ⊗ b} (h : IsLoop Γ c) {t : ∀ a : A, a ⟶ a}
    (ht : ∀ {a b : A} (f : a ⟶ b), f ≫ t b = t a ≫ f)
    (hc : ∀ a b, t (a ⊗ b) ≫ c a b = c' a b ≫ (t a ⊗ₘ t b))
    (hΓ : ∀ m a, (Γ' m a).hom = m ⊴ᵣ t a ≫ (Γ m a).hom) : IsLoop Γ' c' where
  naturality f g := by
    rw [hΓ, hΓ, Category.assoc, ← h.naturality, ← id_actionHom, ← id_actionHom,
      ← actionHom_comp_assoc, ← actionHom_comp_assoc, ht, Category.comp_id, Category.id_comp]
  action m a b := by
    have h₁ := congrArg (fun f => m ⊴ᵣ f) (BraidedCategory.braiding_inv_naturality_right a (t b))
    simp only [actionHomRight_comp, actionHomRight_whiskerRight, whiskerRight_actionHomLeft,
      Category.assoc] at h₁
    rw [hΓ, hΓ, h.action, ← cancel_epi (αᵣ m a b).hom, reassoc_of% h₁]
    simp
  tensor m a b := by
    have h₁ := h.naturality (m ⊴ᵣ t a) (𝟙 b)
    rw [actionHom_id] at h₁
    rw [hΓ, hΓ, hΓ, h.tensor, ← actionHomRight_comp_assoc, hc, tensorHom_def']
    simp [reassoc_of% h₁]

attribute [local instance] leftActionOfRight

/-- The law of a disc beside another one, for the left action and for the right one. -/
theorem id_tensor_iff (m : M) (a b : A) :
    (Γ m b).inv ⊵ᵣ a = (αₗ a b m).inv ≫ (β_ b a).inv ⊵ₗ m ≫ (αₗ b a m).hom ≫
      (Γ (m ⊙ᵣ a) b).inv ≫ (αₗ b a m).inv ≫ (β_ a b).inv ⊵ₗ m ≫ (αₗ a b m).hom ↔
    (Γ (m ⊙ᵣ a) b).hom = (αᵣ m a b).inv ≫ m ⊴ᵣ (β_ b a).inv ≫ (αᵣ m b a).hom ≫
      (Γ m b).hom ⊵ᵣ a ≫ (αᵣ m b a).inv ≫ m ⊴ᵣ (β_ a b).inv ≫ (αᵣ m a b).hom := by
  have hl (a b : A) : (αₗ a b m).hom = m ⊴ᵣ (β_ a b).hom ≫ (αᵣ m b a).hom := rfl
  have hl' (a b : A) : (αₗ a b m).inv = (αᵣ m b a).inv ≫ m ⊴ᵣ (β_ a b).inv := rfl
  have hw {x y : A} (f : x ⟶ y) : f ⊵ₗ m = m ⊴ᵣ f := rfl
  simp only [hl, hl', hw, Category.assoc, actionHomRight_inv_hom_assoc]
  rw [← IsIso.inv_eq_inv]
  simp only [IsIso.inv_comp, inv_actionHomLeft, inv_actionHomRight, IsIso.Iso.inv_inv,
    IsIso.Iso.inv_hom, Category.assoc]
  constructor <;> intro h <;> simp [h]

/-- The law of two discs, for the left action and for the right one. -/
theorem tensor_iff (m : M)
    (hn : ∀ {a b : A} (f : a ⟶ b), m ⊴ᵣ f ≫ (Γ m b).hom = (Γ m a).hom ≫ m ⊴ᵣ f) (a b : A) :
    (Γ m (a ⊗ b)).inv = (β_ a b).hom ⊵ₗ m ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom ≫
      (Γ m b).inv ⊵ᵣ a ≫ (Γ (m ⊙ᵣ b) a).inv ≫ (αₗ a b m).inv ↔
    (Γ m (b ⊗ a)).hom = m ⊴ᵣ ((β_ a b).inv ≫ (β_ b a).inv) ≫ (αᵣ m b a).hom ≫
      (Γ (m ⊙ᵣ b) a).hom ≫ (Γ m b).hom ⊵ᵣ a ≫ (αᵣ m b a).inv := by
  have hl (a b : A) : (αₗ a b m).hom = m ⊴ᵣ (β_ a b).hom ≫ (αᵣ m b a).hom := rfl
  have hl' (a b : A) : (αₗ a b m).inv = (αᵣ m b a).inv ≫ m ⊴ᵣ (β_ a b).inv := rfl
  have hw {x y : A} (f : x ⟶ y) : f ⊵ₗ m = m ⊴ᵣ f := rfl
  simp only [hl, hl', hw, Category.assoc]
  rw [← IsIso.inv_eq_inv]
  simp only [IsIso.inv_comp, inv_actionHomLeft, inv_actionHomRight, IsIso.Iso.inv_inv,
    IsIso.Iso.inv_hom, Category.assoc]
  generalize hP : (αᵣ m b a).hom ≫ (Γ (m ⊙ᵣ b) a).hom ≫ (Γ m b).hom ⊵ᵣ a ≫ (αᵣ m b a).inv = P
  have h₁ : (Γ m (a ⊗ b)).hom = m ⊴ᵣ (β_ a b).hom ≫ (Γ m (b ⊗ a)).hom ≫ m ⊴ᵣ (β_ a b).inv := by
    rw [← hn, actionHomRight_hom_inv_assoc]
  have h₂ := hn ((β_ a b).inv ≫ (β_ b a).inv)
  rw [reassoc_of% hP, h₁, cancel_epi, ← actionHomRight_comp_assoc]
  constructor <;> intro h
  · have h₃ : (Γ m (b ⊗ a)).hom = P ≫ m ⊴ᵣ ((β_ a b).inv ≫ (β_ b a).inv) := by
      rwa [← cancel_mono (m ⊴ᵣ (β_ a b).inv), Category.assoc]
    rw [← cancel_mono (m ⊴ᵣ ((β_ a b).inv ≫ (β_ b a).inv)), Category.assoc, ← h₃, h₂]
  · have h₃ : (Γ m (b ⊗ a)).hom = P ≫ m ⊴ᵣ ((β_ a b).inv ≫ (β_ b a).inv) := by
      rw [← cancel_epi (m ⊴ᵣ ((β_ a b).inv ≫ (β_ b a).inv)), h₂, ← Category.assoc, ← h]
    rw [h₃, Category.assoc]

/-- With the inverses of the loops `Γ` a left module category is one over the annulus if the loops
obey their laws on the right one, two discs being turned against the double braiding. -/
theorem isAnnulusModule_iff_isLoop : IsAnnulusModule (fun (a : A) (m : M) => (Γ m a).symm) ↔
    IsLoop Γ fun a b => (β_ b a).inv ≫ (β_ a b).inv := by
  have hn (h : ∀ {m n : M} {a b : A} (f : m ⟶ n) (g : a ⟶ b),
      (f ⊙ᵣₘ g) ≫ (Γ n b).hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g)) (m : M) {a b : A} (f : a ⟶ b) :
      m ⊴ᵣ f ≫ (Γ m b).hom = (Γ m a).hom ≫ m ⊴ᵣ f := by
    simpa using h (𝟙 m) f
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have h {m n : M} {a b : A} (f : m ⟶ n) (g : a ⟶ b) :
        (f ⊙ᵣₘ g) ≫ (Γ n b).hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g) := by
      have h : (f ⊙ᵣₘ g) ≫ (Γ n b).inv = (Γ m a).inv ≫ (f ⊙ᵣₘ g) := h₁ g f
      rw [← Iso.inv_comp_eq, ← reassoc_of% h, Iso.inv_hom_id, Category.comp_id]
    exact ⟨h, fun m a b => (id_tensor_iff m a b).1 (h₂ a b m),
      fun m a b => (tensor_iff m (hn h m) b a).1 (h₃ b a m)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun {a b m n} f g => ?_, fun a b m => (id_tensor_iff m a b).2 (h₂ m a b),
      fun a b m => (tensor_iff m (hn h₁ m) a b).2 (h₃ m b a)⟩
    change (g ⊙ᵣₘ f) ≫ (Γ n b).inv = (Γ m a).inv ≫ (g ⊙ᵣₘ f)
    rw [Iso.eq_inv_comp, ← reassoc_of% (h₁ g f), Iso.hom_inv_id, Category.comp_id]

end Supplements.AnnulusTensor
