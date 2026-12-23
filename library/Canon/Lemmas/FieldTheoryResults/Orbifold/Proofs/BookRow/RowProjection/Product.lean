/-
Products of slots and a lax monoidal functor.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Braided
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.SlotBraid
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The projection onto the product at the slots

A lax monoidal functor has a map from the product of its values at the slots to its value at
their product, natural in the objects.  An exchange of strands at two neighbouring slots that the
maps to the objects carry to the crossing of the two objects is carried by these maps to the
crossing of the slots.

## Main definitions

* `FieldTheoryResults.Orbifold.slotsμ`: the map onto the value at the product.
* `FieldTheoryResults.Orbifold.slotExchange`: a map of two neighbouring slots among the others.

## Main results

* `FieldTheoryResults.Orbifold.slotsμ_natural`: naturality.
* `FieldTheoryResults.Orbifold.slotsMap_slotsμ_slotCross`: exchanges become crossings.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open Braid.BraidGroup (adjSwap)

universe v' u' v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A map of two neighbouring slots among the others**, to the family from the family exchanged
there. -/
def slotExchange : ∀ {n : ℕ} (i : Fin (n - 1)) {a b : Fin n → C},
    (a ⟨i + 1, by omega⟩ ⊗ a ⟨i, by omega⟩ ⟶ a ⟨i, by omega⟩ ⊗ a ⟨i + 1, by omega⟩) →
    (∀ s, b s = a (adjSwap n i s)) → (slotsObj b ⟶ slotsObj a)
  | 0, i, _, _, _, _ => i.elim0
  | 1, i, _, _, _, _ => i.elim0
  | n + 2, ⟨0, _⟩, a, b, g, h =>
    (eqToHom ((h 0).trans (congrArg a (Equiv.swap_apply_left _ _))) ⊗ₘ
      (eqToHom ((h (Fin.succ 0)).trans (congrArg a (Equiv.swap_apply_right _ _))) ⊗ₘ
        slotsMap fun s : Fin n => eqToHom ((h s.succ.succ).trans (congrArg a
          (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))))) ≫
      (α_ _ _ _).inv ≫ g ▷ (slotsObj fun s : Fin n => a s.succ.succ) ≫ (α_ _ _ _).hom
  | n + 2, ⟨i + 1, hi⟩, a, b, g, h =>
    eqToHom (h 0 |>.trans (congrArg a
      (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))) ⊗ₘ
      slotExchange (n := n + 1) ⟨i, by omega⟩ (a := fun s => a s.succ) (b := fun s => b s.succ) g
        fun s => h s.succ |>.trans (congrArg a (adjSwap_succ_apply i (by omega) s))

variable {𝒞 : Type u'} [Category.{v'} 𝒞] [MonoidalCategory 𝒞] (F : 𝒞 ⥤ C) [F.LaxMonoidal]

/-- **The map from the product of the values at the slots to the value at the product.** -/
def slotsμ : ∀ {n : ℕ} (P : Fin n → 𝒞), slotsObj (fun s => F.obj (P s)) ⟶ F.obj (slotsObj P)
  | 0, _ => ε F
  | _ + 1, P => F.obj (P 0) ◁ slotsμ (fun s => P s.succ) ≫ μ F (P 0) _

/-- **It is natural in the objects at the slots.** -/
theorem slotsμ_natural : ∀ {n : ℕ} {P Q : Fin n → 𝒞} (f : ∀ s, P s ⟶ Q s),
    slotsMap (fun s => F.map (f s)) ≫ slotsμ F Q = slotsμ F P ≫ F.map (slotsMap f)
  | 0, _, _, _ => by simp [slotsMap, slotsμ]
  | _ + 1, P, Q, f => by
    simp only [slotsMap, slotsμ, Category.assoc]
    rw [← μ_natural, ← MonoidalCategory.id_tensorHom (F.obj (P 0)),
      ← MonoidalCategory.id_tensorHom (F.obj (Q 0)), tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, slotsμ_natural, Category.comp_id, Category.id_comp]

section Step

variable {A B W A' B' W' : 𝒞} {N₀ N₁ Z' M₀ M₁ Z : C}

/-- An exchange of the first two of several slots. -/
theorem exchange_head {u : A' ⟶ B} {v : B' ⟶ A} {w : W' ⟶ W} {c : B ⊗ A ⟶ A ⊗ B}
    {ρ₀ : N₀ ⟶ F.obj A'} {ρ₁ : N₁ ⟶ F.obj B'} {X' X : C} {s' : Z' ⟶ X'} {t' : X' ⟶ F.obj W'}
    {eu : N₀ ⟶ M₁} {ev : N₁ ⟶ M₀} {ew : Z' ⟶ Z} {σ₁ : M₁ ⟶ F.obj B} {σ₀ : M₀ ⟶ F.obj A}
    {π₀ : M₀ ⟶ F.obj A} {π₁ : M₁ ⟶ F.obj B} {s : Z ⟶ X} {t : X ⟶ F.obj W}
    {g : M₁ ⊗ M₀ ⟶ M₀ ⊗ M₁} (hu : ρ₀ ≫ F.map u = eu ≫ σ₁) (hv : ρ₁ ≫ F.map v = ev ≫ σ₀)
    (hw : s' ≫ t' ≫ F.map w = ew ≫ s ≫ t)
    (hg : (σ₁ ⊗ₘ σ₀) ≫ μ F B A ≫ F.map c = g ≫ (π₀ ⊗ₘ π₁) ≫ μ F A B) :
    (ρ₀ ⊗ₘ (ρ₁ ⊗ₘ s')) ≫ (F.obj A' ◁ (F.obj B' ◁ t' ≫ μ F B' W') ≫ μ F A' (B' ⊗ W')) ≫
        F.map ((u ⊗ₘ (v ⊗ₘ w)) ≫ (α_ B A W).inv ≫ c ▷ W ≫ (α_ A B W).hom) =
      ((eu ⊗ₘ (ev ⊗ₘ ew)) ≫ (α_ M₁ M₀ Z).inv ≫ g ▷ Z ≫ (α_ M₀ M₁ Z).hom) ≫
        (π₀ ⊗ₘ (π₁ ⊗ₘ s)) ≫ F.obj A ◁ (F.obj B ◁ t ≫ μ F B W) ≫ μ F A (B ⊗ W) := by
  simp only [F.map_comp, Category.assoc]
  rw [← μ_natural_assoc]
  simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc, ← μ_natural,
    Category.id_comp, Category.comp_id]
  have e : ∀ q : Z ⟶ F.obj W,
      (σ₁ ⊗ₘ (σ₀ ⊗ₘ q) ≫ μ F A W) ≫ μ F B (A ⊗ W) ≫ F.map (α_ B A W).inv ≫ F.map (c ▷ W) ≫
          F.map (α_ A B W).hom =
        (α_ M₁ M₀ Z).inv ≫ g ▷ Z ≫ (α_ M₀ M₁ Z).hom ≫
          (π₀ ⊗ₘ (π₁ ⊗ₘ q) ≫ μ F B W) ≫ μ F A (B ⊗ W) := fun q => by
    calc
      _ = (σ₁ ⊗ₘ (σ₀ ⊗ₘ q)) ≫ (α_ _ _ _).inv ≫ μ F B A ▷ _ ≫
          μ F (B ⊗ A) W ≫ F.map (c ▷ W) ≫ F.map (α_ A B W).hom := by
        rw [← associativity_inv_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          Category.comp_id]
      _ = (α_ M₁ M₀ Z).inv ≫ ((σ₁ ⊗ₘ σ₀) ≫ μ F B A ≫ F.map c ⊗ₘ q) ≫
          μ F (A ⊗ B) W ≫ F.map (α_ A B W).hom := by
        rw [← μ_natural_left_assoc, associator_inv_naturality_assoc, ← tensorHom_id,
          ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
        simp
      _ = (α_ M₁ M₀ Z).inv ≫ g ▷ Z ≫ ((π₀ ⊗ₘ π₁) ⊗ₘ q) ≫ μ F A B ▷ _ ≫
          μ F (A ⊗ B) W ≫ F.map (α_ A B W).hom := by
        rw [hg, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc]
        simp
      _ = _ := by
        rw [associativity, associator_naturality_assoc, ← id_tensorHom,
          tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [hu, hv, hw, ← e, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]

/-- An exchange beside the first slot. -/
theorem exchange_tail {u : A' ⟶ A} {w : W' ⟶ W} {ρ₀ : N₀ ⟶ F.obj A'} {X' X : C} {s' : Z' ⟶ X'}
    {t' : X' ⟶ F.obj W'} {eu : N₀ ⟶ M₀} {ew : Z' ⟶ Z} {π₀ : M₀ ⟶ F.obj A} {s : Z ⟶ X}
    {t : X ⟶ F.obj W} (hu : ρ₀ ≫ F.map u = eu ≫ π₀) (hw : s' ≫ t' ≫ F.map w = ew ≫ s ≫ t) :
    (ρ₀ ⊗ₘ s') ≫ (F.obj A' ◁ t' ≫ μ F A' W') ≫ F.map (u ⊗ₘ w) =
      (eu ⊗ₘ ew) ≫ (π₀ ⊗ₘ s) ≫ F.obj A ◁ t ≫ μ F A W := by
  simp only [← id_tensorHom, Category.assoc]
  rw [← μ_natural]
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, hu, hw]

end Step

variable [BraidedCategory 𝒞]

/-- **An exchange of strands at two neighbouring slots becomes a crossing of the slots**: `π` are
the maps to the objects after it, `ρ` those before it. -/
theorem slotsMap_slotsμ_slotCross : ∀ {n : ℕ} (i : Fin (n - 1)) (e : Bool) {P Pb : Fin n → 𝒞}
    {M Mb : Fin n → C} (hP : ∀ s, Pb s = P (adjSwap n i s)) (hM : ∀ s, Mb s = M (adjSwap n i s))
    (π ρ : ∀ s, M s ⟶ F.obj (P s)) (ρb : ∀ s, Mb s ⟶ F.obj (Pb s)),
    (∀ s, ρb s ≫ eqToHom (congrArg F.obj (hP s)) = eqToHom (hM s) ≫ ρ (adjSwap n i s)) →
    (∀ s : Fin n, (s : ℕ) ≠ i → (s : ℕ) ≠ i + 1 → ρ s = π s) →
    ∀ (g : M ⟨i + 1, by omega⟩ ⊗ M ⟨i, by omega⟩ ⟶ M ⟨i, by omega⟩ ⊗ M ⟨i + 1, by omega⟩),
    (ρ _ ⊗ₘ ρ _) ≫ μ F _ _ ≫ F.map (cross e (P ⟨i + 1, by omega⟩) (P ⟨i, by omega⟩)) =
      g ≫ (π _ ⊗ₘ π _) ≫ μ F _ _ →
    slotsMap ρb ≫ slotsμ F Pb ≫ F.map (slotCross i e hP) =
      slotExchange i g hM ≫ slotsMap π ≫ slotsμ F P
  | 0, i, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => i.elim0
  | 1, i, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => i.elim0
  | n + 2, ⟨0, hi⟩, e, P, Pb, M, Mb, hP, hM, π, ρ, ρb, hb, hr, g, hg => by
    have key : ∀ (s t : Fin (n + 2)) (r : adjSwap (n + 2) ⟨0, hi⟩ s = t),
        ρb s ≫ F.map (eqToHom (hP s |>.trans (congrArg P r))) =
          eqToHom (hM s |>.trans (congrArg M r)) ≫ ρ t := fun s t r => by
      subst r
      rw [eqToHom_map]
      exact hb s
    have h2 : ∀ s : Fin n, adjSwap (n + 2) ⟨0, hi⟩ s.succ.succ = s.succ.succ := fun s =>
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have rest : (slotsMap fun s : Fin n => ρb s.succ.succ) ≫
        slotsμ F (fun s => Pb s.succ.succ) ≫
          F.map (slotsMap fun s : Fin n => eqToHom ((hP _).trans (congrArg P (h2 s)))) =
        (slotsMap fun s : Fin n => eqToHom ((hM _).trans (congrArg M (h2 s)))) ≫
          (slotsMap fun s : Fin n => π s.succ.succ) ≫ slotsμ F fun s => P s.succ.succ := by
      rw [← slotsμ_natural, ← Category.assoc, slotsMap_comp, ← Category.assoc, slotsMap_comp]
      refine congrArg (fun f => slotsMap f ≫ slotsμ F fun s : Fin n => P s.succ.succ)
        (funext fun s => ?_)
      rw [key _ _ (h2 s), hr s.succ.succ (by simp) (by simp)]
    simp only [slotCross, slotExchange]
    exact exchange_head F (key 0 (Fin.succ 0) (Equiv.swap_apply_left _ _))
      (key (Fin.succ 0) 0 (Equiv.swap_apply_right _ _)) rest hg
  | n + 2, ⟨i + 1, hi⟩, e, P, Pb, M, Mb, hP, hM, π, ρ, ρb, hb, hr, g, hg => by
    have key : ∀ (s t : Fin (n + 2)) (r : adjSwap (n + 2) ⟨i + 1, hi⟩ s = t),
        ρb s ≫ eqToHom (congrArg F.obj (hP s |>.trans (congrArg P r))) =
          eqToHom (hM s |>.trans (congrArg M r)) ≫ ρ t := fun s t r => by
      subst r
      exact hb s
    simp only [slotCross, slotExchange]
    refine exchange_tail F ?_ (slotsMap_slotsμ_slotCross (n := n + 1)
      ⟨i, by omega⟩ e _ _
      (fun s => π s.succ) (fun s => ρ s.succ) (fun s => ρb s.succ)
      (fun s => key s.succ _ (adjSwap_succ_apply i (by omega) s))
      (fun s h₁ h₂ => hr s.succ (by simp; omega) (by simp; omega)) g hg)
    rw [eqToHom_map, key 0 0 (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff])), hr 0 (by simp) (by simp)]

end FieldTheoryResults.Orbifold

end
