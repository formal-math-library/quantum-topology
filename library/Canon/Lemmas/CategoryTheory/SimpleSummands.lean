/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Retracts of finite sums of simple objects

In a preadditive category with kernels a retract of the biproduct of a finite family of simple
objects is the biproduct of a subfamily, and a non-zero map to such a biproduct from a simple
object is, followed by some projection, an isomorphism. No assumption is made on the
endomorphisms of the simple objects.

## Main results

* `CategoryTheory.Limits.Bicone.exists_simple_summands_of_retract`
* `CategoryTheory.Limits.Bicone.exists_isIso_comp_π_of_simple`
-/

noncomputable section

universe v u

open CategoryTheory Limits

namespace CategoryTheory.Limits.Bicone

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C] {n : ℕ} {S : Fin n → C}
  {b : Bicone S}

/-- A non-zero map from a simple object to a finite sum of simple objects is, followed by some
projection, an isomorphism. -/
theorem exists_isIso_comp_π_of_simple (hb : b.IsBilimit) (hS : ∀ i, Simple (S i)) {T : C}
    [Simple T] {t : T ⟶ b.pt} (ht : t ≠ 0) : ∃ i, IsIso (t ≫ b.π i) := by
  by_contra hall
  refine ht ((Category.comp_id t).symm.trans ?_)
  rw [← CategoryTheory.Limits.IsBilimit.total hb, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := hS i
  have h0 : t ≫ b.π i = 0 := by
    by_contra hne
    exact hall ⟨i, isIso_of_hom_simple hne⟩
  rw [← Category.assoc, h0, zero_comp]

/-- A retract of a finite sum of simple objects that meets only the summands in a finite set is
the sum of a subfamily. -/
theorem exists_simple_summands_of_retract_of_finset (hb : b.IsBilimit) (hS : ∀ i, Simple (S i))
    (J : Finset (Fin n)) :
    ∀ {R : C} (i : R ⟶ b.pt) (e : b.pt ⟶ R), i ≫ e = 𝟙 R → (∀ j, j ∉ J → i ≫ b.π j = 0) →
      ∃ (m : ℕ) (σ : Fin m → Fin n) (c : Bicone fun q => S (σ q)),
        c.pt = R ∧ Nonempty c.IsBilimit := by
  induction J using Finset.strongInduction with | _ J ih => ?_
  intro R i e hie hJ
  by_cases h0 : ∀ j ∈ J, i ≫ b.π j = 0
  · have hi : i = 0 := by
      rw [← Category.comp_id i, ← CategoryTheory.Limits.IsBilimit.total hb, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ J
      · rw [← Category.assoc, h0 j hj, zero_comp]
      · rw [← Category.assoc, hJ j hj, zero_comp]
    have hR : 𝟙 R = 0 := by rw [← hie, hi, zero_comp]
    exact ⟨0, Fin.elim0,
      { pt := R, π := fun q => q.elim0, ι := fun q => q.elim0, ι_π := fun q => q.elim0 },
      rfl, ⟨isBilimitOfTotal _ (by simp [hR])⟩⟩
  push Not at h0
  obtain ⟨a, ha, hne⟩ := h0
  have := hS a
  have hq : e ≫ i ≫ b.π a ≠ 0 := fun h => hne <| by
    rw [← Category.id_comp (i ≫ b.π a), ← hie, Category.assoc, h, comp_zero]
  obtain ⟨j, hj⟩ : ∃ j, b.ι j ≫ e ≫ i ≫ b.π a ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hq ((Category.id_comp _).symm.trans ?_)
    rw [← CategoryTheory.Limits.IsBilimit.total hb, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun j _ => by rw [Category.assoc, hall j, comp_zero]
  have := hS j
  have := isIso_of_hom_simple hj
  let r := i ≫ b.π a
  let s : S a ⟶ R := inv (b.ι j ≫ e ≫ i ≫ b.π a) ≫ b.ι j ≫ e
  have hsr : s ≫ r = 𝟙 _ := by
    simp only [s, r, Category.assoc]
    exact IsIso.inv_hom_id _
  have hlift : (𝟙 R - r ≫ s) ≫ r = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hsr, Category.comp_id, sub_self]
  let t := kernel.lift r (𝟙 R - r ≫ s) hlift
  let κ := kernel.ι r
  have htκ : t ≫ κ = 𝟙 R - r ≫ s := kernel.lift_ι _ _ _
  have hκt : κ ≫ t = 𝟙 _ := (cancel_mono κ).1 <| by
    rw [Category.assoc, htκ, Category.id_comp, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, kernel.condition, zero_comp, sub_zero]
  obtain ⟨m, σ, ⟨K, cπ, cι, cιπ⟩, hc, ⟨hcb⟩⟩ :=
    ih (J.erase a) (Finset.erase_ssubset ha) (κ ≫ i) (e ≫ t)
    (by simp [reassoc_of% hie, hκt]) fun q hq => by
      rw [Category.assoc]
      by_cases hqa : q = a
      · subst hqa
        exact kernel.condition r
      · rw [hJ q fun h => hq (Finset.mem_erase.2 ⟨hqa, h⟩), comp_zero]
  dsimp only at hc
  subst hc
  let c : Bicone fun q => S (σ q) := ⟨_, cπ, cι, cιπ⟩
  have hst : s ≫ t = 0 := (cancel_mono κ).1 <| by
    rw [Category.assoc, htκ, zero_comp, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      hsr, Category.id_comp, sub_self]
  let ι' : ∀ q, S (Fin.cons (α := fun _ => Fin n) a σ q) ⟶ R :=
    Fin.cases s fun q => c.ι q ≫ κ
  let π' : ∀ q, R ⟶ S (Fin.cons (α := fun _ => Fin n) a σ q) :=
    Fin.cases r fun q => t ≫ c.π q
  refine ⟨m + 1, Fin.cons a σ,
    { pt := R, π := π', ι := ι', ι_π := fun p q => ?_ }, rfl, ⟨isBilimitOfTotal _ ?_⟩⟩
  · refine Fin.cases ?_ (fun p => ?_) p <;> refine Fin.cases ?_ (fun q => ?_) q
    · rw [dif_pos rfl]
      exact hsr.trans rfl
    · rw [dif_neg (Fin.succ_ne_zero q).symm]
      change s ≫ t ≫ c.π q = 0
      rw [← Category.assoc, hst, zero_comp]
    · rw [dif_neg (Fin.succ_ne_zero p)]
      change (c.ι p ≫ κ) ≫ r = 0
      rw [Category.assoc, kernel.condition, comp_zero]
    · change (c.ι p ≫ κ) ≫ t ≫ c.π q = _
      rw [Category.assoc, ← Category.assoc κ, hκt, Category.id_comp, c.ι_π]
      by_cases hpq : p = q
      · subst hpq
        rw [dif_pos rfl, dif_pos rfl]
        rfl
      · rw [dif_neg hpq, dif_neg fun h => hpq (Fin.succ_injective _ h)]
        rfl
  · change ∑ q, π' q ≫ ι' q = 𝟙 R
    rw [Fin.sum_univ_succ]
    change r ≫ s + ∑ q, (t ≫ c.π q) ≫ c.ι q ≫ κ = 𝟙 R
    have : ∑ q, (t ≫ c.π q) ≫ c.ι q ≫ κ = t ≫ κ := by
      calc ∑ q, (t ≫ c.π q) ≫ c.ι q ≫ κ = t ≫ (∑ q, c.π q ≫ c.ι q) ≫ κ := by
            simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
        _ = t ≫ κ := by
            rw [show ∑ q, c.π q ≫ c.ι q = 𝟙 c.pt from CategoryTheory.Limits.IsBilimit.total hcb]
            exact congrArg (t ≫ ·) (Category.id_comp κ)
    rw [this, htκ, add_sub_cancel]

/-- **A retract of a finite sum of simple objects is the sum of a subfamily.** -/
theorem exists_simple_summands_of_retract (hb : b.IsBilimit) (hS : ∀ i, Simple (S i)) {R : C}
    (i : R ⟶ b.pt) (e : b.pt ⟶ R) (hie : i ≫ e = 𝟙 R) :
    ∃ (m : ℕ) (σ : Fin m → Fin n) (c : Bicone fun q => S (σ q)),
      c.pt = R ∧ Nonempty c.IsBilimit :=
  exists_simple_summands_of_retract_of_finset hb hS Finset.univ i e hie
    fun j hj => absurd (Finset.mem_univ j) hj

end CategoryTheory.Limits.Bicone

end
