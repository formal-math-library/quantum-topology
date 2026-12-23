/-
Euler's formula for the connected pieces of a combinatorial map of genus zero.
-/
import Canon.Lemmas.CombinatorialMap.GenusZeroGluing

/-!
# Pieces of a map of genus zero

A set `P` of darts that is closed under the rotation and the flip of a map is a union of pieces.
The cycles of a permutation and the pieces split between `P` and its complement, so Euler's
inequality on both sides makes both of them maps of genus zero
(`CombinatorialMapB.IsGenusZero.subtypePerm_of_closed`).

## Main results

* `CombinatorialMapB.card_quotient_eq_add_of_closed`: classes split along a union of classes.
* `CombinatorialMapB.sup_subtypePerm_iff`: the pieces of the part of a map on a union of pieces.
* `CombinatorialMapB.IsGenusZero.subtypePerm_of_closed`: such a part has genus zero.
-/

namespace CombinatorialMapB

open Equiv

variable {D : Type*}

/-- The classes of a relation are those inside a union of classes and those outside. -/
theorem card_quotient_eq_add_of_closed [Finite D] (r : Setoid D) (P : D → Prop)
    (hP : ∀ u v, r u v → (P u ↔ P v)) :
    Nat.card (Quotient r) = Nat.card (Quotient (r.comap (Subtype.val : {d // P d} → D))) +
      Nat.card (Quotient (r.comap (Subtype.val : {d // ¬ P d} → D))) := by
  classical
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := Quotient.lift (fun u => if h : P u then Sum.inl (Quotient.mk _ (⟨u, h⟩ : {d // P d}))
        else Sum.inr (Quotient.mk _ (⟨u, h⟩ : {d // ¬ P d}))) ?_
      invFun := Sum.elim (Quotient.map Subtype.val fun _ _ h => h)
        (Quotient.map Subtype.val fun _ _ h => h)
      left_inv := ?_
      right_inv := ?_ }
  · intro u v huv
    by_cases hu : P u
    · rw [dif_pos hu, dif_pos ((hP u v huv).1 hu)]
      exact congrArg Sum.inl (Quotient.sound huv)
    · rw [dif_neg hu, dif_neg fun hv => hu ((hP u v huv).2 hv)]
      exact congrArg Sum.inr (Quotient.sound huv)
  · intro q
    induction q using Quotient.inductionOn with
    | h u =>
      by_cases hu : P u <;> simp [hu]
  · rintro (q | q) <;> induction q using Quotient.inductionOn with
    | h u => simp [u.2]

/-- The cycles of the restriction of a permutation to a closed set. -/
theorem sameCycle_setoid_subtypePerm (f : Perm D) {P : D → Prop} (hf : ∀ d, P (f d) ↔ P d) :
    Perm.SameCycle.setoid (f.subtypePerm hf) = (Perm.SameCycle.setoid f).comap Subtype.val :=
  Setoid.ext fun _ _ => Perm.sameCycle_subtypePerm

/-- Membership in a closed set is constant along the cycles. -/
theorem iff_of_sameCycle {f : Perm D} {P : D → Prop} (hf : ∀ d, P (f d) ↔ P d) {u v : D}
    (h : f.SameCycle u v) : P u ↔ P v :=
  iff_of_eq (sameCycle_setoid_le_ker hf h)

/-- Two darts of a union of pieces are in one piece of it exactly when they are in one piece of
the map. -/
theorem sup_subtypePerm_iff {σ α : Perm D} {P : D → Prop} (hσ : ∀ d, P (σ d) ↔ P d)
    (hα : ∀ d, P (α d) ↔ P d) (u v : {d // P d}) :
    (Perm.SameCycle.setoid (σ.subtypePerm hσ) ⊔ Perm.SameCycle.setoid (α.subtypePerm hα)) u v ↔
      (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) u.1 v.1 := by
  set r := Perm.SameCycle.setoid (σ.subtypePerm hσ) ⊔ Perm.SameCycle.setoid (α.subtypePerm hα)
  constructor
  · intro h
    exact (sup_le (c := (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α).comap Subtype.val)
      (fun a b hab => (le_sup_left : Perm.SameCycle.setoid σ ≤ _) (Perm.sameCycle_subtypePerm.1 hab))
      (fun a b hab => (le_sup_right : Perm.SameCycle.setoid α ≤ _)
        (Perm.sameCycle_subtypePerm.1 hab))) h
  · intro h
    let m : Setoid D :=
      { r := fun a b => (¬ P a ∧ ¬ P b) ∨ ∃ (ha : P a) (hb : P b), r ⟨a, ha⟩ ⟨b, hb⟩
        iseqv :=
          { refl := fun a => (em (P a)).symm.imp (fun h => ⟨h, h⟩) fun h => ⟨h, h, r.refl' _⟩
            symm := fun h => h.imp And.symm fun ⟨ha, hb, h⟩ => ⟨hb, ha, r.symm' h⟩
            trans := by
              rintro a b c (⟨ha, hb⟩ | ⟨ha, hb, h⟩) (⟨hb', hc⟩ | ⟨hb', hc, h'⟩)
              · exact Or.inl ⟨ha, hc⟩
              · exact absurd hb' hb
              · exact absurd hb hb'
              · exact Or.inr ⟨ha, hc, r.trans' h h'⟩ } }
    have hstep : ∀ (f : Perm D) (hf : ∀ d, P (f d) ↔ P d),
        Perm.SameCycle.setoid (f.subtypePerm hf) ≤ r → Perm.SameCycle.setoid f ≤ m := by
      intro f hf hle a b hab
      refine Perm.SameCycle.rel_of_forall_rel_apply m.iseqv (fun a => ?_) hab
      by_cases ha : P a
      · exact Or.inr ⟨ha, (hf a).2 ha, hle ⟨1, by rw [zpow_one]; rfl⟩⟩
      · exact Or.inl ⟨ha, fun h => ha ((hf a).1 h)⟩
    rcases (sup_le (hstep σ hσ le_sup_left) (hstep α hα le_sup_right)) h with ⟨hu, -⟩ | ⟨_, _, h'⟩
    · exact absurd u.2 hu
    · exact h'

/-- **A union of pieces of a map of genus zero has genus zero.** -/
theorem IsGenusZero.subtypePerm_of_closed [Finite D] {σ α : Perm D} {P : D → Prop}
    (hσ : ∀ d, P (σ d) ↔ P d) (hα : ∀ d, P (α d) ↔ P d) (h : IsGenusZero σ α) :
    IsGenusZero (σ.subtypePerm hσ) (α.subtypePerm hα) := by
  classical
  have hσ' : ∀ d, ¬ P (σ d) ↔ ¬ P d := fun d => not_congr (hσ d)
  have hα' : ∀ d, ¬ P (α d) ↔ ¬ P d := fun d => not_congr (hα d)
  have hφ : ∀ d, P ((σ * α) d) ↔ P d := fun d => (hσ _).trans (hα d)
  have hφ' : ∀ d, ¬ P ((σ * α) d) ↔ ¬ P d := fun d => not_congr (hφ d)
  rw [isGenusZero_iff] at h ⊢
  have e1 := card_quotient_eq_add_of_closed (Perm.SameCycle.setoid σ) P
    fun u v huv => iff_of_sameCycle hσ huv
  have e2 := card_quotient_eq_add_of_closed (Perm.SameCycle.setoid α) P
    fun u v huv => iff_of_sameCycle hα huv
  have e3 := card_quotient_eq_add_of_closed (Perm.SameCycle.setoid (σ * α)) P
    fun u v huv => iff_of_sameCycle hφ huv
  have e4 := card_quotient_eq_add_of_closed
    (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) P
    fun u v huv => sup_rel_iff_of_closed hσ hα huv
  have e5 : Nat.card D = Nat.card {d // P d} + Nat.card {d // ¬ P d} := by
    classical
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl P)).symm
  have hs := fun (Q : D → Prop) (a : ∀ d, Q (σ d) ↔ Q d) (b : ∀ d, Q (α d) ↔ Q d) =>
    Setoid.ext (s := Perm.SameCycle.setoid (σ.subtypePerm a) ⊔
      Perm.SameCycle.setoid (α.subtypePerm b))
      (t := (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α).comap Subtype.val)
      (sup_subtypePerm_iff a b)
  have hm : σ.subtypePerm hσ * α.subtypePerm hα = (σ * α).subtypePerm hφ := by ext; rfl
  have hm' : σ.subtypePerm (p := fun d => ¬ P d) hσ' * α.subtypePerm (p := fun d => ¬ P d) hα' = (σ * α).subtypePerm (p := fun d => ¬ P d) hφ' := by ext; rfl
  have i1 := Perm.card_cycles_add_le (σ.subtypePerm hσ) (α.subtypePerm hα)
  have i2 := Perm.card_cycles_add_le (σ.subtypePerm (p := fun d => ¬ P d) hσ') (α.subtypePerm (p := fun d => ¬ P d) hα')
  rw [hm, hs P hσ hα] at i1 ⊢
  rw [hm', hs (fun d => ¬ P d) hσ' hα'] at i2
  simp only [sameCycle_setoid_subtypePerm] at i1 i2 ⊢
  omega

end CombinatorialMapB
