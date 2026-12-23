/-
The bumps of a fully compressed system are bigons.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.PrimeSystem

/-!
# Leaving out the bumps

A disc with nothing else in its lower ball is a bump.  In a fully compressed system the bumps are
bigons, and what is left without them has two sides in every ball.

## Main results

* `FurtherTheory.exists_hasTwoSides_of_injective`
-/

open Set Equiv Equiv.Perm Relation
open SkeinStructure.Guts SkeinStructure.Guts.DiscSystem

noncomputable section

namespace FurtherTheory

variable {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X} {S V : Type*}

/-- **The bumps are bigons.**  A prime system labelled by some of the slots, with one upper ball
apart from the lower balls, loses its bumps one after another until every ball has two sides.  When
no lower face of the first walk meets a disc twice, each disc left out is a bigon alone in its
lower ball.  The other lower balls stay. -/
theorem exists_hasTwoSides_of_injective (hM : TopManifold.IsTopologicalManifold 3 X) {lo : S → V}
    {σ : Perm S} {τ : S → S} (hinj : ∀ a b, σ.SameCycle a b → lo a = lo b → a = b)
    {r : S → S → Prop} (hr : Equivalence r) :
    ∀ (m : ℕ) (D : DiscSystem A m) (keep : S → Prop)
      (slot : (Σ i, Fin (D.sides i)) ≃ {x // keep x}) (down : Fin m → Bool)
      (hσ : ∀ x, keep (σ x) ↔ keep x) (hτ : ∀ x, keep x → keep (τ x)),
      IsLabelled D slot down (fun x => lo x) (σ.subtypePerm hσ) (fun x => ⟨τ x, hτ x x.2⟩)
        (fun x y => r x y) →
      (∀ x y : {x // keep x}, r x y →
        D.slotFace slot (fun i => !down i) x = D.slotFace slot (fun i => !down i) y) →
      D.IsPrime →
      (∀ i i', D.sideBall i (down i) ≠ D.sideBall i' (!down i')) →
      (∀ i i', D.sideBall i (!down i) = D.sideBall i' (!down i')) →
      (∀ x, ¬keep x → τ x = σ x ∧ σ (σ x) = x) →
      ∃ (m' : ℕ) (D' : DiscSystem A m') (keep' : S → Prop)
        (slot' : (Σ i, Fin (D'.sides i)) ≃ {x // keep' x}) (down' : Fin m' → Bool)
        (hσ' : ∀ x, keep' (σ x) ↔ keep' x) (hτ' : ∀ x, keep' x → keep' (τ x)),
        IsLabelled D' slot' down' (fun x => lo x) (σ.subtypePerm hσ') (fun x => ⟨τ x, hτ' x x.2⟩)
          (fun x y => r x y) ∧
        (∀ x y : {x // keep' x}, r x y →
          D'.slotFace slot' (fun i => !down' i) x = D'.slotFace slot' (fun i => !down' i) y) ∧
        D'.IsPrime ∧ D'.HasTwoSides ∧ (∀ x, ¬keep' x → τ x = σ x ∧ σ (σ x) = x) ∧
        ∀ l, ∃ i, D'.sideBall l (down' l) = D.sideBall i (down i) := by
  intro m
  induction m with
  | zero =>
    exact fun D keep slot down hσ hτ h hface hD _ _ hdrop =>
      ⟨0, D, keep, slot, down, hσ, hτ, h, hface, hD, fun i => i.elim0, hdrop, fun l => ⟨l, rfl⟩⟩
  | succ m ih =>
    intro D keep slot down hσ hτ h hface hD hsep hone hdrop
    by_cases hb : ∃ i, D.IsBump i (down i)
    · obtain ⟨i, hi⟩ := hb
      let keep' : S → Prop := fun x => ∃ hx : keep x, (slot.symm ⟨x, hx⟩).1 ≠ i
      let f : (Σ l, Fin ((D.erase hM hi).sides l)) → {x // keep' x} := fun p =>
        ⟨slot ⟨i.succAbove p.1, p.2⟩, (slot _).2, by
          rw [Subtype.coe_eta, symm_apply_apply]; exact Fin.succAbove_ne i p.1⟩
      have hf : Function.Bijective f := by
        refine ⟨fun p q hpq => ?_, fun ⟨x, hx, hxi⟩ => ?_⟩
        · have := slot.injective (Subtype.ext (congrArg (fun v : {x // keep' x} => (v : S)) hpq))
          obtain ⟨l, j⟩ := p
          obtain ⟨l', j'⟩ := q
          obtain rfl : l = l' := Fin.succAbove_right_injective (congrArg Sigma.fst this)
          exact congrArg (Sigma.mk l) (eq_of_heq (Sigma.mk.inj_iff.1 this).2)
        · obtain ⟨⟨k, j⟩, hk⟩ := slot.surjective ⟨x, hx⟩
          rw [← hk, symm_apply_apply] at hxi
          rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩
          exacts [absurd rfl hxi,
            ⟨⟨l, j⟩, Subtype.ext (congrArg (fun v : {x // keep x} => (v : S)) hk)⟩]
      have hσi : ∀ x : {x // keep x}, (slot.symm (σ.subtypePerm hσ x)).1 = (slot.symm x).1 :=
        h.fst_slot_symm_next
      have hτi : ∀ x : {x // keep x}, (slot.symm x).1 = i ↔ (slot.symm ⟨τ x, hτ x x.2⟩).1 = i :=
        fun x => h.fst_eq_iff_of_sameBlock hi (.rel _ _ (Or.inr rfl))
      have hσ' : ∀ x, keep' (σ x) ↔ keep' x := fun x =>
        ⟨fun ⟨hx, hxi⟩ => ⟨(hσ x).1 hx, fun q => hxi ((hσi ⟨x, (hσ x).1 hx⟩).trans q)⟩,
          fun ⟨hx, hxi⟩ => ⟨(hσ x).2 hx, fun q => hxi ((hσi ⟨x, hx⟩).symm.trans q)⟩⟩
      have hτ' : ∀ x, keep' x → keep' (τ x) := fun x ⟨hx, hxi⟩ =>
        ⟨hτ x hx, fun q => hxi ((hτi ⟨x, hx⟩).2 q)⟩
      let e : {x // keep' x} → {x // keep x} := fun x => ⟨x.1, x.2.1⟩
      have hsep' : ∀ l, (D.erase hM hi).sideBall l (down (i.succAbove l)) =
          D.sideBall (i.succAbove l) (down (i.succAbove l)) := fun l =>
        hi.sideBall_erase_of_notMem hM (hsep (i.succAbove l) i)
      refine (ih (D.erase hM hi) keep' (Equiv.ofBijective f hf) (fun l => down (i.succAbove l)) hσ'
        hτ' ?_ (fun x y q => ?_) (hi.isPrime_erase hM hD) (fun l l' q => ?_)
        (fun l l' => hi.sideBall_erase_eq_of_eq hM (hone _ _)) fun x hx => ?_).imp
          fun m' ⟨D', k, s, d, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ =>
            ⟨D', k, s, d, h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun l =>
              let ⟨l', hl⟩ := h₈ l; ⟨_, hl.trans (hsep' l')⟩⟩
      · exact h.erase hM (hD.edge_eq i (down i)) hi (e := e)
          (fun x y q => Subtype.ext (congrArg (fun v : {x // keep x} => (v : S)) q))
          (Equiv.ofBijective f hf) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
          fun x y q => .rel _ _ (by
            have key : ∀ u v, EqvGen (fun x y : {x // keep x} => r x y) u v → r u v :=
              fun u v q => Setoid.eqvGen_le (s := ⟨fun x y : {x // keep x} => r x y,
                fun _ => hr.refl _, hr.symm, hr.trans⟩) (fun _ _ q => q) q
            exact key _ _ q)
      · exact (hi.slotFace_erase_eq_iff hM (hD.edge_eq i (down i)) (e := e)
          (Equiv.ofBijective f hf) (fun _ _ => rfl) (b := fun k => !down k)
          (b' := fun k => !down k)).2 (hface (e x) (e y) q)
      · rw [hsep' l] at q
        refine hsep (i.succAbove l) (i.succAbove l') (connectedComponentIn_eq ?_)
        show D.side (i.succAbove l') (!down (i.succAbove l')) 0 ∈
          D.sideBall (i.succAbove l) (down (i.succAbove l))
        rw [q]
        exact side_mem_sideBall (D := D.erase hM hi) l' _ 0
      · by_cases hk : keep x
        · have hxi : (slot.symm ⟨x, hk⟩).1 = i := not_not.1 fun q => hx ⟨hk, q⟩
          -- the disc is alone in its lower ball, and meets each lower face once
          have key : ∀ u v : {x // keep x}, (slot.symm u).1 = i → (slot.symm v).1 = i →
              lo u = lo v → (u : S) = v := fun u v hu hv hl =>
            hinj _ _ (sameCycle_subtypePerm.1 ((h.sameCycle_iff u v).2 (hu.trans hv.symm))) hl
          have hτx : τ x = σ x := key ⟨τ x, hτ x hk⟩ (σ.subtypePerm hσ ⟨x, hk⟩)
            ((hτi ⟨x, hk⟩).1 hxi) ((hσi ⟨x, hk⟩).trans hxi) (h.lo_across ⟨x, hk⟩)
          refine ⟨hτx, ?_⟩
          rw [← hτx]
          exact key (σ.subtypePerm hσ ⟨τ x, hτ x hk⟩) ⟨x, hk⟩
            ((hσi ⟨τ x, hτ x hk⟩).trans ((hτi ⟨x, hk⟩).1 hxi)) hxi (h.lo_next_across ⟨x, hk⟩)
        · exact hdrop x hk
    · refine ⟨m + 1, D, keep, slot, down, hσ, hτ, h, hface, hD, fun i b => ?_, hdrop,
        fun l => ⟨l, rfl⟩⟩
      have hnb : ¬D.IsBump i (down i) := fun hall => hb ⟨i, hall⟩
      simp only [IsBump, not_forall] at hnb
      obtain ⟨l, b', z₀, hz₀, hne⟩ := hnb
      have hl : ∀ z', D.side l b' z' ∈ D.sideBall i (down i) := fun z' => by
        rw [show D.sideBall i (down i) = connectedComponentIn D.cut (D.side l b' z₀) from
          connectedComponentIn_eq hz₀, connectedComponentIn_side]
        exact side_mem_sideBall l b' z'
      by_cases hbd : b = down i
      · subst hbd
        exact ⟨l, b', hne, fun z z' => by rw [connectedComponentIn_side]; exact hl z'⟩
      obtain rfl : b = !down i := by revert hbd; cases b <;> cases down i <;> simp
      have hli : l ≠ i := by
        rintro rfl
        have hb' : b' = !down l := by
          revert hne; cases b' <;> cases down l <;> simp
        subst hb'
        exact hsep l l (connectedComponentIn_eq (hl 0))
      refine ⟨l, !down l, fun q => hli (congrArg Prod.fst q), fun z z' => ?_⟩
      rw [connectedComponentIn_side, hone i l]
      exact side_mem_sideBall l _ z'

end FurtherTheory

end
