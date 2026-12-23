/-
The differential of the strands algebra is a derivation of square zero.
-/
import Canon.BorderedFloer.StrandsAlgebra

/-!
# The differential of the strands algebra

## Main results

* `BorderedFloer.StrandsAlgebra.differential_differential`: the differential squares to zero.
* `BorderedFloer.StrandsAlgebra.differential_mul`: the Leibniz rule.
-/

namespace BorderedFloer

open Finset

namespace Strand

variable {n : ℕ}

/-- The two orders of a pair of strands through the middle points. -/
def pushPair (f : Strand n) (σ : Fin n × Fin n) : Fin n × Fin n :=
  sortPair ((f.1 σ.1).getD σ.1) ((f.1 σ.2).getD σ.2)

theorem exists_pullPair {f g : Strand n} (h : f.target = g.source) {τ : Fin n × Fin n}
    (hτ : τ ∈ inversions g.value) :
    ∃ σ : Fin n × Fin n, σ.1 < σ.2 ∧ (f.1 σ.1).isSome ∧ (f.1 σ.2).isSome ∧ f.pushPair σ = τ := by
  obtain ⟨hlt, h0, hgt⟩ := mem_inversions.1 hτ
  have hmem : ∀ m, 0 < g.value m → ∃ i, f.1 i = some m := fun m hm => by
    refine mem_target.1 (h ▸ mem_source.2 ?_)
    rcases e : g.1 m with _ | j
    · simp [value, e] at hm
    · exact ⟨j, rfl⟩
  obtain ⟨a, ha⟩ := hmem τ.1 (h0.trans hgt)
  obtain ⟨b, hb⟩ := hmem τ.2 h0
  have hab : a ≠ b := fun e => hlt.ne (Option.some.inj (ha.symm.trans (e ▸ hb)))
  rcases lt_or_gt_of_ne hab with hab | hab
  · exact ⟨(a, b), hab, by simp [ha], by simp [hb], by simp [pushPair, ha, hb, sortPair, hlt]⟩
  · exact ⟨(b, a), hab, by simp [hb], by simp [ha],
      by simp [pushPair, ha, hb, sortPair, hlt.not_gt]⟩

theorem pushPair_injective {f : Strand n} {σ σ' : Fin n × Fin n} (h : σ.1 < σ.2) (h' : σ'.1 < σ'.2)
    (h₁ : (f.1 σ.1).isSome) (h₂ : (f.1 σ.2).isSome) (h₁' : (f.1 σ'.1).isSome)
    (h₂' : (f.1 σ'.2).isSome) (e : f.pushPair σ = f.pushPair σ') : σ = σ' := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h₁
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h₂
  obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 h₁'
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 h₂'
  simp only [pushPair, ha, hb, ha', hb', Option.getD_some, sortPair] at e
  have key : (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
    split_ifs at e <;> simp only [Prod.ext_iff] at e <;> grind
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Prod.ext (f.inj ha ha') (f.inj hb hb')
  · have := f.inj ha hb'
    have := f.inj hb ha'
    omega

theorem comp_swap {f g : Strand n} {σ : Fin n × Fin n} {a b : Fin n} (ha : f.1 σ.1 = some a)
    (hb : f.1 σ.2 = some b) (m : Fin n) :
    ((f.1 m).bind fun x => g.1 (Equiv.swap (f.pushPair σ).1 (f.pushPair σ).2 x)) =
      (f.comp g).1 (Equiv.swap σ.1 σ.2 m) := by
  have hs : Equiv.swap (f.pushPair σ).1 (f.pushPair σ).2 = Equiv.swap a b := by
    simp only [pushPair, ha, hb, Option.getD_some, sortPair]
    split_ifs
    · rfl
    · exact Equiv.swap_comm b a
  rw [hs, comp_apply]
  rcases hm : f.1 m with _ | x
  · have h1 : m ≠ σ.1 := fun e => by rw [e, ha] at hm; cases hm
    have h2 : m ≠ σ.2 := fun e => by rw [e, hb] at hm; cases hm
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hm]
    rfl
  · by_cases h1 : m = σ.1
    · subst h1
      obtain rfl : a = x := Option.some.inj (ha.symm.trans hm)
      simp [hb]
    · by_cases h2 : m = σ.2
      · subst h2
        obtain rfl : b = x := Option.some.inj (hb.symm.trans hm)
        simp [ha]
      · have e1 : x ≠ a := fun e => h1 (f.inj hm (e ▸ ha))
        have e2 : x ≠ b := fun e => h2 (f.inj hm (e ▸ hb))
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hm, Option.bind_some, Option.bind_some,
          Equiv.swap_apply_of_ne_of_ne e1 e2]

end Strand

namespace StrandsAlgebra

open Strand

variable {n : ℕ}

theorem sum_ite_val_eq (r : Fin n → Option (Fin n)) (p : Strand n) (hp : p.1 = r)
    (F : Strand n → ZMod 2) : (∑ q : Strand n, if r = q.1 then F q else 0) = F p := by
  rw [Finset.sum_eq_single p]
  · rw [if_pos hp.symm]
  · intro q _ hq
    exact if_neg fun e => hq (Subtype.ext (e.symm.trans hp.symm))
  · simp

theorem differential_differential (a : StrandsAlgebra n) :
    differential (differential a) = 0 := by
  ext h
  rw [zero_apply, differential_apply]
  calc _ = ∑ f : Strand n, ∑ x ∈ descents f.value,
        (if swapValues (swapValues f.value x.1) x.2 = h.value then a f else 0) := ?_
    _ = 0 := Finset.sum_eq_zero fun f _ =>
        sum_inversions_twice f.value_injOn (fun v => if v = h.value then a f else 0)
  calc _ = ∑ f : Strand n, ∑ σ ∈ inversions f.value, ∑ p : Strand n,
        if (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = p.1 then
          (if p.inv + 1 = f.inv then ∑ τ ∈ inversions p.value,
            if (fun m => p.1 (Equiv.swap τ.1 τ.2 m)) = h.1 ∧ h.inv + 1 = p.inv then a f else 0
          else 0) else 0 := by
        calc _ = ∑ p : Strand n, ∑ τ ∈ inversions p.value, ∑ f : Strand n,
              ∑ σ ∈ inversions f.value,
                if (fun m => p.1 (Equiv.swap τ.1 τ.2 m)) = h.1 ∧ h.inv + 1 = p.inv then
                  (if (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = p.1 ∧ p.inv + 1 = f.inv then a f
                  else 0) else 0 := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun τ _ => ?_
              rw [differential_apply]
              split_ifs <;> simp
          _ = ∑ p : Strand n, ∑ f : Strand n, ∑ σ ∈ inversions f.value,
              ∑ τ ∈ inversions p.value,
                if (fun m => p.1 (Equiv.swap τ.1 τ.2 m)) = h.1 ∧ h.inv + 1 = p.inv then
                  (if (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = p.1 ∧ p.inv + 1 = f.inv then a f
                  else 0) else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun f _ => Finset.sum_comm
          _ = _ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ => ?_
              by_cases e1 : (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = p.1
              · by_cases e2 : p.inv + 1 = f.inv <;> simp [e1, e2]
              · simp [e1]
    _ = ∑ f : Strand n, ∑ σ ∈ inversions f.value, ∑ τ ∈ inversions (swapValues f.value σ),
        if (inversions (swapValues f.value σ)).card + 1 = f.inv ∧
            (inversions (swapValues (swapValues f.value σ) τ)).card + 1 =
              (inversions (swapValues f.value σ)).card ∧
            swapValues (swapValues f.value σ) τ = h.value then a f else 0 := by
        refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ hσ => ?_
        rw [sum_ite_val_eq (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) (f.smooth σ hσ) rfl]
        have hinv : (f.smooth σ hσ).inv = (inversions (swapValues f.value σ)).card := rfl
        by_cases e : (f.smooth σ hσ).inv + 1 = f.inv
        · rw [if_pos e]
          rw [hinv] at e
          simp only [value_smooth hσ, inv] at e ⊢
          refine Finset.sum_congr rfl fun τ hτ => ?_
          refine if_congr ?_ rfl rfl
          have hτ' : τ ∈ inversions (f.smooth σ hσ).value := hτ
          have hv : (fun m => (f.smooth σ hσ).1 (Equiv.swap τ.1 τ.2 m)) = h.1 ↔
              swapValues (swapValues f.value σ) τ = h.value := by
            refine ⟨fun e' => ?_, fun e' => congrArg Subtype.val
              (value_injective (a₁ := (f.smooth σ hσ).smooth τ hτ') e')⟩
            exact congrArg Strand.value (Subtype.ext e' : (f.smooth σ hσ).smooth τ hτ' = h)
          rw [hv]
          constructor
          · rintro ⟨e', e''⟩
            exact ⟨e, e' ▸ e'', e'⟩
          · rintro ⟨-, e'', e'⟩
            exact ⟨e', e' ▸ e''⟩
        · rw [if_neg e]
          rw [hinv] at e
          exact (Finset.sum_eq_zero fun τ _ => by simp [inv] at e ⊢; simp [e]).symm
    _ = _ := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_sigma']
        simp only [← Finset.sum_filter]
        refine Finset.sum_nbij' (fun x => (x.1, x.2)) (fun x => ⟨x.1, x.2⟩) ?_ ?_ ?_ ?_ ?_ <;>
          simp [descents, inv] <;> grind

private theorem leibniz_count {c : ZMod 2} {F G H N F' G' : ℕ} {p q r : Prop} [Decidable p]
    [Decidable q] [Decidable r] (hxor : p ↔ (q ↔ ¬r)) (l1 : q → F' < F) (l2 : r → G' < G)
    (l3 : p → H < N) (l5 : q → H ≤ F' + G) (l6 : r → H ≤ F + G')
    (l7 : N ≤ F + G) :
    (if p ∧ N = F + G ∧ H + 1 = N then c else 0) =
      (if q ∧ F' + 1 = F ∧ H = F' + G then c else 0) +
        if r ∧ G' + 1 = G ∧ H = F + G' then c else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;>
    simp only [hp, hq, hr, iff_self, iff_true, iff_false, not_true,
      not_false_eq_true, true_implies, true_and, false_and, if_false] at * <;>
    (try split_ifs) <;> first
      | rfl
      | (exfalso; omega)
      | simp [CharTwo.add_self_eq_zero]

theorem differential_mul (a b : StrandsAlgebra n) :
    differential (a * b) = differential a * b + a * differential b := by
  ext h
  let P : Strand n → Finset (Fin n × Fin n) := fun f =>
    univ.filter fun σ => σ.1 < σ.2 ∧ (f.1 σ.1).isSome ∧ (f.1 σ.2).isSome
  let D : Strand n → Strand n → Fin n × Fin n → Prop := fun f g σ =>
    σ ∈ inversions (f.comp g).value ∧ (f.comp g).inv = f.inv + g.inv ∧
      h.inv + 1 = (f.comp g).inv
  let A : Strand n → Strand n → Fin n × Fin n → Prop := fun f g σ =>
    σ ∈ inversions f.value ∧ (inversions (swapValues f.value σ)).card + 1 = f.inv ∧
      h.inv = (inversions (swapValues f.value σ)).card + g.inv
  let B : Strand n → Strand n → Fin n × Fin n → Prop := fun f g σ =>
    f.pushPair σ ∈ inversions g.value ∧
      (inversions (swapValues g.value (f.pushPair σ))).card + 1 = g.inv ∧
      h.inv = f.inv + (inversions (swapValues g.value (f.pushPair σ))).card
  let E : Strand n → Strand n → Fin n × Fin n → Prop := fun f g σ =>
    f.target = g.source ∧ (fun m => (f.comp g).1 (Equiv.swap σ.1 σ.2 m)) = h.1
  classical
  have hD : differential (a * b) h = ∑ f, ∑ g, ∑ σ ∈ P f,
      if E f g σ ∧ D f g σ then a f * b g else 0 := by
    rw [differential_apply]
    calc _ = ∑ f : Strand n, ∑ g : Strand n, ∑ p : Strand n, if f.comp g = p then
          (if Composable f g then ∑ σ ∈ inversions p.value,
            if (fun m => p.1 (Equiv.swap σ.1 σ.2 m)) = h.1 ∧ h.inv + 1 = p.inv
            then a f * b g else 0 else 0) else 0 := by
          rw [Finset.sum_comm (γ := Strand n) (s := univ) (t := univ) (f := fun f g => _)]
          rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [mul_apply]
          calc _ = ∑ σ ∈ inversions p.value, ∑ f, ∑ g,
                if (fun m => p.1 (Equiv.swap σ.1 σ.2 m)) = h.1 ∧ h.inv + 1 = p.inv then
                  (if Composable f g ∧ f.comp g = p then a f * b g else 0) else 0 :=
              Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
            _ = _ := by
              rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ)]
              refine Finset.sum_congr rfl fun g _ => ?_
              refine Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun f _ => ?_)
              by_cases e1 : g.comp f = p
              · by_cases e2 : Composable g f <;> simp [e1, e2]
              · simp [e1]
      _ = _ := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          split_ifs with hc
          · refine Finset.sum_congr (Finset.ext fun σ => ?_) fun _ _ => rfl
            simp only [P, E, D, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hs, e, e'⟩
              obtain ⟨hlt, h0, hgt⟩ := mem_inversions.1 hs
              refine ⟨⟨hlt, ?_, ?_⟩, ⟨hc.1, e⟩, hs, hc.2, e'⟩ <;>
                simp only [value, comp_apply] at h0 hgt
              · rcases e1 : f.1 σ.1 with _ | x <;> simp_all
              · rcases e1 : f.1 σ.2 with _ | x <;> simp_all
            · rintro ⟨-, ⟨-, e⟩, hs, -, e'⟩
              exact ⟨hs, e, e'⟩
          · exact (Finset.sum_eq_zero fun σ hσ =>
              absurd (⟨(Finset.mem_filter.1 hσ).2.1.1, (Finset.mem_filter.1 hσ).2.2.2.1⟩) hc).symm
  have hA : (differential a * b) h = ∑ f, ∑ g, ∑ σ ∈ P f,
      if E f g σ ∧ A f g σ then a f * b g else 0 := by
    rw [mul_apply]
    calc _ = ∑ f : Strand n, ∑ g : Strand n, ∑ σ ∈ inversions f.value, ∑ q : Strand n,
          if (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = q.1 then
            (if q.inv + 1 = f.inv ∧ Composable q g ∧ q.comp g = h then a f * b g else 0)
            else 0 := by
          calc _ = ∑ q : Strand n, ∑ g : Strand n, ∑ f : Strand n, ∑ σ ∈ inversions f.value,
                if (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = q.1 then
                  (if q.inv + 1 = f.inv ∧ Composable q g ∧ q.comp g = h then a f * b g else 0)
                  else 0 := by
                refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g _ => ?_
                rw [differential_apply, Finset.sum_mul]
                split_ifs with hc
                · refine Finset.sum_congr rfl fun f _ => ?_
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun σ _ => by simp [hc, ite_mul, ite_and]
                · exact (Finset.sum_eq_zero fun f _ =>
                    Finset.sum_eq_zero fun σ _ => by simp [hc]).symm
            _ = _ := by
                rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
                refine Finset.sum_congr rfl fun f _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun g _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
          calc _ = ∑ σ ∈ inversions f.value, if E f g σ ∧ A f g σ then a f * b g else 0 :=
              Finset.sum_congr rfl fun σ hσ => by
                rw [sum_ite_val_eq (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) (f.smooth σ hσ) rfl]
                refine if_congr ?_ rfl rfl
                have ht : (f.smooth σ hσ).target = f.target := by
                  ext j
                  simp only [mem_target]
                  exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩,
                    fun ⟨i, hi⟩ => ⟨Equiv.swap σ.1 σ.2 i, by simpa [smooth] using hi⟩⟩
                simp only [Composable, E, A, ht, inv, value_smooth hσ, hσ, true_and]
                constructor
                · rintro ⟨e1, ⟨e2, e3⟩, e4⟩
                  exact ⟨⟨e2, congrArg Subtype.val e4⟩, e1, by rw [← e4]; exact e3⟩
                · rintro ⟨⟨e2, e4⟩, e1, e3⟩
                  have e4' : (f.smooth σ hσ).comp g = h := Subtype.ext e4
                  exact ⟨e1, ⟨e2, by rw [e4']; exact e3⟩, e4'⟩
            _ = _ := by
              rw [← Finset.sum_filter, ← Finset.sum_filter]
              refine Finset.sum_congr (Finset.ext fun σ => ?_) fun _ _ => rfl
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun ⟨hs, e⟩ => ⟨?_, e⟩, fun ⟨_, e⟩ => ⟨e.2.1, e⟩⟩
              obtain ⟨hlt, h0, hgt⟩ := mem_inversions.1 hs
              refine ⟨hlt, ?_, ?_⟩ <;> simp only [value] at h0 hgt
              · rcases e1 : f.1 σ.1 with _ | x <;> simp_all
              · rcases e1 : f.1 σ.2 with _ | x <;> simp_all
  have hB : (a * differential b) h = ∑ f, ∑ g, ∑ σ ∈ P f,
      if E f g σ ∧ B f g σ then a f * b g else 0 := by
    rw [mul_apply]
    calc _ = ∑ f : Strand n, ∑ g : Strand n, ∑ τ ∈ inversions g.value, ∑ q : Strand n,
          if (fun m => g.1 (Equiv.swap τ.1 τ.2 m)) = q.1 then
            (if q.inv + 1 = g.inv ∧ Composable f q ∧ f.comp q = h then a f * b g else 0)
            else 0 := by
          refine Finset.sum_congr rfl fun f _ => ?_
          calc _ = ∑ q : Strand n, ∑ g : Strand n, ∑ τ ∈ inversions g.value,
                if (fun m => g.1 (Equiv.swap τ.1 τ.2 m)) = q.1 then
                  (if q.inv + 1 = g.inv ∧ Composable f q ∧ f.comp q = h then a f * b g else 0)
                  else 0 := by
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [differential_apply, Finset.mul_sum]
                split_ifs with hc
                · refine Finset.sum_congr rfl fun g _ => ?_
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun τ _ => by simp [hc, mul_ite, ite_and]
                · exact (Finset.sum_eq_zero fun g _ =>
                    Finset.sum_eq_zero fun τ _ => by simp [hc]).symm
            _ = _ := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun g _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
          calc _ = ∑ τ ∈ inversions g.value,
                if f.target = g.source ∧
                    (fun m => (f.1 m).bind fun x => g.1 (Equiv.swap τ.1 τ.2 x)) = h.1 ∧
                    (inversions (swapValues g.value τ)).card + 1 = g.inv ∧
                    h.inv = f.inv + (inversions (swapValues g.value τ)).card
                then a f * b g else 0 :=
              Finset.sum_congr rfl fun τ hτ => by
                rw [sum_ite_val_eq (fun m => g.1 (Equiv.swap τ.1 τ.2 m)) (g.smooth τ hτ) rfl]
                refine if_congr ?_ rfl rfl
                have hs : (g.smooth τ hτ).source = g.source := by
                  ext j
                  obtain ⟨hlt, h0, hgt⟩ := mem_inversions.1 hτ
                  simp only [value] at h0 hgt
                  rw [mem_source, mem_source]
                  simp only [smooth, Equiv.swap_apply_def]
                  split_ifs with e1 e2
                  · subst e1
                    rcases u : g.1 τ.1 with _ | x <;> rcases w : g.1 τ.2 with _ | y <;> simp_all
                  · subst e2
                    rcases u : g.1 τ.1 with _ | x <;> rcases w : g.1 τ.2 with _ | y <;> simp_all
                  · rfl
                simp only [Composable, hs, inv, value_smooth hτ]
                constructor
                · rintro ⟨e1, ⟨e2, e3⟩, e4⟩
                  exact ⟨e2, congrArg Subtype.val e4, e1, by rw [← e4]; exact e3⟩
                · rintro ⟨e2, e4, e1, e3⟩
                  have e4' : f.comp (g.smooth τ hτ) = h := Subtype.ext e4
                  exact ⟨e1, ⟨e2, by rw [e4']; exact e3⟩, e4'⟩
            _ = _ := by
              rw [← Finset.sum_filter, ← Finset.sum_filter]
              refine Eq.symm (Finset.sum_nbij f.pushPair ?_ ?_ ?_ ?_)
              · intro σ hσ
                simp only [P, E, B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
                obtain ⟨⟨-, hs1, hs2⟩, ⟨e2, e4⟩, hτ, e1, e3⟩ := hσ
                obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs1
                obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs2
                exact ⟨hτ, e2, (funext (comp_swap hx hy)).trans e4, e1, e3⟩
              · intro σ hσ σ' hσ' e
                simp only [P, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
                  Set.mem_ofPred_eq] at hσ hσ'
                exact pushPair_injective hσ.1.1 hσ'.1.1 hσ.1.2.1 hσ.1.2.2 hσ'.1.2.1 hσ'.1.2.2 e
              · intro τ hτ
                simp only [P, E, B, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ,
                  true_and, Set.mem_ofPred_eq, Set.mem_image] at hτ ⊢
                obtain ⟨hτ, e2, e4, e1, e3⟩ := hτ
                obtain ⟨σ, hlt, hs1, hs2, rfl⟩ := exists_pullPair e2 hτ
                obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs1
                obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs2
                exact ⟨σ, ⟨⟨hlt, hs1, hs2⟩, ⟨e2, (funext (comp_swap hx hy)).symm.trans e4⟩,
                  hτ, e1, e3⟩, rfl⟩
              · exact fun σ _ => rfl
  rw [add_apply, hD, hA, hB]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun σ hσ => ?_
  by_cases hE : E f g σ
  · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨hlt, hs1, hs2⟩ := hσ
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs1
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs2
    obtain ⟨hts, hcomp⟩ := hE
    obtain ⟨x', hx'⟩ := mem_source.1 (hts ▸ mem_target.2 ⟨_, hx⟩)
    obtain ⟨y', hy'⟩ := mem_source.1 (hts ▸ mem_target.2 ⟨_, hy⟩)
    have hxy : x ≠ y := fun e => hlt.ne (f.inj hx (e ▸ hy))
    have hxy' : x' ≠ y' := fun e => hxy (g.inj hx' (e ▸ hy'))
    have hp1 : (f.comp g).1 σ.1 = some x' := by simp [comp_apply, hx, hx']
    have hp2 : (f.comp g).1 σ.2 = some y' := by simp [comp_apply, hy, hy']
    have iF : σ ∈ inversions f.value ↔ y < x := by
      simp [mem_inversions, value, hlt, hx, hy]
    have iP : σ ∈ inversions (f.comp g).value ↔ y' < x' := by
      simp [mem_inversions, value, hlt, hp1, hp2]
    have iG : f.pushPair σ ∈ inversions g.value ↔ (x < y ∧ y' < x' ∨ y < x ∧ x' < y') := by
      simp only [pushPair, hx, hy, Option.getD_some, mem_inversions, sortPair, value]
      split_ifs with e <;> simp [hx', hy'] <;> omega
    have hh : swapValues (f.comp g).value σ = h.value :=
      funext fun m => congrArg (Option.elim · 0 fun j : Fin n => (j : ℕ) + 1) (congrFun hcomp m)
    have l1 : σ ∈ inversions f.value →
        (inversions (swapValues f.value σ)).card < f.inv := card_inversions_swap_lt
    have l2 : f.pushPair σ ∈ inversions g.value →
        (inversions (swapValues g.value (f.pushPair σ))).card < g.inv := card_inversions_swap_lt
    have l3 : σ ∈ inversions (f.comp g).value → h.inv < (f.comp g).inv := fun hs => by
      have := card_inversions_swap_lt hs
      rwa [hh] at this
    have l5 : σ ∈ inversions f.value → h.inv ≤ (inversions (swapValues f.value σ)).card + g.inv :=
      fun hs => by
      have := inv_comp_le (f.smooth σ hs) g
      rw [show (f.smooth σ hs).comp g = h from Subtype.ext hcomp] at this
      exact this
    have l6 : f.pushPair σ ∈ inversions g.value →
        h.inv ≤ f.inv + (inversions (swapValues g.value (f.pushPair σ))).card := fun hs => by
      have := inv_comp_le f (g.smooth _ hs)
      rw [show f.comp (g.smooth _ hs) = h from
        Subtype.ext ((funext (comp_swap hx hy)).trans hcomp)] at this
      exact this
    have l7 := inv_comp_le f g
    have hEE : E f g σ := ⟨hts, hcomp⟩
    simp only [hEE, true_and, D, A, B]
    rw [iP] at l3
    rw [iF] at l1 l5
    rw [iG] at l2 l6
    simp only [iP, iF, iG]
    exact leibniz_count (by omega) l1 l2 l3 l5 l6 l7
  · simp [hE]

end StrandsAlgebra

end BorderedFloer
