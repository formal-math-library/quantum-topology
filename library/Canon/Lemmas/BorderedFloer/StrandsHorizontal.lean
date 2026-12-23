/-
Exchanging one horizontal strand for another.
-/
import Canon.BorderedFloer.StrandsAlgebra

/-!
# Horizontal strands

A horizontal strand at `q` crosses exactly the strands that start below `q` and end above it.  This
file gives the effect of exchanging it for a horizontal strand at a free point `q'` on the number
of inversions, on composites and on smoothings.

## Main results

* `BorderedFloer.Strand.inv_exchange`: the effect on inversions.
* `BorderedFloer.Strand.exchange_comp`: compatibility with composition.
* `BorderedFloer.Strand.exchange_smooth`: compatibility with smoothing.
-/

namespace BorderedFloer

namespace Strand

open Finset

variable {n : ℕ}

/-- The diagram without the strand that starts at `q`. -/
def erase (f : Strand n) (q : Fin n) : Strand n :=
  ⟨fun m => if m = q then none else f.1 m, fun i j h => by
    dsimp only at h
    split_ifs at h
    exact f.le h, fun i i' j h h' => by
    dsimp only at h h'
    split_ifs at h h'
    exact f.inj h h'⟩

/-- The values after erasing a strand. -/
theorem erase_apply (f : Strand n) (q m : Fin n) :
    (f.erase q).1 m = if m = q then none else f.1 m :=
  rfl

/-- The diagram with the strand at `q` replaced by a horizontal one at `q'`. -/
def exchange (f : Strand n) (q q' : Fin n) : Strand n :=
  ⟨fun m => if m = q' then some q'
      else if m = q ∨ f.1 m = some q' then none else f.1 m, fun i j h => by
    dsimp only at h
    split_ifs at h
    · cases h; omega
    · exact f.le h, fun i i' j h h' => by
    dsimp only at h h'
    split_ifs at h h' with e1 e2 e3 e4 <;> simp_all
    exact f.inj h h'⟩

/-- The values after an exchange. -/
theorem exchange_apply (f : Strand n) (q q' m : Fin n) :
    (f.exchange q q').1 m =
      if m = q' then some q' else if m = q ∨ f.1 m = some q' then none else f.1 m :=
  rfl

/-- The strands that a horizontal strand at `p` crosses. -/
def crossing (f : Strand n) (p : Fin n) : ℕ :=
  (univ.filter fun a => a < p ∧ (p : ℕ) + 1 < f.value a).card

/-- A horizontal strand adds one inversion for each strand crossing it. -/
theorem inv_eq_erase_add (f : Strand n) {q : Fin n} (hq : f.1 q = some q) :
    f.inv = (f.erase q).inv + (f.erase q).crossing q := by
  rw [inv, ← Finset.card_filter_add_card_filter_not (fun p => p.2 ≠ q)]
  refine congrArg₂ (· + ·) (congrArg Finset.card (Finset.ext fun p => ?_))
    (Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_)
  · obtain ⟨a, b⟩ := p
    simp only [Finset.mem_filter, mem_inversions, value, erase_apply]
    by_cases hb : b = q
    · simp [hb]
    · by_cases ha : a = q
      · subst ha
        rcases e : f.1 b with _ | y
        · simp [hb]
        · have := f.le e
          simp [hb, hq]
          omega
      · simp [ha, hb]
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, mem_inversions, not_not, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨⟨hlt, -, hgt⟩, rfl⟩ := hp
    refine ⟨hlt, ?_⟩
    simp [value, erase_apply, hlt.ne, hq] at hgt ⊢
    exact hgt
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' h
    simp only [Finset.mem_filter, not_not] at hp hp'
    simp_all
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨hlt, hgt⟩ := ha
    simp only [value, erase_apply, hlt.ne, if_false] at hgt
    refine ⟨(a, q), Finset.mem_filter.2 ⟨mem_inversions.2 ⟨hlt, ?_, ?_⟩, by simp⟩, rfl⟩ <;>
      simp [value, hq]
    simpa [value] using hgt

/-- Crossings of a free level add under composition. -/
theorem crossing_comp (f g : Strand n) (h : f.target = g.source) {p : Fin n}
    (hp : p ∉ f.target) : (f.comp g).crossing p = f.crossing p + g.crossing p := by
  rw [crossing, ← Finset.card_filter_add_card_filter_not (fun a => (p : ℕ) + 1 < f.value a)]
  refine congrArg₂ (· + ·) (congrArg Finset.card (Finset.ext fun a => ?_))
    (Finset.card_bij (fun a _ => (f.1 a).getD a) ?_ ?_ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1, ?_⟩, e.2⟩⟩
    rcases hb : f.1 a with _ | b
    · simp [value, hb] at e
    · obtain ⟨c, hc⟩ := mem_source.1 (h ▸ mem_target.2 ⟨a, hb⟩)
      have hle := g.le hc
      simp [value, comp_apply, hb, hc] at e ⊢
      omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases hb : f.1 a with _ | b
    · simp [value, comp_apply, hb] at ha
    · have hne : b ≠ p := fun e => hp (mem_target.2 ⟨a, e ▸ hb⟩)
      simp [value, comp_apply, hb] at ha ⊢
      omega
  · intro a ha a' ha' e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
    rcases hb : f.1 a with _ | b
    · simp [value, comp_apply, hb] at ha
    rcases hb' : f.1 a' with _ | b'
    · simp [value, comp_apply, hb'] at ha'
    simp [hb, hb'] at e
    exact f.inj hb (e ▸ hb')
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨hlt, hgt⟩ := hb
    rcases hc : g.1 b with _ | c
    · simp [value, hc] at hgt
    obtain ⟨a, ha⟩ := mem_target.1 (h ▸ mem_source.2 ⟨c, hc⟩)
    have hle := f.le ha
    refine ⟨a, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ a, ?_⟩, ?_⟩,
      by simp [ha]⟩ <;> simp [value, comp_apply, ha, hc] at hgt ⊢ <;> omega

/-- The ends and the inverse of an exchange of a horizontal strand. -/
theorem exchange_spec {f : Strand n} {q q' : Fin n} (hq : f.1 q = some q)
    (hs : q' ∉ f.source) (ht : q' ∉ f.target) :
    (f.exchange q q').1 q' = some q' ∧ (f.exchange q q').erase q' = f.erase q ∧
      (f.exchange q q').exchange q' q = f ∧
      (f.exchange q q').source = insert q' (f.source.erase q) ∧
      (f.exchange q q').target = insert q' (f.target.erase q) := by
  have hne : q' ≠ q := fun e => hs (e ▸ mem_source.2 ⟨q, hq⟩)
  have hs' : f.1 q' = none := Option.eq_none_iff_forall_not_mem.2 fun j hj =>
    hs (mem_source.2 ⟨j, hj⟩)
  have ht' : ∀ m, f.1 m ≠ some q' := fun m e => ht (mem_target.2 ⟨m, e⟩)
  have hinj : ∀ m, f.1 m = some q → m = q := fun m e => f.inj e hq
  refine ⟨by simp [exchange_apply], ?_, ?_, ?_, ?_⟩
  · ext m : 1
    simp only [erase_apply, exchange_apply]
    grind
  · ext m : 1
    simp only [exchange_apply]
    grind
  · ext m
    simp only [mem_source, Finset.mem_insert, Finset.mem_erase, exchange_apply]
    grind
  · ext m
    simp only [mem_target, Finset.mem_insert, Finset.mem_erase, exchange_apply]
    refine ⟨fun ⟨i, hi⟩ => ?_, ?_⟩
    · split_ifs at hi with e1 e2
      · simp_all
      · refine Or.inr ⟨fun e => ?_, i, hi⟩
        exact e2 (Or.inl (hinj i (e ▸ hi)))
    · rintro (rfl | ⟨hm, i, hi⟩)
      · exact ⟨_, if_pos rfl⟩
      · exact ⟨i, by grind⟩

/-- An exchange changes the number of inversions by the difference of the crossings. -/
theorem inv_exchange {f : Strand n} {q q' : Fin n} (hq : f.1 q = some q) (hs : q' ∉ f.source)
    (ht : q' ∉ f.target) :
    (f.exchange q q').inv + (f.erase q).crossing q = f.inv + (f.erase q).crossing q' := by
  obtain ⟨h1, h2, -⟩ := exchange_spec hq hs ht
  rw [inv_eq_erase_add _ h1, inv_eq_erase_add f hq, h2]
  omega

/-- The ends after erasing a horizontal strand. -/
theorem erase_target {f : Strand n} {q : Fin n} (hq : f.1 q = some q) :
    (f.erase q).target = f.target.erase q ∧ (f.erase q).source = f.source.erase q := by
  constructor
  · ext m
    simp only [mem_target, Finset.mem_erase, erase_apply]
    refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨hm, i, hi⟩ => ⟨i, ?_⟩⟩
    · split_ifs at hi with e
      exact ⟨fun e' => e (f.inj (e' ▸ hi) hq), i, hi⟩
    · rw [if_neg fun e => hm ?_]
      · exact hi
      · rw [e, hq] at hi; exact (Option.some.inj hi).symm
  · ext m
    simp only [mem_source, Finset.mem_erase, erase_apply]
    grind

/-- An exchange in both factors gives the exchange in the composite and keeps it nonzero. -/
theorem exchange_comp {f g : Strand n} {q q' : Fin n} (hf : f.1 q = some q) (hg : g.1 q = some q)
    (h : f.target = g.source) (hs : q' ∉ f.source) (hm : q' ∉ f.target) (ht : q' ∉ g.target) :
    (f.exchange q q').comp (g.exchange q q') = (f.comp g).exchange q q' ∧
      (Composable f g → Composable (f.exchange q q') (g.exchange q q')) := by
  have hgs : q' ∉ g.source := h ▸ hm
  obtain ⟨-, -, -, -, hft⟩ := exchange_spec hf hs hm
  obtain ⟨-, -, -, hgs', -⟩ := exchange_spec hg hgs ht
  have hts : (f.exchange q q').target = (g.exchange q q').source := by rw [hft, hgs', h]
  have hcomp : (f.comp g).1 q = some q := by simp [comp_apply, hf, hg]
  have hcs : q' ∉ (f.comp g).source := by rwa [(target_comp h).2]
  have hct : q' ∉ (f.comp g).target := by rwa [(target_comp h).1]
  have hnone : g.1 q' = none := Option.eq_none_iff_forall_not_mem.2 fun j hj =>
    hgs (mem_source.2 ⟨j, hj⟩)
  have heq : (f.exchange q q').comp (g.exchange q q') = (f.comp g).exchange q q' := by
    ext m : 1
    by_cases e1 : m = q'
    · simp [comp_apply, exchange_apply, e1]
    · by_cases e2 : m = q
      · subst e2
        simp [comp_apply, exchange_apply, e1]
      · rcases e : f.1 m with _ | b
        · simp [comp_apply, exchange_apply, e1, e2, e]
        · have hb1 : b ≠ q' := fun e' => hm (mem_target.2 ⟨m, e' ▸ e⟩)
          have hb2 : b ≠ q := fun e' => e2 (f.inj (e' ▸ e) hf)
          have hb3 : g.1 b ≠ some q' := fun e' => ht (mem_target.2 ⟨b, e'⟩)
          simp [comp_apply, exchange_apply, e1, e2, e, hb1, hb2, hb3]
  refine ⟨heq, fun hc => ⟨hts, ?_⟩⟩
  have ee : (f.comp g).erase q = (f.erase q).comp (g.erase q) := by
    ext m : 1
    simp only [erase_apply, comp_apply]
    by_cases e2 : m = q
    · simp [e2]
    · rcases e : f.1 m with _ | b
      · simp [e2]
      · have hb2 : b ≠ q := fun e' => e2 (f.inj (e' ▸ e) hf)
        simp [e2, erase_apply, hb2]
  have hts0 : (f.erase q).target = (g.erase q).source := by
    rw [(erase_target hf).1, (erase_target hg).2, h]
  have c1 := crossing_comp (f.erase q) (g.erase q) hts0 (p := q) (by simp [(erase_target hf).1])
  have c2 := crossing_comp (f.erase q) (g.erase q) hts0 (p := q')
    (by simp [(erase_target hf).1, hm])
  have i1 := inv_exchange hf hs hm
  have i2 := inv_exchange hg hgs ht
  have i3 := inv_exchange hcomp hcs hct
  rw [ee, c1, c2] at i3
  rw [heq]
  have := hc.2
  omega

/-- Undoing an inversion does not change the crossings of a free level. -/
theorem crossing_smooth (f : Strand n) {σ : Fin n × Fin n} (hσ : σ ∈ inversions f.value)
    {p : Fin n} (hp' : p ∉ f.target) :
    (f.smooth σ hσ).crossing p = f.crossing p := by
  obtain ⟨hlt, h0, hgt⟩ := mem_inversions.1 hσ
  rcases h₁ : f.1 σ.1 with _ | a
  · simp [value, h₁] at hgt
  rcases h₂ : f.1 σ.2 with _ | b
  · simp [value, h₂] at h0
  have ha : a ≠ p := fun e => hp' (mem_target.2 ⟨_, e ▸ h₁⟩)
  have hb : b ≠ p := fun e => hp' (mem_target.2 ⟨_, e ▸ h₂⟩)
  have := f.le h₂
  simp only [crossing, Finset.card_filter]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ.1),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ σ.1),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hlt.ne', Finset.mem_univ σ.2⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hlt.ne', Finset.mem_univ σ.2⟩),
    ← add_assoc, ← add_assoc]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun m hm => ?_)
  · simp [value, smooth, h₁, h₂] at hgt ⊢
    split_ifs <;> omega
  · simp only [Finset.mem_erase] at hm
    simp [value, smooth, Equiv.swap_apply_of_ne_of_ne hm.2.1 hm.1]
    rfl

/-- A point that is horizontal after undoing an inversion is neither end of it. -/
theorem ne_of_isInversion {f : Strand n} {q : Fin n} {σ : Fin n × Fin n}
    (hσ : σ ∈ inversions f.value) (hfix : f.1 (Equiv.swap σ.1 σ.2 q) = some q) :
    σ.1 ≠ q ∧ σ.2 ≠ q := by
  obtain ⟨hlt, h0, hgt⟩ := mem_inversions.1 hσ
  constructor <;> rintro rfl <;> simp [value] at hfix hgt h0
  · have := f.le hfix
    omega
  · rcases h : f.1 σ.2 with _ | b
    · simp [h] at h0
    · have := f.le h
      simp [hfix, h] at hgt
      omega

/-- An exchange commutes with undoing an inversion. -/
theorem exchange_smooth {f : Strand n} {q q' : Fin n} {σ : Fin n × Fin n}
    (hσ : σ ∈ inversions f.value) (hq : f.1 q = some q) (hne : σ.1 ≠ q ∧ σ.2 ≠ q)
    (hs : q' ∉ f.source) (ht : q' ∉ f.target) :
    ∃ hσ' : σ ∈ inversions (f.exchange q q').value,
      (f.exchange q q').smooth σ hσ' = (f.smooth σ hσ).exchange q q' ∧
      ((f.smooth σ hσ).inv + 1 = f.inv →
        ((f.smooth σ hσ).exchange q q').inv + 1 = (f.exchange q q').inv) := by
  obtain ⟨hlt, h0, hgt⟩ := mem_inversions.1 hσ
  rcases h₁ : f.1 σ.1 with _ | a
  · simp [value, h₁] at hgt
  rcases h₂ : f.1 σ.2 with _ | b
  · simp [value, h₂] at h0
  have n1 : σ.1 ≠ q' := fun e => hs (mem_source.2 ⟨a, e ▸ h₁⟩)
  have n2 : σ.2 ≠ q' := fun e => hs (mem_source.2 ⟨b, e ▸ h₂⟩)
  have t1 : a ≠ q' := fun e => ht (mem_target.2 ⟨_, e ▸ h₁⟩)
  have t2 : b ≠ q' := fun e => ht (mem_target.2 ⟨_, e ▸ h₂⟩)
  have e1 : (f.exchange q q').1 σ.1 = some a := by simp [exchange_apply, n1, hne.1, h₁, t1]
  have e2 : (f.exchange q q').1 σ.2 = some b := by simp [exchange_apply, n2, hne.2, h₂, t2]
  have hσ' : σ ∈ inversions (f.exchange q q').value :=
    mem_inversions.2 ⟨hlt, by simp [value, e2], by simpa [value, e1, e2, h₁, h₂] using hgt⟩
  have hq0 : (f.smooth σ hσ).1 q = some q := by
    change f.1 (Equiv.swap σ.1 σ.2 q) = _
    rw [Equiv.swap_apply_of_ne_of_ne hne.1.symm hne.2.symm, hq]
  have hs0 : q' ∉ (f.smooth σ hσ).source := fun e => by
    obtain ⟨j, hj⟩ := mem_source.1 e
    change f.1 (Equiv.swap σ.1 σ.2 q') = _ at hj
    rw [Equiv.swap_apply_of_ne_of_ne n1.symm n2.symm] at hj
    exact hs (mem_source.2 ⟨j, hj⟩)
  have ht0 : q' ∉ (f.smooth σ hσ).target := fun e => by
    obtain ⟨j, hj⟩ := mem_target.1 e
    exact ht (mem_target.2 ⟨_, hj⟩)
  refine ⟨hσ', ?_, fun hd => ?_⟩
  · ext m : 1
    rw [exchange_apply]
    change (f.exchange q q').1 (Equiv.swap σ.1 σ.2 m) = if m = q' then some q'
      else if m = q ∨ f.1 (Equiv.swap σ.1 σ.2 m) = some q' then none
      else f.1 (Equiv.swap σ.1 σ.2 m)
    by_cases m1 : m = σ.1
    · subst m1; simp [e2, h₂, n1, hne.1, t2]
    · by_cases m2 : m = σ.2
      · subst m2; simp [e1, h₁, n2, hne.2, t1]
      · rw [Equiv.swap_apply_of_ne_of_ne m1 m2, exchange_apply]
  · have i1 := inv_exchange hq hs ht
    have i2 := inv_exchange hq0 hs0 ht0
    have hee : ∃ hσ0 : σ ∈ inversions (f.erase q).value,
        (f.smooth σ hσ).erase q = (f.erase q).smooth σ hσ0 := by
      refine ⟨mem_inversions.2 ⟨hlt, ?_, ?_⟩, ?_⟩
      · simpa [value, erase_apply, hne.2] using h0
      · simpa [value, erase_apply, hne.1, hne.2] using hgt
      · ext m : 1
        rw [erase_apply]
        change (if m = q then none else f.1 (Equiv.swap σ.1 σ.2 m)) =
          (f.erase q).1 (Equiv.swap σ.1 σ.2 m)
        by_cases m1 : m = σ.1
        · subst m1; simp [erase_apply, hne.1, hne.2]
        · by_cases m2 : m = σ.2
          · subst m2; simp [erase_apply, hne.1, hne.2]
          · rw [Equiv.swap_apply_of_ne_of_ne m1 m2, erase_apply]
    obtain ⟨hσ0, hee⟩ := hee
    rw [hee, crossing_smooth _ hσ0 (by simp [(erase_target hq).1]),
      crossing_smooth _ hσ0 (by simp [(erase_target hq).1, ht])] at i2
    omega

/-- An exchange keeps the moving strands. -/
theorem exchange_moving {f : Strand n} {q q' : Fin n} (hq : f.1 q = some q)
    (hs : q' ∉ f.source) (ht : q' ∉ f.target) : (f.exchange q q').moving = f.moving := by
  have hs' : f.1 q' = none := Option.eq_none_iff_forall_not_mem.2 fun j hj =>
    hs (mem_source.2 ⟨j, hj⟩)
  have ht' : ∀ m, f.1 m ≠ some q' := fun m e => ht (mem_target.2 ⟨m, e⟩)
  ext ⟨i, j⟩
  simp only [moving, Finset.mem_filter, Finset.mem_univ, true_and, exchange_apply]
  grind

/-- A horizontal strand of a composite is horizontal in both factors. -/
theorem horizontal_of_comp {f g : Strand n} {q : Fin n}
    (h : (f.comp g).1 q = some q) : f.1 q = some q ∧ g.1 q = some q := by
  obtain ⟨m, hm, hg⟩ := Option.bind_eq_some_iff.1 h
  obtain rfl : q = m := le_antisymm (f.le hm) (g.le hg)
  exact ⟨hm, hg⟩

/-- Undoing an inversion keeps the two ends. -/
theorem smooth_source_target (f : Strand n) {σ : Fin n × Fin n}
    (hσ : σ ∈ inversions f.value) :
    (f.smooth σ hσ).source = f.source ∧ (f.smooth σ hσ).target = f.target := by
  obtain ⟨-, h0, hgt⟩ := mem_inversions.1 hσ
  have h : (f.1 σ.1).isSome ∧ (f.1 σ.2).isSome := by
    rcases h₁ : f.1 σ.1 <;> rcases h₂ : f.1 σ.2 <;> simp_all [value]
  constructor
  · ext i
    rw [mem_source, mem_source, ← Option.isSome_iff_exists, ← Option.isSome_iff_exists]
    change (f.1 (Equiv.swap σ.1 σ.2 i)).isSome ↔ _
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp_all
  · ext j
    rw [mem_target, mem_target]
    change (∃ i, f.1 (Equiv.swap σ.1 σ.2 i) = some j) ↔ _
    exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩,
      fun ⟨i, hi⟩ => ⟨Equiv.swap σ.1 σ.2 i, by rwa [Equiv.swap_apply_self]⟩⟩

/-- No strand moves exactly when all are horizontal. -/
theorem moving_eq_empty (f : Strand n) : f.moving = ∅ ↔ f.IsHorizontal := by
  simp [Finset.eq_empty_iff_forall_notMem, moving, IsHorizontal]

end Strand

end BorderedFloer
