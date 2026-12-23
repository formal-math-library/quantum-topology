/-
The side of a chain at the arcs of a triangle that it does not contain.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.RimPotential

/-!
# Sides of a chain in a triangle

A function on the corners of a triangle which changes along each side by the number of points of a
chain there gives every other point a value: that of the lesser end of its side, changed by the
points of the chain before it.  As no arc of the chain crosses another arc, the two ends of an arc
outside the chain have the same value.

## Main results

* `LowDimensionalTopology.chainSide_partner_eq`: an arc outside a chain keeps the side.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern Finset

namespace LowDimensionalTopology

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}
  {c : Finset V → Finset V × ℤ → ZMod 2} {F : Finset V} {x : Finset V × ℤ}

/-- The arcs of a chain in a triangle separate a further point from the least corner as often as
the potential says. -/
theorem sum_before_eq (hc : c ∈ P.chains) (hF : F ∈ K.triangles) (f : V → ZMod 2)
    (hf : ∀ p ∈ F, ∀ q ∈ F, p < q → f q = f p + ∑ z ∈ P.pts with z.1 = {p, q}, c F z)
    (hx : x ∈ P.pts) (hxF : x.1 ⊆ F) (hcx : c F x = 0) (hne : F.Nonempty) {p q : V} (hpq : p < q)
    (he : x.1 = {p, q}) :
    ∑ a ∈ P.pts with a.1 ⊆ F, c F a * before F a x =
      (f p + ∑ z ∈ P.pts with z.1 = x.1 ∧ z.2 < x.2, c F z) + f (F.min' hne) := by
  classical
  set l := F.min' hne
  have hl : l ∈ F := F.min'_mem hne
  have hF3 : F.card = 3 := K.card_of_mem_triangles hF
  have h2 : ∀ {a : Finset V × ℤ}, a ∈ P.pts → a.1.card = 2 := fun ha => by
    obtain ⟨_, -, -, h⟩ := K.mem_edges.1 (P.mem_edges _ ha)
    exact h
  have hp : p ∈ F := hxF (he ▸ mem_insert_self _ _)
  let E : Finset V × ℤ → ZMod 2 := fun a =>
    before F a x + (if a.1 = x.1 ∧ a.2 < x.2 then 1 else 0) + if a.1 = {l, p} then 1 else 0
  -- the sides of a triangle
  have hside : ∀ {a : Finset V × ℤ}, a ∈ P.pts → a.1 ⊆ F → ∀ u ∈ F, ∀ v ∈ F, u < v → l ≠ u →
      (if a.1 = {l, v} then (1 : ZMod 2) else 0) =
        (if a.1 = {l, u} then 1 else 0) + (if a.1 = {u, v} then 1 else 0) + 1 := by
    intro a ha haF u hu v hv huv hlu
    have hlv : l ≠ v := fun e => hlu (le_antisymm (F.min'_le u hu) (e ▸ huv.le))
    have hFe : F = {l, u, v} := by
      refine (eq_of_subset_of_card_le (by simp [insert_subset_iff, hl, hu, hv]) ?_).symm
      rw [hF3, card_insert_of_notMem (by simp [hlu, hlv]), card_pair huv.ne]
    have d₁ : ({l, u} : Finset V) ≠ {l, v} := fun e => by
      have : u ∈ ({l, v} : Finset V) := e ▸ by simp
      simp [hlu.symm, huv.ne] at this
    have d₂ : ({l, u} : Finset V) ≠ {u, v} := fun e => by
      have : l ∈ ({u, v} : Finset V) := e ▸ by simp
      simp [hlu, hlv] at this
    have d₃ : ({u, v} : Finset V) ≠ {l, v} := fun e => by
      have : u ∈ ({l, v} : Finset V) := e ▸ by simp
      simp [hlu.symm, huv.ne] at this
    obtain ⟨r, t, hrt, hrte⟩ := card_eq_two.1 (h2 ha)
    rw [hFe, hrte] at haF
    simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at haF
    obtain ⟨hr, ht⟩ := haF
    have key : a.1 = {l, u} ∨ a.1 = {l, v} ∨ a.1 = {u, v} := by
      rw [hrte]
      rcases hr with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
        first | exact absurd rfl hrt | simp [pair_comm]
    rcases key with e | e | e <;> simp [e, d₁, d₂, d₃, d₁.symm, d₂.symm, d₃.symm] <;> decide
  -- a pair of the chain
  have hpair : ∀ a, a ∈ P.pts → a.1 ⊆ F → x ≠ a → x ≠ P.partner F a →
      E a + E (P.partner F a) = 0 := by
    intro a ha haF hxa hxa'
    have ha' := P.partner_mem F hF a ha haF
    have ha'F := P.partner_subset F hF a ha haF
    have h := before_add_before_eq hF3 haF (h2 ha) ha'F (h2 ha') hxF (h2 hx) hxa hxa'
      (fun u => (if a.1 = {l, u} then (1 : ZMod 2) else 0) +
        if (P.partner F a).1 = {l, u} then 1 else 0)
      ((if a.1 = {l, p} then (1 : ZMod 2) else 0) +
        (if (P.partner F a).1 = {l, p} then 1 else 0) +
        ((if a.1 = x.1 ∧ a.2 < x.2 then 1 else 0) +
          if (P.partner F a).1 = x.1 ∧ (P.partner F a).2 < x.2 then 1 else 0))
      (fun u hu v hv huv => by
        by_cases hlu : l = u
        · have hne : ∀ {b : Finset V × ℤ}, b ∈ P.pts → b.1 ≠ {l, u} := fun hb e => by
            have := h2 hb
            simp [e, hlu] at this
          simp [← hlu, show a.1 ≠ {l} by simpa [hlu] using hne ha,
            show (P.partner F a).1 ≠ {l} by simpa [hlu] using hne ha']
        · rw [hside ha haF u hu v hv huv hlu, hside ha' ha'F u hu v hv huv hlu]
          generalize (if a.1 = {l, u} then (1 : ZMod 2) else 0) = A
          generalize (if a.1 = {u, v} then (1 : ZMod 2) else 0) = B
          generalize (if (P.partner F a).1 = {l, u} then (1 : ZMod 2) else 0) = C
          generalize (if (P.partner F a).1 = {u, v} then (1 : ZMod 2) else 0) = D
          revert A B C D
          decide)
      (fun u hu v hv huv e => by
        obtain rfl : p = u := by
          have h₁ : p ∈ ({u, v} : Finset V) := e ▸ he ▸ mem_insert_self p _
          have h₂ : u ∈ ({p, q} : Finset V) := he ▸ e.symm ▸ mem_insert_self u _
          simp only [mem_insert, mem_singleton] at h₁ h₂
          rcases h₁ with h₁ | rfl
          · exact h₁
          · exact h₂.elim Eq.symm fun h => absurd (h ▸ hpq) huv.asymm
        rfl)
    have hzero : ∀ {b : Finset V × ℤ}, b ∈ P.pts → b.1 ≠ {l, l} := fun hb e => by
      simpa [e] using h2 hb
    rw [if_neg (hzero ha), if_neg (hzero ha'), add_zero, add_zero] at h
    show before F a x + _ + _ + (before F (P.partner F a) x + _ + _) = 0
    generalize before F a x = A, before F (P.partner F a) x = A' at h ⊢
    generalize (if a.1 = {l, p} then (1 : ZMod 2) else 0) = B,
      (if (P.partner F a).1 = {l, p} then (1 : ZMod 2) else 0) = B' at h ⊢
    generalize (if a.1 = x.1 ∧ a.2 < x.2 then (1 : ZMod 2) else 0) = C,
      (if (P.partner F a).1 = x.1 ∧ (P.partner F a).2 < x.2 then (1 : ZMod 2) else 0) = C' at h ⊢
    revert A A' B B' C C'
    decide
  have hinv : ∑ a ∈ P.pts with a.1 ⊆ F, c F a * E a = 0 := by
    refine sum_involution (fun a _ => P.partner F a) (fun a ha => ?_) (fun a ha _ => ?_)
      (fun a ha => ?_) fun a ha => ?_
    all_goals
      have ha₁ := (mem_filter.1 ha).1
      have ha₂ := (mem_filter.1 ha).2
    · have hinc : P.IsIncidence F a := ⟨hF, ha₁, ha₂⟩
      rw [hc.2 F a hinc]
      by_cases h0 : c F a = 0
      · simp [h0]
      rw [← mul_add, hpair a ha₁ ha₂ (fun e => h0 (e ▸ hcx))
        (fun e => h0 (by rw [← hc.2 F a hinc, ← e, hcx])), mul_zero]
    · exact P.partner_ne F hF a ha₁ ha₂
    · exact mem_filter.2 ⟨P.partner_mem F hF a ha₁ ha₂, P.partner_subset F hF a ha₁ ha₂⟩
    · exact P.partner_partner F hF a ha₁ ha₂
  -- the three sums
  have hon : ∀ (Q : Finset V × ℤ → Prop) [DecidablePred Q], (∀ a, Q a → a.1 ⊆ F) →
      ∑ a ∈ P.pts with a.1 ⊆ F, c F a * (if Q a then 1 else 0) = ∑ a ∈ P.pts with Q a, c F a := by
    intro Q _ hQ
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases hq : Q a
    · simp [hq, hQ a hq]
    · simp [hq]
  simp only [E, mul_add, sum_add_distrib] at hinv
  rw [hon _ (fun a ha => ha.1.trans_subset hxF),
    hon _ (fun a ha => ha.trans_subset (by simp [insert_subset_iff, hl, hp]))] at hinv
  have hlp : ∑ z ∈ P.pts with z.1 = {l, p}, c F z = f p + f l := by
    rcases (F.min'_le p hp : l ≤ p).lt_or_eq with hlt | heq
    · rw [hf l hl p hp hlt]
      generalize f l = A, (∑ z ∈ P.pts with z.1 = {l, p}, c F z) = B
      revert A B
      decide
    · rw [sum_eq_zero fun z hz => absurd (h2 (mem_filter.1 hz).1) (by
        rw [(mem_filter.1 hz).2, show l = p from heq]; simp), show l = p from heq]
      exact (CharTwo.add_self_eq_zero _).symm
  rw [hlp] at hinv
  generalize (∑ a ∈ P.pts with a.1 ⊆ F, c F a * before F a x) = A at hinv ⊢
  generalize (∑ a ∈ P.pts with a.1 = x.1 ∧ a.2 < x.2, c F a) = B at hinv ⊢
  generalize f p = C, f l = D at hinv ⊢
  revert A B C D
  decide

/-- **An arc outside a chain keeps the side.** -/
theorem chainSide_partner_eq (hc : c ∈ P.chains) (hx : P.IsIncidence F x) (hcx : c F x = 0)
    (f : V → ZMod 2)
    (hf : ∀ p ∈ F, ∀ q ∈ F, p < q → f q = f p + ∑ z ∈ P.pts with z.1 = {p, q}, c F z)
    {p q p' q' : V} (hpq : p < q) (he : x.1 = {p, q}) (hpq' : p' < q')
    (he' : (P.partner F x).1 = {p', q'}) :
    f p + (∑ z ∈ P.pts with z.1 = x.1 ∧ z.2 < x.2, c F z) =
      f p' + ∑ z ∈ P.pts with z.1 = (P.partner F x).1 ∧ z.2 < (P.partner F x).2, c F z := by
  classical
  obtain ⟨hF, hxp, hxF⟩ := hx
  have hne : F.Nonempty := card_pos.1 (by rw [K.card_of_mem_triangles hF]; omega)
  have hyp := P.partner_mem F hF x hxp hxF
  have hyF := P.partner_subset F hF x hxp hxF
  have hcy : c F (P.partner F x) = 0 := (hc.2 F x ⟨hF, hxp, hxF⟩).trans hcx
  have h₁ := sum_before_eq hc hF f hf hxp hxF hcx hne hpq he
  have h₂ := sum_before_eq hc hF f hf hyp hyF hcy hne hpq' he'
  have h₀ : ∑ a ∈ P.pts with a.1 ⊆ F,
      (c F a * before F a x + c F a * before F a (P.partner F x)) = 0 := by
    refine sum_involution (fun a _ => P.partner F a) (fun a ha => ?_) (fun a ha _ => ?_)
      (fun a ha => ?_) fun a ha => ?_
    all_goals
      have ha₁ := (mem_filter.1 ha).1
      have ha₂ := (mem_filter.1 ha).2
    · rw [hc.2 F a ⟨hF, ha₁, ha₂⟩]
      by_cases h0 : c F a = 0
      · simp [h0]
      have h := P.noncrossing F hF a ha₁ ha₂ x hxp hxF (fun e => h0 (e ▸ hcx))
        (fun e => h0 (by rw [← hc.2 F a ⟨hF, ha₁, ha₂⟩, ← e, hcx]))
      rw [← mul_add, ← mul_add, ← mul_add]
      convert mul_zero (c F a) using 2
      rw [← h]
      ring
    · exact P.partner_ne F hF a ha₁ ha₂
    · exact mem_filter.2 ⟨P.partner_mem F hF a ha₁ ha₂, P.partner_subset F hF a ha₁ ha₂⟩
    · exact P.partner_partner F hF a ha₁ ha₂
  rw [sum_add_distrib, h₁, h₂] at h₀
  generalize f p + (∑ z ∈ P.pts with z.1 = x.1 ∧ z.2 < x.2, c F z) = A at h₀ ⊢
  generalize (f p' + ∑ z ∈ P.pts with
    z.1 = (P.partner F x).1 ∧ z.2 < (P.partner F x).2, c F z) = B at h₀ ⊢
  generalize f (F.min' hne) = C at h₀
  revert A B C
  decide

end LowDimensionalTopology
