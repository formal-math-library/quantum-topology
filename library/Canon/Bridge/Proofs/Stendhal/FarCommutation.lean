/-
Distant dots and crossings at positions commute.
-/
import Canon.Bridge.Proofs.Stendhal.Generators

/-!
# Distant dots and crossings at positions commute

In the algebra of Stendhal diagrams of this library the crossings at two pairs of positions that
are far apart commute, and so do a crossing and a dot outside of it, whatever the colours of the
strands there are.

## Main statements

* `KLR.StendhalAlgebra.tauAt_mul_tauAt_far`, `KLR.StendhalAlgebra.tauAt_mul_xAt_far`.
-/

noncomputable section

universe u v

namespace KLR

open KLRAlgebra (Seq lo hi)
open StendhalTriple

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StendhalTriple

/-- The letters of `swapPos` at the left of the two exchanged positions. -/
theorem getElem?_swapPos_left (s : StendhalTriple lam ν) {p : ℕ}
    (hp : p + 1 < Multiset.card ν + l) : (s.swapPos p).word[p]? = s.word[p + 1]? := by
  rw [word_swapPos]
  exact ((Canon.KLR.swapAt_getElem?_self s.word p).resolve_right fun h => by
    rw [List.getElem?_eq_getElem (by simpa using hp)] at h
    exact Option.some_ne_none _ h.2).1

/-- The letters of `swapPos` at the right of the two exchanged positions. -/
theorem getElem?_swapPos_right (s : StendhalTriple lam ν) {p : ℕ}
    (hp : p + 1 < Multiset.card ν + l) : (s.swapPos p).word[p + 1]? = s.word[p]? := by
  rw [word_swapPos]
  exact ((Canon.KLR.swapAt_getElem?_self s.word p).resolve_right fun h => by
    rw [List.getElem?_eq_getElem (by simpa using hp)] at h
    exact Option.some_ne_none _ h.2).2

/-- The letters of `swapPos` away from the exchanged positions. -/
theorem getElem?_swapPos_of_ne (s : StendhalTriple lam ν) {p q : ℕ} (h : q ≠ p)
    (h' : q ≠ p + 1) : (s.swapPos p).word[q]? = s.word[q]? := by
  rw [word_swapPos, Canon.KLR.swapAt_getElem? _ h h']

/-- Two steps from one triple can be made in either order. -/
theorem Step.exists_commute {s t t' : StendhalTriple lam ν} {m m' : Fin l} (h : s.Step m t)
    (h' : s.Step m' t') (hm : m ≠ m') : ∃ u, t.Step m' u ∧ t'.Step m u := by
  have hne : h'.strand ≠ h.strand := fun e => hm <| (redPos_strictMono s.kappa).injective <| by
    have := h.blackPos_strand
    rw [← e, h'.blackPos_strand] at this
    omega
  obtain ⟨u, hu, -⟩ := exists_step_of_pos t (m := m') (a := h'.strand)
    (by rw [h.blackPos_of_ne hne, h.redPos_of_ne hm.symm, h'.blackPos_strand])
  refine ⟨u, hu, ?_, ?_, fun i hi => ?_⟩
  · rw [hu.seq_eq, h.seq_eq, h'.seq_eq]
  · rw [hu.kappa_eq_of_ne hm, h.kappa_eq, h'.kappa_eq_of_ne hm]
  · by_cases hi' : i = m'
    · subst hi'
      refine Fin.ext ?_
      rw [hu.kappa_eq, h.kappa_eq_of_ne hi, h'.kappa_eq]
    · rw [hu.kappa_eq_of_ne hi', h.kappa_eq_of_ne hi, h'.kappa_eq_of_ne hi']

/-- Two steps to one triple can be undone in either order. -/
theorem Step.exists_commute_left {r r' s : StendhalTriple lam ν} {m m' : Fin l} (h : r.Step m s)
    (h' : r'.Step m' s) (hm : m ≠ m') :
    ∃ u : StendhalTriple lam ν, u.Step m' r ∧ u.Step m r' := by
  have hne : h'.strand ≠ h.strand := fun e => hm <| (redPos_strictMono s.kappa).injective <| by
    have := h.blackPos_strand_target
    rw [← e, h'.blackPos_strand_target] at this
    rw [h.redPos_target, h'.redPos_target, this]
  obtain ⟨u, hu, -⟩ := exists_step_to_of_pos r (m := m') (a := h'.strand)
    (by rw [← h.blackPos_of_ne hne, ← h.redPos_of_ne hm.symm, h'.blackPos_strand_target,
      h'.redPos_target])
  refine ⟨u, hu, ?_, ?_, fun i hi => ?_⟩
  · rw [← hu.seq_eq, ← h.seq_eq, h'.seq_eq]
  · rw [← h'.kappa_eq_of_ne hm, h.kappa_eq, hu.kappa_eq_of_ne hm]
  · by_cases hi' : i = m'
    · subst hi'
      refine Fin.ext ?_
      have h1 := h'.kappa_eq
      have h2 := hu.kappa_eq
      rw [h.kappa_eq_of_ne hi] at h1
      omega
    · rw [← h'.kappa_eq_of_ne hi', h.kappa_eq_of_ne hi, hu.kappa_eq_of_ne hi']

/-- A step from a triple and a step to it at another red strand can be made in the other order. -/
theorem Step.exists_commute_mixed {r s t : StendhalTriple lam ν} {m m' : Fin l} (h : s.Step m t)
    (h' : r.Step m' s) (hm : m ≠ m') (hne : h.strand ≠ h'.strand) :
    ∃ u : StendhalTriple lam ν, r.Step m u ∧ u.Step m' t := by
  obtain ⟨u, hu, -⟩ := exists_step_of_pos r (m := m) (a := h.strand)
    (by rw [← h'.blackPos_of_ne hne, ← h'.redPos_of_ne hm, h.blackPos_strand])
  refine ⟨u, hu, ?_, ?_, fun i hi => ?_⟩
  · rw [hu.seq_eq, h.seq_eq, h'.seq_eq]
  · rw [h.kappa_eq_of_ne hm.symm, h'.kappa_eq, hu.kappa_eq_of_ne hm.symm]
  · by_cases hi' : i = m
    · subst hi'
      refine Fin.ext ?_
      rw [h.kappa_eq, h'.kappa_eq_of_ne hi, hu.kappa_eq]
    · rw [h.kappa_eq_of_ne hi', h'.kappa_eq_of_ne hi, hu.kappa_eq_of_ne hi']

/-- Black strands away from a step stand in the same positions before and after it. -/
theorem Step.blackPos_of_pos_ne {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t)
    {a : Fin (Multiset.card ν)} (ha : blackPos s.kappa a ≠ redPos s.kappa m + 1) :
    blackPos t.kappa a = blackPos s.kappa a :=
  h.blackPos_of_ne fun e => ha (e ▸ h.blackPos_strand)

/-- The same, seen from the triple after the step. -/
theorem Step.blackPos_of_pos_ne' {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t)
    {a : Fin (Multiset.card ν)} (ha : blackPos t.kappa a ≠ redPos s.kappa m) :
    blackPos t.kappa a = blackPos s.kappa a :=
  h.blackPos_of_ne fun e => ha (e ▸ h.blackPos_strand_target)

end StendhalTriple

namespace StendhalAlgebra

/-- Far pairs of black strands. -/
theorem tauAt_far_cross_cross {s : StendhalTriple lam ν} {a b : Fin (Multiset.card ν - 1)}
    {p q : ℕ} (ha : s.Adjacent a) (hp : blackPos s.kappa (lo a) = p) (hb : s.Adjacent b)
    (hq : blackPos s.kappa (lo b) = q) (hpq : p + 1 < q ∨ q + 1 < p) :
    tauAt Q (s.swapPos q) p * tauAt Q s q = tauAt Q (s.swapPos p) q * tauAt Q s p := by
  have h1 := ha.blackPos_hi
  have h2 := hb.blackPos_hi
  rw [tauAt_cross Q hb hq, tauAt_cross Q ha hp, ← hq, hb.swapPos_eq, ← hp, ha.swapPos_eq,
    tauAt_cross Q (s := s.swap b) ha rfl, tauAt_cross Q (s := s.swap a) hb rfl]
  exact cross_mul_cross_far Q lam s ha hb (fun e => by subst e; omega)
    (fun e => by rw [e] at h1; omega) (fun e => by rw [e] at h2; omega)

/-- A pair of black strands far from a step from the triple. -/
theorem tauAt_far_cross_up {s t : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)}
    {m : Fin l} {p q : ℕ} (ha : s.Adjacent a) (hp : blackPos s.kappa (lo a) = p)
    (h : s.Step m t) (hq : redPos s.kappa m = q) (hpq : p + 1 < q ∨ q + 1 < p) :
    tauAt Q (s.swapPos q) p * tauAt Q s q = tauAt Q (s.swapPos p) q * tauAt Q s p := by
  have h1 := ha.blackPos_hi
  have e1 : blackPos t.kappa (lo a) = p := by rw [h.blackPos_of_pos_ne (by omega), hp]
  have e2 : blackPos t.kappa (hi a) = p + 1 := by rw [h.blackPos_of_pos_ne (by omega), h1, hp]
  have ht : t.Adjacent a := (adjacent_iff _ _).2 (by rw [e1, e2])
  rw [tauAt_up Q h hq, tauAt_cross Q ha hp, ← hq, h.swapPos_eq, ← hp, ha.swapPos_eq,
    tauAt_cross Q ht (e1.trans hp.symm), tauAt_up Q (h.swap a) rfl]
  exact cross_mul_up Q lam a h ha ht

/-- A pair of black strands far from a step to the triple. -/
theorem tauAt_far_cross_down {r s : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)}
    {m : Fin l} {p q : ℕ} (ha : s.Adjacent a) (hp : blackPos s.kappa (lo a) = p)
    (h : r.Step m s) (hq : redPos r.kappa m = q) (hpq : p + 1 < q ∨ q + 1 < p) :
    tauAt Q (s.swapPos q) p * tauAt Q s q = tauAt Q (s.swapPos p) q * tauAt Q s p := by
  have h1 := ha.blackPos_hi
  have e1 : blackPos r.kappa (lo a) = p := by rw [← h.blackPos_of_pos_ne' (by omega), hp]
  have e2 : blackPos r.kappa (hi a) = p + 1 := by rw [← h.blackPos_of_pos_ne' (by omega), h1, hp]
  have hr : r.Adjacent a := (adjacent_iff _ _).2 (by rw [e1, e2])
  rw [tauAt_down Q h hq, tauAt_cross Q ha hp, ← hq, h.swapPos_eq', ← hp, ha.swapPos_eq,
    tauAt_cross Q hr (e1.trans hp.symm), tauAt_down Q (h.swap a) rfl]
  exact cross_mul_down Q lam a h hr ha

/-- Two far steps from the triple. -/
theorem tauAt_far_up_up {s t t' : StendhalTriple lam ν} {m m' : Fin l} {p q : ℕ}
    (h : s.Step m t) (hp : redPos s.kappa m = p) (h' : s.Step m' t')
    (hq : redPos s.kappa m' = q) (hpq : p + 1 < q ∨ q + 1 < p) :
    tauAt Q (s.swapPos q) p * tauAt Q s q = tauAt Q (s.swapPos p) q * tauAt Q s p := by
  have hm : m ≠ m' := fun e => by subst e; omega
  obtain ⟨u, h2, h2'⟩ := h.exists_commute h' hm
  rw [tauAt_up Q h' hq, tauAt_up Q h hp, ← hq, h'.swapPos_eq, ← hp, h.swapPos_eq,
    tauAt_up Q h2' (h'.redPos_of_ne hm), tauAt_up Q h2 (h.redPos_of_ne hm.symm)]
  exact up_mul_up_comm Q lam h' h2' h h2 hm.symm

/-- Two far steps to the triple. -/
theorem tauAt_far_down_down {r r' s : StendhalTriple lam ν} {m m' : Fin l} {p q : ℕ}
    (h : r.Step m s) (hp : redPos r.kappa m = p) (h' : r'.Step m' s)
    (hq : redPos r'.kappa m' = q) (hpq : p + 1 < q ∨ q + 1 < p) :
    tauAt Q (s.swapPos q) p * tauAt Q s q = tauAt Q (s.swapPos p) q * tauAt Q s p := by
  have hm : m ≠ m' := fun e => by
    subst e
    have := h.redPos_target
    have := h'.redPos_target
    omega
  obtain ⟨u, h2, h2'⟩ := h.exists_commute_left h' hm
  rw [tauAt_down Q h' hq, tauAt_down Q h hp, ← hq, h'.swapPos_eq', ← hp, h.swapPos_eq',
    tauAt_down Q h2' (h2.redPos_of_ne hm).symm, tauAt_down Q h2 (h2'.redPos_of_ne hm.symm).symm]
  exact down_mul_down_comm Q lam h2' h' h2 h hm

/-- A step from the triple far from a step to it. -/
theorem tauAt_far_up_down {r s t : StendhalTriple lam ν} {m m' : Fin l} {p q : ℕ}
    (h : s.Step m t) (hp : redPos s.kappa m = p) (h' : r.Step m' s)
    (hq : redPos r.kappa m' = q) (hpq : p + 1 < q ∨ q + 1 < p) :
    tauAt Q (s.swapPos q) p * tauAt Q s q = tauAt Q (s.swapPos p) q * tauAt Q s p := by
  have hm : m ≠ m' := fun e => by
    subst e
    have := h'.redPos_target
    omega
  have hne : h.strand ≠ h'.strand := fun e => by
    have := h.blackPos_strand
    rw [e, h'.blackPos_strand_target] at this
    omega
  obtain ⟨u, h2', h2⟩ := h.exists_commute_mixed h' hm hne
  rw [tauAt_down Q h' hq, tauAt_up Q h hp, ← hq, h'.swapPos_eq', ← hp, h.swapPos_eq,
    tauAt_up Q h2' (h'.redPos_of_ne hm).symm,
    tauAt_down Q h2 (h2'.redPos_of_ne hm.symm)]
  exact (down_mul_up_comm Q lam h h2 h' h2' hm).symm

/-- Crossings in far positions commute. -/
theorem tauAt_mul_tauAt_far (s : StendhalTriple lam ν) {p q : ℕ}
    (hpq : p + 1 < q ∨ q + 1 < p) :
    tauAt Q (s.swapPos q) p * tauAt Q s q = tauAt Q (s.swapPos p) q * tauAt Q s p := by
  by_cases hp : p + 1 < Multiset.card ν + l
  swap
  · rw [tauAt_eq_zero_of_le Q (s.swapPos q) (not_lt.1 hp), tauAt_eq_zero_of_le Q s (not_lt.1 hp),
      zero_mul, mul_zero]
  by_cases hq : q + 1 < Multiset.card ν + l
  swap
  · rw [tauAt_eq_zero_of_le Q (s.swapPos p) (not_lt.1 hq), tauAt_eq_zero_of_le Q s (not_lt.1 hq),
      zero_mul, mul_zero]
  have hred : ∀ {p q : ℕ}, (p + 1 < q ∨ q + 1 < p) → s.word[p]? = some none →
      s.word[p + 1]? = some none →
      tauAt Q (s.swapPos q) p * tauAt Q s q = tauAt Q (s.swapPos p) q * tauAt Q s p := by
    intro p q h h1 h2
    rw [tauAt_eq_zero_of_red Q s h1 h2, tauAt_eq_zero_of_red Q (s.swapPos q)
      (by rw [getElem?_swapPos_of_ne _ (by omega) (by omega), h1])
      (by rw [getElem?_swapPos_of_ne _ (by omega) (by omega), h2]), zero_mul, mul_zero]
  have hqp : q + 1 < p ∨ p + 1 < q := hpq.symm
  rcases pair_cases s hp with ⟨a, ha, hpa⟩ | ⟨m, t, h, hpm⟩ | ⟨m, r, h, hpm⟩ | ⟨h1, h2⟩
  case inr.inr.inr => exact hred hpq h1 h2
  all_goals
    rcases pair_cases s hq with ⟨b, hb, hqb⟩ | ⟨m', t', h', hqm⟩ | ⟨m', r', h', hqm⟩ | ⟨h1', h2'⟩
    case inr.inr.inr => exact (hred hqp h1' h2').symm
  · exact tauAt_far_cross_cross Q ha hpa hb hqb hpq
  · exact tauAt_far_cross_up Q ha hpa h' hqm hpq
  · exact tauAt_far_cross_down Q ha hpa h' hqm hpq
  · exact (tauAt_far_cross_up Q hb hqb h hpm hqp).symm
  · exact tauAt_far_up_up Q h hpm h' hqm hpq
  · exact tauAt_far_up_down Q h hpm h' hqm hpq
  · exact (tauAt_far_cross_down Q hb hqb h hpm hqp).symm
  · exact (tauAt_far_up_down Q h' hqm h hpm hqp).symm
  · exact tauAt_far_down_down Q h hpm h' hqm hpq

/-- A crossing commutes with a dot outside of it. -/
theorem tauAt_mul_xAt_far (s : StendhalTriple lam ν) {p b : ℕ} (h1 : b ≠ p) (h2 : b ≠ p + 1) :
    tauAt Q s p * xAt Q s b = xAt Q (s.swapPos p) b * tauAt Q s p := by
  by_cases hb : ∃ c, blackPos s.kappa c = b
  swap
  · have hb' : ∀ c, blackPos (s.swapPos p).kappa c ≠ b := fun c hc => by
      have h := getElem?_blackPos (s.swapPos p) c
      rw [hc, getElem?_swapPos_of_ne _ h1 h2] at h
      obtain ⟨d, hd, -⟩ := exists_of_getElem?_eq_some h
      exact hb ⟨d, hd⟩
    rw [xAt_eq_zero Q s (fun c hc => hb ⟨c, hc⟩), xAt_eq_zero Q _ hb', mul_zero, zero_mul]
  obtain ⟨c, hc⟩ := hb
  rw [xAt_blackPos Q s hc]
  by_cases hp : p + 1 < Multiset.card ν + l
  swap
  · rw [tauAt_eq_zero_of_le Q s (not_lt.1 hp), zero_mul, mul_zero]
  rcases pair_cases s hp with ⟨a, h, ha⟩ | ⟨m, t, h, hm⟩ | ⟨m, r, h, hm⟩ | ⟨h', h''⟩
  · rw [tauAt_cross Q h ha, ← ha, h.swapPos_eq, xAt_blackPos Q (s.swap a) hc]
    exact cross_mul_dot_far Q lam s h (fun e => h1 (by rw [← hc, e, ha]))
      (fun e => h2 (by rw [← hc, e, h.blackPos_hi, ha]))
  · rw [tauAt_up Q h hm, ← hm, h.swapPos_eq,
      xAt_blackPos Q t ((h.blackPos_of_pos_ne (by omega)).trans hc)]
    exact up_mul_dot Q lam c h
  · rw [tauAt_down Q h hm, ← hm, h.swapPos_eq',
      xAt_blackPos Q r ((h.blackPos_of_pos_ne' (by omega)).symm.trans hc)]
    exact down_mul_dot Q lam c h
  · rw [tauAt_eq_zero_of_red Q s h' h'', zero_mul, mul_zero]

/-- Dots in any two positions commute. -/
theorem xAt_mul_xAt_comm (s : StendhalTriple lam ν) (p q : ℕ) :
    xAt Q s p * xAt Q s q = xAt Q s q * xAt Q s p := by
  by_cases hp : ∃ a, blackPos s.kappa a = p
  · by_cases hq : ∃ a, blackPos s.kappa a = q
    · obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      rw [xAt_blackPos Q s ha, xAt_blackPos Q s hb, dot_mul_dot_comm]
    · rw [xAt_eq_zero Q s (p := q) (fun a ha => hq ⟨a, ha⟩), zero_mul, mul_zero]
  · rw [xAt_eq_zero Q s (p := p) (fun a ha => hp ⟨a, ha⟩), zero_mul, mul_zero]

end StendhalAlgebra

end KLR

end
