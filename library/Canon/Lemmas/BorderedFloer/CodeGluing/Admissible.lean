/-
Admissibility of nice codes with connected complements of the two families of circles.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeDarts

/-!
# Nice codes are admissible

Let a nice code be one of a diagram in which every region reaches the region of the base point
both without crossing the lower and without crossing the upper circles.  The two lower sides of a
square, or the one of a bigon, go on past both end points of every upper side, so every side of a
lower circle meets the marked region.  A non-negative periodic domain jumps by one amount along a
side, which is therefore non-negative on both sides of each circle, hence zero; so the domain is
constant off the upper circles, and zero.

## Main definitions

* `BorderedFloer.CodeGluing.acrossLower`, `BorderedFloer.CodeGluing.acrossUpper`: the corners
  beside a corner at its crossing.

## Main result

* `BorderedFloer.CodeGluing.isAdmissibleCode_of_connected`: the admissibility.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer

variable {n : ℕ}

/-- The corner on the other side of the lower circle at a corner. -/
def acrossLower (d : Fin n × ZMod 4) : Fin n × ZMod 4 :=
  if d.2 = 0 ∨ d.2 = 2 then (d.1, d.2 - 1) else (d.1, d.2 + 1)

/-- The corner on the other side of the upper circle at a corner. -/
def acrossUpper (d : Fin n × ZMod 4) : Fin n × ZMod 4 :=
  if d.2 = 0 ∨ d.2 = 2 then (d.1, d.2 + 1) else (d.1, d.2 - 1)

/-- Subtracting one changes the parity of a label. -/
theorem sub_one_even_iff : ∀ k : ZMod 4, (k - 1 = 0 ∨ k - 1 = 2) ↔ ¬(k = 0 ∨ k = 2) := by
  decide

/-- Adding one changes the parity of a label. -/
theorem add_one_even_iff : ∀ k : ZMod 4, (k + 1 = 0 ∨ k + 1 = 2) ↔ ¬(k = 0 ∨ k = 2) := by
  decide

/-- Crossing the lower circle twice returns. -/
theorem acrossLower_acrossLower (d : Fin n × ZMod 4) : acrossLower (acrossLower d) = d := by
  obtain ⟨p, k⟩ := d
  unfold acrossLower
  by_cases hk : k = 0 ∨ k = 2
  · rw [if_pos hk, if_neg fun h => (sub_one_even_iff k).1 h hk, sub_add_cancel]
  · rw [if_neg hk, if_pos ((add_one_even_iff k).2 hk), add_sub_cancel_right]

/-- Crossing the upper circle twice returns. -/
theorem acrossUpper_acrossUpper (d : Fin n × ZMod 4) : acrossUpper (acrossUpper d) = d := by
  obtain ⟨p, k⟩ := d
  unfold acrossUpper
  by_cases hk : k = 0 ∨ k = 2
  · rw [if_pos hk, if_neg fun h => (add_one_even_iff k).1 h hk, add_sub_cancel_right]
  · rw [if_neg hk, if_pos ((sub_one_even_iff k).2 hk), sub_add_cancel]

/-- The jump of a periodic domain goes on past an upper circle. -/
theorem jump_across : ∀ k : ZMod 4, (k = 0 ∨ k = 2) → ∀ f : ZMod 4 → ℤ,
    f 1 + f 3 - f 0 - f 2 = 0 → f (k + 1 + 1) - f (k + 1) = f (k - 1) - f k := by
  intro k hk f hf
  rcases hk with rfl | rfl
  · rw [show (0 + 1 + 1 : ZMod 4) = 2 by decide, show (0 + 1 : ZMod 4) = 1 by decide,
      show (0 - 1 : ZMod 4) = 3 by decide]
    linarith
  · rw [show (2 + 1 + 1 : ZMod 4) = 0 by decide, show (2 + 1 : ZMod 4) = 3 by decide,
      show (2 - 1 : ZMod 4) = 1 by decide]
    linarith

/-- **A nice code with connected complements of both families is admissible.** -/
theorem isAdmissibleCode_of_connected {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
    {P : Finset (Fin n × ZMod 4)} (hedge : ∀ d, edge (edge d) = d)
    (hparity : ∀ d, ((edge d).2 = 0 ∨ (edge d).2 = 2) ↔ (d.2 = 0 ∨ d.2 = 2))
    (hP : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) (hnice : HasBigonSquareFaces edge P)
    (hlower : ∀ Q : Fin n × ZMod 4 → Prop, (∀ d ∈ P, Q d) → (∀ d, Q d → Q (faceNext edge d)) →
      (∀ d, Q d → Q (acrossUpper d)) → ∀ d, Q d)
    (hupper : ∀ Q : Fin n × ZMod 4 → Prop, (∀ d ∈ P, Q d) → (∀ d, Q d → Q (faceNext edge d)) →
      (∀ d, Q d → Q (acrossLower d)) → ∀ d, Q d) :
    IsAdmissibleCode edge P := by
  intro φ ⟨hφ, hφP, hper⟩ hpos
  set f := faceNext edge with hf
  let δ : Fin n × ZMod 4 → ℤ := fun d => φ (acrossLower d) - φ d
  -- along a lower side the jump is constant
  have hnext : ∀ d : Fin n × ZMod 4, (d.2 = 0 ∨ d.2 = 2) → δ (f d) = δ d := by
    intro d hd
    have hl : ¬((edge d).2 - 1 = 0 ∨ (edge d).2 - 1 = 2) := fun h =>
      (sub_one_even_iff _).1 h ((hparity d).2 hd)
    have e1 : acrossLower (f d) = edge d := by
      simp only [hf, faceNext, acrossLower, if_neg hl, sub_add_cancel]
    have e2 : f (edge d) = acrossLower d := by
      simp only [hf, faceNext, acrossLower, hedge, if_pos hd]
    show φ (acrossLower (f d)) - φ (f d) = φ (acrossLower d) - φ d
    rw [e1, hφ d, ← e2, hφ (edge d)]
  have hup : ∀ d, δ (acrossUpper d) = δ d := by
    have h0 : ∀ d : Fin n × ZMod 4, (d.2 = 0 ∨ d.2 = 2) → δ (acrossUpper d) = δ d := by
      rintro ⟨p, k⟩ hk
      have hl : ¬(k + 1 = 0 ∨ k + 1 = 2) := fun h => (add_one_even_iff k).1 h hk
      have := hper p
      simp only [Finset.notMem_empty, if_false, sub_zero] at this
      simp only [δ, acrossUpper, acrossLower, if_pos hk, if_neg hl]
      exact jump_across k hk (fun j => φ (p, j)) this
    intro d
    by_cases hd : d.2 = 0 ∨ d.2 = 2
    · exact h0 d hd
    · have he : (acrossUpper d).2 = 0 ∨ (acrossUpper d).2 = 2 := by
        rw [acrossUpper, if_neg hd]
        exact (sub_one_even_iff _).2 hd
      have := h0 _ he
      rw [acrossUpper_acrossUpper] at this
      exact this.symm
  -- every face has jumps of one sign
  let Good : Fin n × ZMod 4 → Prop := fun d => ∀ i, 0 ≤ δ (f^[i] d)
  have hgoodP : ∀ d ∈ P, Good d := fun d hd i => by
    have hi : f^[i] d ∈ P := by
      induction i with
      | zero => exact hd
      | succ i ih => rw [iterate_succ_apply']; exact (hP _).2 ih
    simp only [δ, hφP _ hi, sub_zero]
    exact hpos _
  have hgood_next : ∀ d, Good d → Good (f d) := fun d hd i => by
    rw [← iterate_succ_apply]
    exact hd _
  have hgood_back : ∀ d, Good (f d) → Good d := fun d hd => by
    obtain ⟨N, hN, hN'⟩ : ∃ N, 0 < N ∧ IsPeriodicPt f N d :=
      ⟨_, minimalPeriod_pos_of_mem_periodicPts ((faceNext_injective hedge).mem_periodicPts d),
        isPeriodicPt_minimalPeriod f d⟩
    intro i
    have := hd (i + (N - 1))
    rwa [← iterate_succ_apply, Nat.succ_eq_add_one, show i + (N - 1) + 1 = i + N by omega,
      iterate_add_apply, hN'] at this
  -- a face is good as soon as it is good past one upper side
  have hgood_up : ∀ d, Good (acrossUpper d) → Good d := by
    have hodd : ∀ c : Fin n × ZMod 4, ¬(c.2 = 0 ∨ c.2 = 2) → Good (acrossUpper c) → Good c := by
      intro c hc hg
      by_cases hcP : c ∈ P
      · exact hgoodP c hcP
      have hc2 : (f c).2 = 0 ∨ (f c).2 = 2 :=
        (sub_one_even_iff _).2 fun h => hc ((hparity c).1 h)
      have e1 : f (edge c) = acrossUpper c := by
        simp only [hf, faceNext, acrossUpper, hedge, if_neg hc]
      have e2 : acrossUpper (f c) = edge c := by
        rw [acrossUpper, if_pos hc2]
        simp only [hf, faceNext, sub_add_cancel]
      have h1 : 0 ≤ δ c := hup c ▸ hg 0
      have h2 : 0 ≤ δ (f c) := by
        rw [← hup, e2]
        exact hgood_back _ (e1.symm ▸ hg) 0
      have hfour : IsPeriodicPt f 4 c := by
        rw [isPeriodicPt_iff_minimalPeriod_dvd, ← FloerAnalysis.CodeDarts.card_faceOf hedge]
        rcases hnice c hcP with h | h <;> rw [h]
        norm_num
      have h3 : ¬((f (f c)).2 = 0 ∨ (f (f c)).2 = 2) := fun h =>
        (sub_one_even_iff _).1 h ((hparity (f c)).2 hc2)
      have h4 : (f (f (f c))).2 = 0 ∨ (f (f (f c))).2 = 2 :=
        (sub_one_even_iff _).2 fun h => h3 ((hparity _).1 h)
      intro i
      rw [← hfour.iterate_mod_apply i]
      have hlt : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
      interval_cases hi : i % 4
      · exact h1
      · exact h2
      · show 0 ≤ δ (f (f c))
        rw [hnext _ hc2]
        exact h2
      · show 0 ≤ δ (f (f (f c)))
        rw [← hnext _ h4, show f (f (f (f c))) = c from hfour]
        exact h1
    intro d hd
    by_cases hev : d.2 = 0 ∨ d.2 = 2
    · obtain ⟨c, rfl⟩ := (Finite.injective_iff_surjective.1 (faceNext_injective hedge)) d
      have hc : ¬(c.2 = 0 ∨ c.2 = 2) := fun h => (sub_one_even_iff _).1 hev ((hparity c).2 h)
      refine hgood_next c (hodd c hc ?_)
      have e1 : f (edge c) = acrossUpper c := by
        simp only [hf, faceNext, acrossUpper, hedge, if_neg hc]
      have e2 : acrossUpper (f c) = edge c := by
        rw [acrossUpper, if_pos hev]
        simp only [hf, faceNext, sub_add_cancel]
      rw [e2] at hd
      exact e1 ▸ hgood_next _ hd
    · exact hodd d hev hd
  have hall : ∀ d, Good d := hlower Good hgoodP hgood_next fun d hd =>
    hgood_up _ (by rwa [acrossUpper_acrossUpper])
  -- so the domain does not change across the lower circles
  have hzero : ∀ d, φ (acrossLower d) = φ d := fun d => by
    have h1 : 0 ≤ δ d := hall d 0
    have h2 : 0 ≤ δ (acrossLower d) := hall _ 0
    simp only [δ, acrossLower_acrossLower] at h1 h2
    linarith
  exact hupper (fun d => φ d = 0) hφP (fun d hd => (hφ d).trans hd) fun d hd => (hzero d).trans hd

end BorderedFloer.CodeGluing
