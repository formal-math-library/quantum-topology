/-
The test on the real axis for domains of the plane model of a handleslide.
-/
import Canon.Lemmas.FloerAnalysis.HS.SampledBand

/-!
# The test on the axis

In the plane model the curves are circles with real centres: translates of the old circle, of
the kept one, and the slid circle, which leaves out a cap of the old hole.  On the axis a
combination of the indicators of their insides is read off the ends of the diameters.  If it
vanishes outside all of them and at the rims of the two holes, and is nowhere negative in the
cap, in the pants and near the ends of the diameters, it is trivial.

## Main results

* `FloerAnalysis.HS.eq_zero_of_axis`: the coefficients vanish.
-/

namespace FloerAnalysis.HS

open Finset

variable {α : Type*} [Fintype α]

/-- The sum over the diameters `[l k, r k]` that hold `x`. -/
noncomputable def diameterSum (a : α → ℤ) (l r : α → ℝ) (x : ℝ) : ℤ :=
  ∑ k, if l k < x ∧ x < r k then a k else 0

/-- The sum of a group at a point inside all of its diameters. -/
theorem diameterSum_of_inside {a : α → ℤ} {l r : α → ℝ} {x : ℝ}
    (h : ∀ k, l k < x ∧ x < r k) : diameterSum a l r x = ∑ k, a k :=
  sum_congr rfl fun k _ => if_pos (h k)

/-- The sum of a group at a point left of all of its diameters. -/
theorem diameterSum_of_le {a : α → ℤ} {l r : α → ℝ} {x : ℝ} (h : ∀ k, x ≤ l k) :
    diameterSum a l r x = 0 :=
  sum_eq_zero fun k _ => if_neg fun hk => (h k).not_gt hk.1

/-- The sum of a group at a point right of all of its diameters. -/
theorem diameterSum_of_ge {a : α → ℤ} {l r : α → ℝ} {x : ℝ} (h : ∀ k, r k ≤ x) :
    diameterSum a l r x = 0 :=
  sum_eq_zero fun k _ => if_neg fun hk => (h k).not_gt hk.2

/-- **One group of translates.**  A group with ends in `(p, q)` on the left and in `(p', q')` on
the right, both in one order, with total zero and sums nowhere negative near the ends, is
trivial. -/
theorem eq_zero_of_group {a : α → ℤ} {l r : α → ℝ} (hinj : Function.Injective l)
    (hord : ∀ k k', l k < l k' → r k < r k') (htot : ∑ k, a k = 0) {p q p' q' : ℝ}
    (hl : ∀ k, p < l k ∧ l k < q) (hr : ∀ k, p' < r k ∧ r k < q') (hqp : q ≤ p')
    (hpos : ∀ x, (p < x ∧ x < q) ∨ (p' < x ∧ x < q') → (∀ k, x ≠ l k ∧ x ≠ r k) →
      0 ≤ diameterSum a l r x) (k : α) : a k = 0 := by
  refine eq_zero_of_reversed_samples a (u := l) (v := fun k => -r k) hinj
    (fun k k' h => neg_lt_neg (hord k k' h)) htot (fun x hx => ?_) (fun y hy => ?_) k
  · rcases le_or_gt x p with h | h
    · rw [filter_false_of_mem fun k _ => (h.trans (hl k).1.le).not_gt, sum_empty]
    rcases le_or_gt q x with h' | h'
    · rw [filter_true_of_mem fun k _ => (hl k).2.trans_le h', htot]
    refine (hpos x (Or.inl ⟨h, h'⟩) fun k => ⟨fun e => hx ⟨k, e.symm⟩, ?_⟩).trans_eq ?_
    · exact ((h'.trans_le hqp).trans (hr k).1).ne
    · rw [diameterSum, sum_filter]
      exact sum_congr rfl fun k _ => if_congr
        (and_iff_left ((h'.trans_le hqp).trans (hr k).1)) rfl rfl
  · rcases le_or_gt (-y) p' with h | h
    · rw [filter_true_of_mem fun k _ => (by linarith [(hr k).1]), htot]
    rcases le_or_gt q' (-y) with h' | h'
    · rw [filter_false_of_mem fun k _ => (by linarith [(hr k).2]), sum_empty]
    refine (hpos (-y) (Or.inr ⟨h, h'⟩) fun k => ⟨?_, fun e => hy ⟨k, by simp [← e]⟩⟩).trans_eq ?_
    · linarith [(hl k).2]
    · rw [diameterSum, sum_filter]
      exact sum_congr rfl fun k _ => if_congr
        ⟨fun hk => by linarith [hk.2], fun hk => ⟨by linarith [(hl k).2], by linarith⟩⟩ rfl rfl

variable {β : Type*} [Fintype β]

/-- **The test on the axis.**  Translates `[lA, rA]` of the kept circle and `[lB, rB]` of the
old one and the slid circle `[lS, rS]` are in the position of the plane model: the ends lie in
the gaps of `x₀ < x₁ ≤ x₂ < x₃ < x₄ ≤ x₅ < x₆` as stated.  If the combination is zero at `x₀`,
`x₂`, `x₄` and non-negative at the points off the ends in the four gaps that hold ends of
translates and at `x₁`, `x₃`, then all coefficients are zero. -/
theorem eq_zero_of_axis {a : α → ℤ} {b : β → ℤ} {m e : ℤ} {lA rA : α → ℝ} {lB rB : β → ℝ}
    {lS rS x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ} (hAinj : Function.Injective lA)
    (hBinj : Function.Injective lB) (hAord : ∀ k k', lA k < lA k' → rA k < rA k')
    (hBord : ∀ k k', lB k < lB k' → rB k < rB k') (hlA : ∀ k, x₃ < lA k ∧ lA k < x₄)
    (hrA : ∀ k, x₅ < rA k ∧ rA k < x₆) (hlB : ∀ k, x₀ < lB k ∧ lB k < x₁)
    (hrB : ∀ k, x₂ < rB k ∧ rB k < x₃) (h01 : x₀ < x₁) (h1S : x₁ < lS) (hS2 : lS < x₂)
    (h23 : x₂ < x₃) (h34 : x₃ < x₄) (h45 : x₄ ≤ x₅) (h56 : x₅ < x₆) (h6S : x₆ < rS)
    {V : ℝ → ℤ} (hV : ∀ x, V x =
      e + (diameterSum a lA rA x + diameterSum b lB rB x + if lS < x ∧ x < rS then m else 0))
    (h0 : V x₀ = 0) (h2 : V x₂ = 0) (h4 : V x₄ = 0) (h1 : 0 ≤ V x₁) (h3 : 0 ≤ V x₃)
    (hpos : ∀ x, (x₀ < x ∧ x < x₁) ∨ (x₂ < x ∧ x < x₃) ∨ (x₃ < x ∧ x < x₄) ∨
      (x₅ < x ∧ x < x₆) → (∀ k, x ≠ lA k ∧ x ≠ rA k) → (∀ k, x ≠ lB k ∧ x ≠ rB k) → 0 ≤ V x) :
    (∀ k, a k = 0) ∧ (∀ k, b k = 0) ∧ m = 0 := by
  have hA₀ : ∀ {x}, x ≤ x₃ → diameterSum a lA rA x = 0 :=
    fun {x} h => diameterSum_of_le fun k => h.trans (hlA k).1.le
  have hB₀ : ∀ {x}, x₃ ≤ x → diameterSum b lB rB x = 0 :=
    fun {x} h => diameterSum_of_ge fun k => (hrB k).2.le.trans h
  have hin : ∀ {x}, lS < x → x < rS → (if lS < x ∧ x < rS then m else 0) = m :=
    fun h h' => if_pos ⟨h, h'⟩
  have hout : ∀ {x}, x ≤ lS → (if lS < x ∧ x < rS then m else 0) = 0 :=
    fun h => if_neg fun h' => h.not_gt h'.1
  rw [hV, hA₀ (by linarith), diameterSum_of_le fun k => (hlB k).1.le, hout (by linarith)] at h0
  have he : e = 0 := by simpa using h0
  subst he
  rw [hV, hA₀ (by linarith), diameterSum_of_inside fun k => ⟨(hlB k).2, by linarith [(hrB k).1]⟩,
    hout h1S.le] at h1
  rw [hV, hA₀ h23.le, diameterSum_of_inside fun k => ⟨by linarith [(hlB k).2], (hrB k).1⟩,
    hin hS2 (by linarith)] at h2
  rw [hV, hA₀ le_rfl, hB₀ le_rfl, hin (by linarith) (by linarith)] at h3
  rw [hV, diameterSum_of_inside fun k => ⟨(hlA k).2, by linarith [(hrA k).1]⟩, hB₀ h34.le,
    hin (by linarith) (by linarith)] at h4
  have hm : m = 0 := by linarith
  subst hm
  have hA : ∑ k, a k = 0 := by simpa using h4
  have hB : ∑ k, b k = 0 := by simpa using h2
  refine ⟨fun k => eq_zero_of_group hAinj hAord hA hlA hrA h45 (fun x hx hne => ?_) k,
    fun k => eq_zero_of_group hBinj hBord hB hlB hrB (by linarith) (fun x hx hne => ?_) k, rfl⟩
  · have h3x : x₃ < x := by rcases hx with h | h <;> linarith [h.1]
    have h := hpos x (hx.elim (fun h => Or.inr (Or.inr (Or.inl h))) fun h =>
      Or.inr (Or.inr (Or.inr h))) hne
      fun k => ⟨(by linarith [(hlB k).2] : lB k < x).ne', ((hrB k).2.trans h3x).ne'⟩
    rw [hV, hB₀ h3x.le] at h
    simpa using h
  · have hx3 : x < x₃ := by rcases hx with h | h <;> linarith [h.2]
    have h := hpos x (hx.elim Or.inl fun h => Or.inr (Or.inl h))
      (fun k => ⟨(hx3.trans (hlA k).1).ne, (by linarith [(hrA k).1] : x < rA k).ne⟩) hne
    rw [hV, hA₀ hx3.le] at h
    simpa using h

end FloerAnalysis.HS
