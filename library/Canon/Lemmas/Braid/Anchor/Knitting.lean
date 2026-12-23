import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Knitting along a path

Groups `W p k` are given for stages `p` and places `k`, non-trivial only at the places
`1, …, m - 1` of a path, with maps `comp p i k` from a place at one stage to the next stage. If two
elements next to a place cancel there only when they come from one element at that place two
stages below, and only trivially at the first stage, then an element killed by both of its maps
is zero at every stage below `m - 2`, as in the knitting of the indecomposables of a quiver of
type `A (m - 1)`.
-/

namespace Anchor

variable {W : ℕ → ℤ → Type*} [∀ p k, AddCommGroup (W p k)] {m : ℤ}
  (comp : ∀ p i k, W p i →+ W (p + 1) k)

/-- The groups and maps of a knitting along the places `1, …, m - 1`: nothing outside the path,
and exactness at each place. -/
structure IsKnitting (m : ℤ) : Prop where
  eq_zero : ∀ p k, (k < 1 ∨ m ≤ k) → ∀ y : W p k, y = 0
  first : ∀ k, 1 ≤ k → k < m → ∀ f g,
    comp 0 (k - 1) k f + comp 0 (k + 1) k g = 0 → f = 0 ∧ g = 0
  exact : ∀ p k, 1 ≤ k → k < m → ∀ f g,
    comp (p + 1) (k - 1) k f + comp (p + 1) (k + 1) k g = 0 →
      ∃ z, f = comp p k (k - 1) z ∧ g = comp p k (k + 1) z

variable {comp}

/-- A sign does not kill a non-zero element. -/
theorem eq_zero_of_sign_smul {A : Type*} [AddCommGroup A] {ε : ℤ} (hε : ε * ε = 1) {x : A}
    (hx : ε • x = 0) : x = 0 := by
  rw [← one_zsmul x, ← hε, mul_smul, hx, smul_zero]

/-- A family that cancels at every place of an interval, and vanishes near the ends that the
interval passes, vanishes around it, if the interval is long against the stage. -/
theorem IsKnitting.eq_zero_of_interval (h : IsKnitting comp m) :
    ∀ (p : ℕ) (lo hi ε : ℤ) (y : ∀ k, W p k), ε * ε = 1 → 2 * (p : ℤ) + 1 ≤ hi - lo →
      (∀ k, 1 ≤ k → k < m → lo ≤ k → k ≤ hi →
        comp p (k - 1) k (y (k - 1)) + ε • comp p (k + 1) k (y (k + 1)) = 0) →
      (∀ i, i ≤ 1 - lo → y i = 0) → (∀ i, 2 * m - 1 - hi ≤ i → y i = 0) →
      ∀ i, lo - 1 ≤ i → i ≤ hi + 1 → y i = 0 := by
  intro p
  induction p with
  | zero =>
    intro lo hi ε y hε hlen hrel hl hr i hi1 hi2
    have key : ∀ k, 1 ≤ k → k < m → lo ≤ k → k ≤ hi → y (k - 1) = 0 ∧ y (k + 1) = 0 := by
      intro k h1 h2 h3 h4
      obtain ⟨e1, e2⟩ := h.first k h1 h2 (y (k - 1)) (ε • y (k + 1))
        (by rw [map_zsmul]; exact hrel k h1 h2 h3 h4)
      exact ⟨e1, eq_zero_of_sign_smul hε e2⟩
    by_cases hin : 1 ≤ i ∧ i < m
    swap
    · exact h.eq_zero 0 i (by omega) _
    by_cases hlo : lo ≤ i - 1
    · by_cases h0 : 1 ≤ i - 1
      · have := (key (i - 1) h0 (by omega) hlo (by omega)).2
        rwa [sub_add_cancel] at this
      · exact hl i (by omega)
    · by_cases hm : i + 1 < m
      · have := (key (i + 1) (by omega) hm (by omega) (by omega)).1
        rwa [add_sub_cancel_right] at this
      · exact hr i (by omega)
  | succ p ih =>
    intro lo hi ε y hε hlen hrel hl hr
    have hexist : ∀ k, ∃ z : W p k, (1 ≤ k → k < m → lo ≤ k → k ≤ hi →
        y (k - 1) = comp p k (k - 1) z ∧ ε • y (k + 1) = comp p k (k + 1) z) ∧
        (k ≤ 1 - (lo + 1) ∨ 2 * m - 1 - (hi - 1) ≤ k → z = 0) := by
      intro k
      by_cases hk : k ≤ 1 - (lo + 1) ∨ 2 * m - 1 - (hi - 1) ≤ k
      · refine ⟨0, fun _ _ _ _ => ?_, fun _ => rfl⟩
        rcases hk with hk | hk
        · simp [hl (k - 1) (by omega), hl (k + 1) (by omega)]
        · simp [hr (k - 1) (by omega), hr (k + 1) (by omega)]
      · by_cases hin : 1 ≤ k ∧ k < m ∧ lo ≤ k ∧ k ≤ hi
        · obtain ⟨h1, h2, h3, h4⟩ := hin
          obtain ⟨z, e1, e2⟩ := h.exact p k h1 h2 (y (k - 1)) (ε • y (k + 1))
            (by rw [map_zsmul]; exact hrel k h1 h2 h3 h4)
          exact ⟨z, fun _ _ _ _ => ⟨e1, e2⟩, fun hk' => absurd hk' hk⟩
        · exact ⟨0, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hin, fun _ => rfl⟩
    choose z hz hz0 using hexist
    have hzero := ih (lo + 1) (hi - 1) (-ε) z (by rw [neg_mul_neg, hε])
      (by push_cast at hlen; omega) ?_
      (fun i hi' => hz0 i (Or.inl hi')) (fun i hi' => hz0 i (Or.inr hi'))
    · intro i hi1 hi2
      by_cases hin : 1 ≤ i ∧ i < m
      swap
      · exact h.eq_zero _ i (by omega) _
      by_cases hlo : lo ≤ i - 1
      · by_cases h0 : 1 ≤ i - 1
        · have he := (hz (i - 1) h0 (by omega) hlo (by omega)).2
          rw [sub_add_cancel, hzero (i - 1) (by omega) (by omega), map_zero] at he
          exact eq_zero_of_sign_smul hε he
        · exact hl i (by omega)
      · by_cases hm : i + 1 < m
        · have he := (hz (i + 1) (by omega) hm (by omega) (by omega)).1
          rwa [add_sub_cancel_right, hzero (i + 1) (by omega) (by omega), map_zero] at he
        · exact hr i (by omega)
    · intro k h1 h2 h3 h4
      have e1 : comp p (k - 1) k (z (k - 1)) = ε • y k := by
        by_cases h0 : 1 ≤ k - 1
        · have he := (hz (k - 1) h0 (by omega) (by omega) (by omega)).2
          rw [sub_add_cancel] at he
          exact he.symm
        · rw [h.eq_zero p (k - 1) (by omega) (z (k - 1)), map_zero, hl k (by omega), smul_zero]
      have e2 : comp p (k + 1) k (z (k + 1)) = y k := by
        by_cases hm : k + 1 < m
        · have he := (hz (k + 1) (by omega) hm (by omega) (by omega)).1
          rw [add_sub_cancel_right] at he
          exact he.symm
        · rw [h.eq_zero p (k + 1) (by omega) (z (k + 1)), map_zero, hr k (by omega)]
      rw [e1, e2, neg_smul, add_neg_cancel]

/-- An element killed by both of its maps is zero below stage `m - 2`. -/
theorem IsKnitting.eq_zero_of_comp (h : IsKnitting comp m) {p : ℕ} (hp : (p : ℤ) + 3 ≤ m) {j : ℤ}
    (hj : 1 ≤ j) (hjm : j < m) {y : W p j} (hprev : comp p j (j - 1) y = 0)
    (hnext : comp p j (j + 1) y = 0) : y = 0 := by
  classical
  have key : ∀ i k, (k = i - 1 ∨ k = i + 1) →
      comp p i k (Function.update (0 : ∀ k, W p k) j y i) = 0 := by
    intro i k hk
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      rcases hk with rfl | rfl <;> assumption
    · rw [Function.update_of_ne hij, Pi.zero_apply, map_zero]
  have := h.eq_zero_of_interval p (2 - j) (2 * m - 2 - j) 1 (Function.update 0 j y) (one_mul 1)
    (by omega) (fun k _ _ _ _ => ?_) (fun i hi => ?_) (fun i hi => ?_) j (by omega) (by omega)
  · rwa [Function.update_self] at this
  · rw [key _ _ (Or.inr (by omega)), key _ _ (Or.inl (by omega)), smul_zero, add_zero]
  · rw [Function.update_of_ne (by omega), Pi.zero_apply]
  · rw [Function.update_of_ne (by omega), Pi.zero_apply]

end Anchor
