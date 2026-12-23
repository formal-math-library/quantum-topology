/-
Lune words from noncrossing pairings.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneWord
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lune words from pairings

Points `0, …, m` of the axis are joined by steps on alternating sides. The inner points are paired
without crossings, each pair spans a lune on the side of its first step, and a number attached to
each point drops by one over a pair and over a forward step and rises by one over a backward step.
Then every interval that is closed under the pairing is a word whose number of forward steps is
read off from the change of the attached number.
-/

namespace BorderedFloer.CurveFloer

variable {m : ℕ} {w : ℕ → ℝ} {up : ℕ → Bool} {n : ℕ → ℤ} {Q : ℕ → ℕ → Prop}

/-- An interval closed under a noncrossing pairing is a lune word, and the attached number counts
its forward steps. -/
theorem exists_word_of_pairing (hup : ∀ k < m, up (k + 1) = !up k)
    (hstep : ∀ k < m, Forward w (up k) k (k + 1) ∧ n (k + 1) - n k = -1 ∨
      Forward w (up k) (k + 1) k ∧ n (k + 1) - n k = 1)
    (hsymm : ∀ x y, Q x y → Q y x) (huniq : ∀ x y y', Q x y → Q x y' → y = y')
    (hne : ∀ x, ¬ Q x x) (hcross : ∀ i j k l, Q i j → Q k l → i < k → k < j → j < l → False)
    (hpair : ∀ i j, Q i j → i < j → j < m →
      up j = !up i ∧ Forward w (up i) i j ∧ n j - n i = -1) :
    ∀ k j, k < j → j ≤ m → (∀ x, k < x → x < j → ∃ y, k < y ∧ y < j ∧ Q x y) →
      ∃ N : ℕ, n j - n k = 1 - 2 * (N : ℤ) ∧ (N = 0 → IsLuneWord w (up k) false k j) ∧
        (N = 1 → IsLuneWord w (up k) true k j) := by
  intro k j hkj hj hclosed
  induction hd : j - k using Nat.strong_induction_on generalizing k j with
  | _ d ih =>
  have hkm : k < m := hkj.trans_le hj
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkj) with rfl | hlt
  · rcases hstep k hkm with ⟨hF, hn⟩ | ⟨hF, hn⟩
    · exact ⟨1, by push_cast; linarith, fun h => absurd h one_ne_zero, fun _ => .peak hF⟩
    · exact ⟨0, by push_cast; linarith, fun _ => .side hF, fun h => absurd h.symm one_ne_zero⟩
  · obtain ⟨l, hkl, hlj, hQ⟩ := hclosed (k + 1) k.lt_succ_self hlt
    have hl : k + 1 < l :=
      lt_of_le_of_ne (Nat.succ_le_of_lt hkl) fun h => hne (k + 1) (h ▸ hQ)
    obtain ⟨hupl, hFl, hnl⟩ := hpair _ _ hQ hl (hlj.trans_le hj)
    have hside : up (k + 1) = !up k := hup k hkm
    have hupl' : up l = up k := by rw [hupl, hside, Bool.not_not]
    obtain ⟨N₁, hN₁, -, hw₁⟩ := ih (l - (k + 1)) (by omega) (k + 1) l hl (hlj.le.trans hj)
      (fun x hx hx' => by
        obtain ⟨y, hy, hy', hxy⟩ := hclosed x (k.lt_succ_self.trans hx) (hx'.trans hlj)
        rcases lt_trichotomy y l with h | rfl | h
        · refine ⟨y, lt_of_le_of_ne (Nat.succ_le_of_lt hy) ?_, h, hxy⟩
          rintro rfl
          exact absurd (huniq _ _ _ (hsymm _ _ hxy) hQ) hx'.ne
        · exact absurd (huniq _ _ _ (hsymm _ _ hxy) (hsymm _ _ hQ)) hx.ne'
        · exact (hcross _ _ _ _ hQ hxy hx hx' h).elim) rfl
    obtain rfl : N₁ = 1 := by omega
    obtain ⟨N, hN, hw0, hw1⟩ := ih (j - l) (by omega) l j hlj hj (fun x hx hx' => by
      obtain ⟨y, hy, hy', hxy⟩ := hclosed x (hkl.trans hx) hx'
      refine ⟨y, ?_, hy', hxy⟩
      rcases lt_trichotomy y l with h | rfl | h
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hy) with rfl | h'
        · exact absurd (huniq _ _ _ (hsymm _ _ hxy) hQ) hx.ne'
        · exact (hcross _ _ _ _ hQ (hsymm _ _ hxy) h' h hx).elim
      · exact absurd (huniq _ _ _ (hsymm _ _ hxy) (hsymm _ _ hQ)) (by omega)
      · exact h) rfl
    rw [hupl'] at hw0 hw1
    have hchild : IsLuneWord w (!up k) true (k + 1) l := hside ▸ hw₁ rfl
    have hFchild : Forward w (!up k) (k + 1) l := hside ▸ hFl
    rcases hstep k hkm with ⟨hF, hn⟩ | ⟨hF, hn⟩
    · refine ⟨N + 1, by push_cast; linarith, fun h => absurd h N.succ_ne_zero, fun h => ?_⟩
      exact .consPeak hF hchild hFchild (hw0 (by omega))
    · exact ⟨N, by linarith, fun h => .consSide hF hchild hFchild (hw0 h),
        fun h => .consSide hF hchild hFchild (hw1 h)⟩

/-- A noncrossing pairing of all inner points with a drop by one from end to end gives a lune. -/
theorem isLune_of_pairing (hm : 0 < m) (hup : ∀ k < m, up (k + 1) = !up k)
    (hstep : ∀ k < m, Forward w (up k) k (k + 1) ∧ n (k + 1) - n k = -1 ∨
      Forward w (up k) (k + 1) k ∧ n (k + 1) - n k = 1)
    (hsymm : ∀ x y, Q x y → Q y x) (huniq : ∀ x y y', Q x y → Q x y' → y = y')
    (hne : ∀ x, ¬ Q x x) (hcross : ∀ i j k l, Q i j → Q k l → i < k → k < j → j < l → False)
    (hpair : ∀ i j, Q i j → i < j → j < m →
      up j = !up i ∧ Forward w (up i) i j ∧ n j - n i = -1)
    (htotal : ∀ x, 0 < x → x < m → ∃ y, 0 < y ∧ y < m ∧ Q x y)
    (hends : Forward w (up 0) 0 m) (hn : n m - n 0 = -1) : IsLune w (up 0) 0 m := by
  obtain ⟨N, hN, -, hw⟩ :=
    exists_word_of_pairing hup hstep hsymm huniq hne hcross hpair 0 m hm le_rfl htotal
  exact ⟨hw (by omega), hends⟩

end BorderedFloer.CurveFloer
