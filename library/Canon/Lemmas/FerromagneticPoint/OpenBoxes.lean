/-
Boxes whose lower and upper sides do not know each other.
-/
import Canon.Lemmas.FerromagneticPoint.SameWindow

/-!
# Boxes that leave the relative sign of two sides open

If one rectangle of each size, twice as long as high, fails to tell its left side from its right
side, then so do all of them, on every torus.  Conversely, a window fails to tell a relative sign if
the two likelihoods are comparable with positive probability.

## Main results

* `ComparisonTheorems.RandomBond.not_tells_of_le_sum`: comparable likelihoods leave a relative sign open.
* `ComparisonTheorems.RandomBond.not_rectTells_of_forall_exists`: the size of the torus does not matter.
-/

open Finset
open scoped Classical

namespace ComparisonTheorems.RandomBond

section Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {ends : E → V × V}
  {p : E → ℝ} {A S W : Set V} {κ ε : ℝ}

/-- **Comparable likelihoods.** If the likelihood of the other relative sign of `A` and `S` is at
least `κ` times that of the right one with probability at least `κ`, then no rule for the bonds in
the window is right almost always. -/
theorem not_tells_of_le_sum (h : ∀ e, 0 < p e ∧ p e < 1) (hAS : Disjoint A S) (hκ : 0 ≤ κ)
    (hε : 2 * ε < κ ^ 2)
    (hc : κ ≤ ∑ c with κ * toldWeight ends (seen p (inside ends W)) (A ∪ S) c ≤
      toldWeight ends (seen p (inside ends W)) (A ∪ S) (c + border ends A),
        noise (seen p (inside ends W)) c) : ¬Tells ends p W A S ε := fun hT => by
  have h' := seen_mem h (inside ends W)
  have h1 := hT.noiseMean_setError_le h hAS
  set P := seen p (inside ends W)
  set w := toldWeight ends P (A ∪ S)
  have h0 : (0 : ℝ) < Fintype.card (vanishing (A ∪ S)) := Nat.cast_pos.2 Fintype.card_pos
  rw [noiseMean_setError h', div_le_iff₀ (mul_pos two_pos h0)] at h1
  have hκ1 : κ ≤ 1 := hc.trans <| (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun c _ _ => (noise_pos h' c).le).trans_eq (sum_noise P)
  -- the event does not see the spins that are not told
  have h2 := sum_mul_eq_sum_likelihood (noise P) (d := (cut ends).comp (vanishing (A ∪ S)).subtype)
    (f := fun c => if κ * w c ≤ w (c + border ends A) then (1 : ℝ) else 0) fun t x => by
      have h3 : w (t + cut ends x + border ends A) = w (t + border ends A) := by
        rw [add_right_comm]
        exact toldWeight_add x.2 _
      simp only [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply, h3]
      rw [show w (t + cut ends x) = w t from toldWeight_add x.2 _]
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at h2
  rw [h2, le_div_iff₀ h0] at hc
  have h4 : κ * ∑ c with κ * w c ≤ w (c + border ends A), w c ≤
      ∑ c, min (w c) (w (c + border ends A)) := by
    rw [mul_sum]
    refine (sum_le_sum fun c hc => le_min ?_ (mem_filter.1 hc).2).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ =>
        le_min (toldWeight_pos h' c).le (toldWeight_pos h' _).le)
    exact mul_le_of_le_one_left (toldWeight_pos h' c).le hκ1
  have h5 := mul_le_mul_of_nonneg_left hc hκ
  change _ ≤ κ * ∑ c with κ * w c ≤ w (c + border ends A), w c at h5
  nlinarith

end Network

/-- If one rectangle of each size, twice as long as high, does not tell its left side from its right
side, then none does, on any torus. -/
theorem not_rectTells_of_forall_exists {q ε : ℝ} (h : ∀ b ≥ 1, ∃ (L : ℕ) (_ : NeZero L),
    2 * b + 2 ≤ L ∧ ¬RectTells L q (2 * b) b ε) {L b : ℕ} [NeZero L] (hb : 1 ≤ b)
    (hL : 2 * b + 2 ≤ L) : ¬RectTells L q (2 * b) b ε := fun hT => by
  obtain ⟨L', _, hL', h'⟩ := h b hb
  exact h' (hT.transfer hL (by omega) hL' (by omega))

end ComparisonTheorems.RandomBond
