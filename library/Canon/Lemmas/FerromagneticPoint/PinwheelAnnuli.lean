/-
No magnetisation when no rectangle tells.
-/
import Canon.Lemmas.FerromagneticPoint.Annuli
import Canon.Lemmas.FerromagneticPoint.OpenBoxes
import Canon.Lemmas.FerromagneticPoint.Pinwheel
import Canon.Lemmas.FerromagneticPoint.RingWall

/-!
# No magnetisation when no rectangle tells

If no rectangle tells its left side from its right side, then with more noise there are annuli of
any size that do not tell their two sides apart: a wall through a pinwheel of rooms is undecided.
Hence the random-bond Ising model has no magnetisation on the Nishimori line.

## Main results

* `AdditionalLemmas.RandomBond.exists_not_tells`: annuli that do not tell their sides apart.
* `AdditionalLemmas.RandomBond.not_isFerromagneticallyOrdered`: no magnetisation.
-/

open scoped Classical
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

/-- **Annuli that do not tell.** If no rectangle tells at the noise `p`, then with more noise there
are annuli beyond every radius that do not tell their two sides apart. -/
theorem exists_not_tells {p r : ℝ} (hp : 0 < p) (hpr : p < r) (hr : r < 1 / 2)
    (h : ∀ b ≥ 1, ∃ (L : ℕ) (_ : NeZero L), 2 * b + 2 ≤ L ∧ ¬RectTells L p (2 * b) b (1 / 4000)) :
    ∃ ε > 0, ∀ r₀ : ℕ, ∃ a R, r₀ ≤ a ∧ a < R ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ¬Tells (ToricCode.edgeFaces L) (fun _ => r) {v | a ≤ radius v ∧ radius v ≤ R}
        {v | radius v = a} {v | radius v = R} ε := by
  obtain ⟨κ, hκ, h'⟩ := exists_forall_isRoomRing hp hpr hr h 4
  have hr₀ : 0 < r := hp.trans hpr
  refine ⟨κ ^ 2 / 4, by positivity, fun r₀ => ?_⟩
  obtain ⟨M, hM, h''⟩ := h' (r₀ + 1)
  refine ⟨M, 18 * M, by omega, by omega, 40 * M, fun L _ hL => ?_⟩
  refine not_tells_of_le_sum (κ := κ) (fun _ => ⟨hr₀, by linarith⟩)
    (Set.disjoint_left.2 fun v hv hv' => ?_) hκ.le (by nlinarith) ?_
  · rw [Set.mem_ofPred_eq] at hv hv'
    omega
  · exact h'' _ _ _ _ _ _ _ _ _ _ _ _ le_rfl (isRoomRing_pinwheel (by omega) hL) fun e => by
      rw [seen]
      exact ite_eq_or_eq _ _ _

/-- **No magnetisation.** If no rectangle tells at the noise `p`, then the random-bond Ising model
on the Nishimori line is not magnetised with more noise. -/
theorem not_isFerromagneticallyOrdered {p r : ℝ} (hp : 0 < p) (hpr : p < r) (hr : r < 1 / 2)
    (h : ∀ b ≥ 1, ∃ (L : ℕ) (_ : NeZero L), 2 * b + 2 ≤ L ∧ ¬RectTells L p (2 * b) b (1 / 4000)) :
    ¬IsFerromagneticallyOrdered (ToricCode.nishimoriCoupling r) r := by
  obtain ⟨ε, hε, h'⟩ := exists_not_tells hp hpr hr h
  exact not_isFerromagneticallyOrdered_of_not_tells (hp.trans hpr) (by linarith) hε h'

end AdditionalLemmas.RandomBond
