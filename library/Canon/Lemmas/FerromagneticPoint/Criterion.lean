/-
The finite-size criterion for order on the Nishimori line.
-/
import Canon.Lemmas.FerromagneticPoint.NishimoriOrder
import Canon.Lemmas.FerromagneticPoint.Ring
import Canon.Lemmas.FerromagneticPoint.Segments
import Canon.ToricCode.RandomBond.FerromagneticPoint

/-!
# The finite-size criterion

If the noisy bonds in one rectangle twice as long as high tell its left side from its right side
well enough, then the random-bond Ising model on the Nishimori line is ordered, both in the sense of
the boundary conditions and in the sense of the magnetisation.

## Main results

* `ComparisonTheorems.RandomBond.isNishimoriOrdered_of_rectTells`: boundary conditions.
* `ComparisonTheorems.RandomBond.isFerromagneticallyOrdered_of_rectTells`: magnetisation.
-/

open Filter

namespace ComparisonTheorems.RandomBond

variable {q : ℝ} {b : ℕ}

/-- **The finite-size criterion for the boundary conditions.** -/
theorem isNishimoriOrdered_of_rectTells (hq : 0 < q) (hq' : q < 1) (hb : 1 ≤ b)
    (h : ∀ (L : ℕ) [NeZero L], 2 * b + 2 ≤ L → RectTells L q (2 * b) b (1 / 4000)) :
    ToricCode.IsDomainWallOrdered q :=
  (isNishimoriOrdered_iff_tendsto hq hq').2 (tendsto_wallError ⟨hq, hq'⟩ hb h)

/-- **The finite-size criterion for the magnetisation.** -/
theorem isFerromagneticallyOrdered_of_rectTells (hq : 0 < q) (hq' : q < 1 / 2) (hb : 1 ≤ b)
    (h : ∀ (L : ℕ) [NeZero L], 2 * b + 2 ≤ L → RectTells L q (2 * b) b (1 / 4000)) :
    IsFerromagneticallyOrdered (ToricCode.nishimoriCoupling q) q := fun h0 => by
  obtain ⟨c, hc, N, hN⟩ := exists_le_meanSquaredMagnetisation hq hq' hb h
  obtain ⟨n, hn, hn'⟩ := ((h0.eventually_lt_const hc).and (eventually_ge_atTop N)).exists
  exact hn.not_ge (hN n hn')

end ComparisonTheorems.RandomBond
