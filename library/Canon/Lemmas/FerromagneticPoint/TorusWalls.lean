/-
No order of the walls beyond the point where rectangles tell.
-/
import Canon.Lemmas.FerromagneticPoint.NishimoriOrder
import Canon.Lemmas.FerromagneticPoint.RingWall
import Canon.Lemmas.FerromagneticPoint.Staircase
import Canon.Lemmas.FerromagneticPoint.UndecidedWall

/-!
# No order of the walls beyond the point where rectangles tell

If no rectangle twice as long as high tells its left side from its right side, then with a little
more noise there are walls around infinitely many tori that cost hardly anything.  So the
random-bond Ising model on the Nishimori line is not ordered there.

## Main results

* `AdditionalLemmas.RandomBond.exists_forall_le_wallError`: the error of the boundary conditions.
* `AdditionalLemmas.RandomBond.not_isDomainWallOrdered`: no order.
-/

open Filter
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

variable {p r : ℝ}

/-- **Cheap walls around the torus.** If no rectangle tells, then with more noise the error of the
boundary conditions does not tend to zero. -/
theorem exists_forall_le_wallError (hp : 0 < p) (hpr : p < r) (hr : r < 1 / 2)
    (h : ∀ b ≥ 1, ∃ (L : ℕ) (_ : NeZero L), 2 * b + 2 ≤ L ∧
      ¬RectTells L p (2 * b) b (1 / 4000)) :
    ∃ κ > 0, ∀ n₀ : ℕ, ∃ n ≥ n₀, κ ≤ wallError (n + 2) r := by
  obtain ⟨κ, hκ, key⟩ := exists_forall_isRoomRing hp hpr hr h 4
  refine ⟨κ ^ 2 / (κ + 1), by positivity, fun n₀ => ?_⟩
  obtain ⟨M, hM, key⟩ := key (n₀ + 1)
  exact ⟨32 * M - 2, by omega, le_wallError ⟨hp.trans hpr, by linarith⟩ hκ
    (k := ![1, 1]) (fun h => by simpa using congrFun h 0)
    (key _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (isRoomRing_stair (by omega)) fun _ => .inl rfl)⟩

/-- **No order.** If no rectangle tells, then with more noise the model is not ordered. -/
theorem not_isDomainWallOrdered (hp : 0 < p) (hpr : p < r) (hr : r < 1 / 2)
    (h : ∀ b ≥ 1, ∃ (L : ℕ) (_ : NeZero L), 2 * b + 2 ≤ L ∧
      ¬RectTells L p (2 * b) b (1 / 4000)) : ¬ToricCode.IsDomainWallOrdered r := fun h' => by
  replace h' := (isNishimoriOrdered_iff_tendsto (hp.trans hpr) (by linarith)).1 h'
  obtain ⟨κ, hκ, key⟩ := exists_forall_le_wallError hp hpr hr h
  obtain ⟨n₀, hn₀⟩ := (h'.eventually_lt_const hκ).exists_forall_of_atTop
  obtain ⟨n, hn, hκn⟩ := key n₀
  exact (hn₀ n hn).not_ge hκn

end AdditionalLemmas.RandomBond
