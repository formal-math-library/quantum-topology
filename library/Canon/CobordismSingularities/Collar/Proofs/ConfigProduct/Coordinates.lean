import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct
import Canon.CobordismSingularities.Proofs.Excision.SplitCoords

/-!
# The coordinates of products of configurations with a link

Every sequence of coordinates in length `k + 1` is in one way the sum of a moved sequence of the
double of the point datum and a moved sequence of the link, and folding folds the two summands.

## Main results

* `CobordismSingularities.Collar.collarMove_collarBack_add`: the decomposition.
* `CobordismSingularities.Collar.collarBack_collarMove_add`,
  `linkBack_collarMove_add`: the summands are read back.
* `CobordismSingularities.Collar.collarBack_fold`, `linkBack_fold`,
  `fold_collarMove_add`: folding.
-/

open Canon.Bordism CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {k : ℕ}

/-- Placed coordinates are read off where they were placed. -/
theorem moveCoord_comp {ι κ : ℕ → ℕ} (hι : ι.Injective) (v : ℕ → ℝ) :
    moveCoord ι κ v ∘ ι = v ∘ κ :=
  funext fun p ↦ push_apply hι (v ∘ κ) p

/-- The two coordinate maps of a collar are one. -/
theorem wallCoord_eq_collarCoord (k : ℕ) : wallCoord k = collarCoord (k + 1) := by
  funext p
  cases p with
  | zero => rfl
  | succ p => simp only [wallCoord, bodyCoord, collarCoord]; omega

/-- The moved coordinates of the double are those of the collar. -/
theorem range_wallCoord (k : ℕ) : Set.range (wallCoord k) = collarCoords k := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    rcases q with - | q
    · exact Set.mem_insert 0 _
    · exact Set.mem_insert_of_mem _ (wallCoord_succ_mem_stratumCoords le_rfl q)
  · rintro (rfl | h)
    · exact ⟨0, rfl⟩
    · rw [wallCoord_eq_collarCoord, range_collarCoord]
      exact h.elim (fun h ↦ absurd h (by omega)) Or.inr

/-- Moved coordinates vanish off the collar. -/
theorem collarMove_eq_zero (v : ℕ → ℝ) {p : ℕ} (hp : p ∉ collarCoords k) :
    collarMove k v p = 0 :=
  push_apply_of_notMem (range_wallCoord k ▸ hp) _

/-- Coordinates read back vanish off those of the double of the point datum. -/
theorem collarBack_eq_zero (v : ℕ → ℝ) {p : ℕ} (hp : p ∉ stratumCoords (k + 1) k) :
    collarBack k v p = 0 :=
  push_apply_of_notMem (range_bulkCoord k ▸ hp) _

/-- Moving is additive. -/
theorem collarMove_add (v w : ℕ → ℝ) :
    collarMove k (v + w) = collarMove k v + collarMove k w :=
  push_add (wallCoord_injective k) (v ∘ bulkCoord k) (w ∘ bulkCoord k)

/-- Moving commutes with scalars. -/
theorem collarMove_smul (b : ℝ) (v : ℕ → ℝ) : collarMove k (b • v) = b • collarMove k v :=
  push_smul (wallCoord_injective k) b (v ∘ bulkCoord k)

/-- A moved vector of the double of the point datum, as a linear map. -/
def moveVector (n k : ℕ) : Ambient n →ₗ[ℝ] Ambient n where
  toFun e := (collarMove k e.1, e.2)
  map_add' e e' := Prod.ext (collarMove_add e.1 e'.1) rfl
  map_smul' b e := Prod.ext (collarMove_smul b e.1) rfl

/-- **Decomposition.** A sequence is the sum of its moved collar part and its link part. -/
theorem collarMove_collarBack_add (c : ℕ → ℝ) :
    collarMove k (collarBack k c) + linkEmb (k + 1) k (linkBack k c) = c := by
  rw [collarMove, collarBack, moveCoord, moveCoord_comp (bulkCoord_injective k)]
  simp only [linkBack, wallCoord_eq_collarCoord]
  exact push_collarCoord_add_linkEmb k c

/-- The collar part of a sum is read back. -/
theorem collarBack_collarMove_add {v : ℕ → ℝ}
    (hv : ∀ p ∉ stratumCoords (k + 1) k, v p = 0) (u : ℕ → ℝ) :
    collarBack k (collarMove k v + linkEmb (k + 1) k u) = v := by
  have h := (eq_and_eq_of_add_eq k (w := v ∘ bulkCoord k) (u := u)
    (v := collarMove k v + linkEmb (k + 1) k u)
    (by rw [collarMove, moveCoord, wallCoord_eq_collarCoord])).1
  rw [← wallCoord_eq_collarCoord] at h
  rw [collarBack, moveCoord, h]
  funext p
  by_cases hp : p ∈ Set.range (bulkCoord k)
  · obtain ⟨q, rfl⟩ := hp
    exact push_apply (bulkCoord_injective k) _ q
  · rw [push_apply_of_notMem hp, hv p (range_bulkCoord k ▸ hp)]

/-- The link part of a sum is read back. -/
theorem linkBack_collarMove_add (v u : ℕ → ℝ) :
    linkBack k (collarMove k v + linkEmb (k + 1) k u) = u :=
  (eq_and_eq_of_add_eq k (w := v ∘ bulkCoord k)
    (by rw [collarMove, moveCoord, wallCoord_eq_collarCoord])).2

/-- Moved coordinates are read back. -/
theorem collarBack_collarMove {v : ℕ → ℝ} (hv : ∀ p ∉ stratumCoords (k + 1) k, v p = 0) :
    collarBack k (collarMove k v) = v := by
  have h : linkEmb (k + 1) k 0 = 0 := push_zero (linkCoord_injective k.le_succ)
  simpa [h] using collarBack_collarMove_add hv 0

/-- Moved coordinates of a point are equal only for equal points of the double. -/
theorem collarMove_injOn :
    Set.InjOn (collarMove k) {v | ∀ p ∉ stratumCoords (k + 1) k, v p = 0} :=
  fun v hv w hw e ↦ by rw [← collarBack_collarMove hv, e, collarBack_collarMove hw]

/-- Reading back the collar part commutes with folding. -/
theorem collarBack_fold {j : ℕ} (hj : j ≤ k) (c : ℕ → ℝ) :
    collarBack k (fold (k + 1 - j) c) = fold 1 (collarBack k c) := by
  funext p
  by_cases hp : p ∈ Set.range (bulkCoord k)
  · obtain ⟨q, rfl⟩ := hp
    simp only [collarBack, moveCoord, push_apply (bulkCoord_injective k), fold,
      Function.comp_apply]
    rcases q with - | q
    · simp [wallCoord, bulkCoord, show 0 < k + 1 - j by omega]
    · have h : ¬ wallCoord k (q + 1) < k + 1 - j := by
        have : k ≤ bodyCoord k q := Nat.le_add_right _ _
        simp only [wallCoord]
        omega
      simp [h, bulkCoord, bulkBody]
  · simp [collarBack, moveCoord, fold, push_apply_of_notMem hp]

/-- Reading back the link part commutes with folding. -/
theorem linkBack_fold {j : ℕ} (c : ℕ → ℝ) :
    linkBack k (fold (k + 1 - j) c) = fold (k - j) (linkBack k c) := by
  funext p
  rcases lt_or_ge p k with hp | hp
  · simp only [linkBack, Function.comp_apply, fold, linkCoord_of_lt hp,
      show k + 1 - k = 1 by omega]
    exact if_congr (by omega) rfl rfl
  · simp only [linkBack, Function.comp_apply, fold, linkCoord_of_le hp]
    rw [if_neg (by omega), if_neg (by omega)]

/-- A sum is folded by folding its summands. -/
theorem fold_collarMove_add {j : ℕ} (hj : j ≤ k) {v : ℕ → ℝ}
    (hv : ∀ p ∉ stratumCoords (k + 1) k, v p = 0) (u : ℕ → ℝ) :
    fold (k + 1 - j) (collarMove k v + linkEmb (k + 1) k u) =
      collarMove k (fold 1 v) + linkEmb (k + 1) k (fold (k - j) u) := by
  set c := collarMove k v + linkEmb (k + 1) k u
  rw [← collarMove_collarBack_add (fold (k + 1 - j) c), collarBack_fold hj, linkBack_fold,
    collarBack_collarMove_add hv, linkBack_collarMove_add]

/-- Moving a point of the top stratum keeps it in the coordinates of that stratum. -/
theorem collarMove_eq_zero_of_notMem_top {v : ℕ → ℝ} (hv : v 0 = 0) {p : ℕ}
    (hp : p ∉ stratumCoords (k + 1) (k + 1)) : collarMove k v p = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact (push_apply (wallCoord_injective k) (v ∘ bulkCoord k) 0).trans hv
  · exact collarMove_eq_zero v fun h ↦ h.elim hp0 hp

end CobordismSingularities.Collar
