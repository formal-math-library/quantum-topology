/-
The order of the coefficients of a series in which the flow of the interactions is triangular.
-/
import Canon.FieldTheory.BV.Quantisation
import Canon.Lemmas.FieldTheory.BV.Localisation

/-!
# The rank of a coefficient

The coefficient at `ħ^i` of degree `k` has weight `2 i + k`; ordered by weight and then by `i`, the
operator `ħ ∂_P` lowers the order strictly and so does the cross contraction with an interaction.

## Main results

* `BVTheory.seriesRank`: the position in this order.
* `BVTheory.hbarShift_congr`: the shift sees only coefficients of lower rank.
* `BVTheory.seriesCross_congr`: cross terms with interactions see only coefficients of lower
  weight.
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- The position of the coefficient at `ħ^a.1` of degree `a.2`, ordered by the weight `2i + k`
and then by `i`. -/
def seriesRank (a : ℕ × ℕ) : ℕ :=
  (2 * a.1 + a.2) * (2 * a.1 + a.2 + 1) + a.1

/-- A lower weight has lower rank. -/
theorem seriesRank_lt_of_weight_lt {a b : ℕ × ℕ} (h : 2 * a.1 + a.2 < 2 * b.1 + b.2) :
    seriesRank a < seriesRank b := by
  simp only [seriesRank]
  set v := 2 * a.1 + a.2
  set w := 2 * b.1 + b.2
  have h1 : (v + 1) * (v + 2) ≤ w * (w + 1) := Nat.mul_le_mul h (Nat.succ_le_succ h)
  have h2 : a.1 ≤ v := by omega
  nlinarith

/-- In one weight the rank is ordered by the power of `ħ`. -/
theorem seriesRank_lt_iff {a b : ℕ × ℕ} : seriesRank a < seriesRank b ↔
    2 * a.1 + a.2 < 2 * b.1 + b.2 ∨ (2 * a.1 + a.2 = 2 * b.1 + b.2 ∧ a.1 < b.1) := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases lt_trichotomy (2 * a.1 + a.2) (2 * b.1 + b.2) with hw | hw | hw
    · exact Or.inl hw
    · exact Or.inr ⟨hw, by simp only [seriesRank, hw] at h; omega⟩
    · exact absurd (seriesRank_lt_of_weight_lt hw) h.not_gt
  · rintro (h | ⟨hw, hi⟩)
    · exact seriesRank_lt_of_weight_lt h
    · simp only [seriesRank, hw]; omega

/-- The rank determines the coefficient. -/
theorem seriesRank_injective : Function.Injective seriesRank := fun a b h => by
  have h1 := seriesRank_lt_iff (a := a) (b := b)
  have h2 := seriesRank_lt_iff (a := b) (b := a)
  simp only [h, lt_irrefl, false_iff, not_or, not_and] at h1 h2
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  refine Prod.ext ?_ ?_ <;> omega

/-- The rank is at least the power of `ħ` and the degree. -/
theorem weight_le_seriesRank (a : ℕ × ℕ) : 2 * a.1 + a.2 ≤ seriesRank a :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)

/-- The shift by an operation of degree `-2` sees only coefficients of lower rank. -/
theorem hbarShift_congr {op : (m : ℕ) → Functional E (2 + m) → Functional E m} {A B : Series E}
    {i m : ℕ} (h : ∀ j l, seriesRank (j, l) < seriesRank (i, m) → A j l = B j l) :
    hbarShift op A i m = hbarShift op B i m := by
  rcases i with _ | i
  · rfl
  · show op m (A i (2 + m)) = op m (B i (2 + m))
    rw [h i (2 + m) (seriesRank_lt_iff.2 (Or.inr ⟨by simp only; omega, by simp only; omega⟩))]

/-- Cross terms with a zero first factor vanish. -/
theorem crossContract_zero_left (K : Kernel E 2) {k l : ℕ} (G : Functional E (1 + l)) :
    crossContract K (0 : Functional E (1 + k)) G = 0 := by
  funext w
  simp [crossContract, tensor]

/-- A coefficient of an interaction either vanishes or has weight at least three or is of
positive order and degree. -/
theorem IsInteraction.eq_zero_or_weight {A : Series E} (hA : IsInteraction A) (i k : ℕ) :
    A i k = 0 ∨ 3 ≤ 2 * i + k := by
  rcases i with _ | i
  · by_cases hk : k < 3
    · exact Or.inl (hA.apply_of_lt k hk)
    · exact Or.inr (by omega)
  · rcases k with _ | k
    · exact Or.inl (hA.apply_zero _)
    · exact Or.inr (by omega)

/-- **Cross terms with an interaction** see only coefficients of lower weight. -/
theorem seriesCross_congr {K : Kernel E 2} {A B B' : Series E} (hA : IsInteraction A) {i m : ℕ}
    (h : ∀ j l, 2 * j + l < 2 * i + m → B j l = B' j l) :
    seriesCross K A B i m = seriesCross K A B' i m := by
  simp only [seriesCross, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [jetCross]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := Finset.mem_antidiagonal.mp p.2
  rw [Finset.mem_antidiagonal] at hq
  rcases hA.eq_zero_or_weight q.1 (1 + p.1.1) with h0 | hw
  · simp only [h0, crossContract_zero_left]
  · rw [h q.2 (1 + p.1.2) (by omega)]

/-- Cross terms with a zero second factor vanish. -/
theorem crossContract_zero_right (K : Kernel E 2) {k l : ℕ} {F : Functional E (1 + k)}
    (hF : IsDistribution F) : crossContract K F (0 : Functional E (1 + l)) = 0 := by
  funext w
  simp only [crossContract, tensor, Pi.zero_apply]
  rw [Finset.sum_eq_zero fun π _ => ?_, mul_zero]
  exact hF.map_zero

/-- Cross terms with an interaction and a series without coefficients of lower weight vanish. -/
theorem seriesCross_eq_zero {K : Kernel E 2} {A B : Series E} (hA : IsInteraction A) {i m : ℕ}
    (h : ∀ j l, 2 * j + l < 2 * i + m → B j l = 0) : seriesCross K A B i m = 0 := by
  rw [seriesCross_congr hA (B' := 0) h]
  funext w
  simp only [seriesCross, jetCross, Finset.sum_apply, Pi.zero_apply,
    crossContract_zero_right K (hA.isDistribution _ _)]
  simp [castFunctional]

end BVTheory
