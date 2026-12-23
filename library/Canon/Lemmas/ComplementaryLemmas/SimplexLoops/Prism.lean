/-
Two maps from a prism to a simplex.
-/
import Canon.Lemmas.ComplementaryLemmas.SimplexLoops.Basic
import Canon.Lemmas.ComplementaryLemmas.TotTower.Obstruction

/-!
# Maps from a prism to a simplex

The prism `I × Δᵐ` maps onto the simplex `Δᵐ⁺¹` as a cone, with one end of `I` going to the vertex
`0`, and also by cutting the first barycentric coordinate in two. Both maps are bijective inside.

## Main definitions

* `ComplementaryLemmas.conePrism`: the map `(t, z) ↦ (1 - t, t z₀, …, t zₘ)`.
* `ComplementaryLemmas.splitPrism`: the map `(t, z) ↦ (t z₀, (1 - t) z₀, z₁, …, zₘ)`.
-/

open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas

variable {m : ℕ}

/-- The prism over `Δᵐ` as a cone: `(t, z) ↦ (1 - t, t z₀, …, t zₘ)`. -/
def conePrism (m : ℕ) : C(I × stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (m + 2))) where
  toFun p := ⟨Fin.cons (1 - p.1 : ℝ) fun j => p.1 * p.2 j, fun i => by
    induction i using Fin.cases with
    | zero => exact sub_nonneg.2 p.1.2.2
    | succ j => exact mul_nonneg p.1.2.1 (p.2.2.1 j), by
    have h : ∑ j, p.2 j = 1 := stdSimplex.sum_eq_one p.2
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [← Finset.mul_sum, h]
    ring⟩
  continuous_toFun := by
    have h (j : Fin (m + 1)) : Continuous fun p : I × stdSimplex ℝ (Fin (m + 1)) => p.2 j :=
      (continuous_coordinate j).comp continuous_snd
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    induction i using Fin.cases with
    | zero => exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    | succ j => exact (continuous_subtype_val.comp continuous_fst).mul (h j)

/-- The first coordinate of a point of the cone. -/
theorem conePrism_zero (p : I × stdSimplex ℝ (Fin (m + 1))) : conePrism m p 0 = 1 - p.1 := rfl

/-- The other coordinates of a point of the cone. -/
theorem conePrism_succ (p : I × stdSimplex ℝ (Fin (m + 1))) (j : Fin (m + 1)) :
    conePrism m p j.succ = p.1 * p.2 j := rfl

/-- The cone map is a prism map. -/
theorem isPrism_conePrism (m : ℕ) : IsPrism (conePrism m) where
  surjective w := by
    let t : I := ⟨1 - w 0, sub_nonneg.2 (stdSimplex.le_one w 0),
      sub_le_self _ (stdSimplex.zero_le w 0)⟩
    have hs : ∑ j : Fin (m + 1), w j.succ = t := by
      have h : ∑ j, w j = 1 := stdSimplex.sum_eq_one w
      rw [Fin.sum_univ_succ] at h
      exact eq_sub_of_add_eq' h
    rcases eq_or_ne (t : ℝ) 0 with ht | ht
    · refine ⟨(t, stdSimplex.vertex 0), stdSimplex.ext (funext fun i => ?_)⟩
      induction i using Fin.cases with
      | zero => exact sub_sub_cancel _ _
      | succ j =>
        refine ((conePrism_succ _ j).trans (by rw [ht, zero_mul])).trans ?_
        exact ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => stdSimplex.zero_le w _).1
          (hs.trans ht) j (Finset.mem_univ j)).symm
    · refine ⟨(t, ⟨fun j => w j.succ / t, fun j => div_nonneg (stdSimplex.zero_le w _) t.2.1, ?_⟩),
        stdSimplex.ext (funext fun i => ?_)⟩
      · rw [← Finset.sum_div, hs, div_self ht]
      · induction i using Fin.cases with
        | zero => exact sub_sub_cancel _ _
        | succ j => exact mul_div_cancel₀ _ ht
  boundary_iff p := by
    constructor
    · rintro ⟨i, hi⟩
      induction i using Fin.cases with
      | zero => exact Or.inr (Or.inl (Subtype.ext (sub_eq_zero.1 hi).symm))
      | succ j => exact (mul_eq_zero.1 hi).imp (fun h => Subtype.ext h) fun h => Or.inr ⟨j, h⟩
    · rintro (h | h | ⟨j, h⟩)
      · exact ⟨1, (conePrism_succ p 0).trans (by rw [h]; exact zero_mul _)⟩
      · exact ⟨0, (conePrism_zero p).trans (by rw [h]; exact sub_self _)⟩
      · exact ⟨j.succ, (conePrism_succ p j).trans (by rw [h, mul_zero])⟩
  eq_or p p' h := by
    have ht : p.1 = p'.1 := Subtype.ext (sub_right_injective (congrArg (fun w => w 0) h))
    rcases eq_or_ne (p.1 : ℝ) 0 with h₀ | h₀
    · exact Or.inr ⟨1, (conePrism_succ p 0).trans (by rw [h₀, zero_mul])⟩
    · refine Or.inl (Prod.ext ht (stdSimplex.ext (funext fun j => mul_left_cancel₀ h₀ ?_)))
      have h₁ : p.1 * p.2 j = p'.1 * p'.2 j := congrArg (fun w => w j.succ) h
      rw [h₁, ht]

/-- The map `(t, z) ↦ (t z₀, (1 - t) z₀, z₁, …, zₘ)` from the prism over `Δᵐ` to `Δᵐ⁺¹`. -/
def splitPrism (m : ℕ) : C(I × stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (m + 2))) where
  toFun p := ⟨Fin.cons (p.1 * p.2 0) (Fin.cons ((1 - p.1) * p.2 0) fun j : Fin m => p.2 j.succ), by
    intro i
    induction i using Fin.cases with
    | zero => exact mul_nonneg p.1.2.1 (p.2.2.1 0)
    | succ j =>
      induction j using Fin.cases with
      | zero => exact mul_nonneg (sub_nonneg.2 p.1.2.2) (p.2.2.1 0)
      | succ k => exact p.2.2.1 k.succ, by
    have h : ∑ j, p.2 j = 1 := stdSimplex.sum_eq_one p.2
    rw [Fin.sum_univ_succ] at h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    linear_combination h⟩
  continuous_toFun := by
    have h (j : Fin (m + 1)) : Continuous fun p : I × stdSimplex ℝ (Fin (m + 1)) => p.2 j :=
      (continuous_coordinate j).comp continuous_snd
    have ht : Continuous fun p : I × stdSimplex ℝ (Fin (m + 1)) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    induction i using Fin.cases with
    | zero => exact ht.mul (h 0)
    | succ j =>
      induction j using Fin.cases with
      | zero => exact (continuous_const.sub ht).mul (h 0)
      | succ k => exact h k.succ

/-- The first coordinate of the image of a point. -/
theorem splitPrism_zero (p : I × stdSimplex ℝ (Fin (m + 1))) :
    splitPrism m p 0 = p.1 * p.2 0 := rfl

/-- The second coordinate of the image of a point. -/
theorem splitPrism_one (p : I × stdSimplex ℝ (Fin (m + 1))) :
    splitPrism m p 1 = (1 - p.1) * p.2 0 := rfl

/-- The splitting map is a prism map. -/
theorem isPrism_splitPrism (m : ℕ) : IsPrism (splitPrism m) where
  surjective w := by
    have h₀ : 0 ≤ w 0 := stdSimplex.zero_le w 0
    have h₁ : 0 ≤ w 1 := stdSimplex.zero_le w 1
    let z : stdSimplex ℝ (Fin (m + 1)) := ⟨Fin.cons (w 0 + w 1) fun j : Fin m => w j.succ.succ, by
      intro i
      induction i using Fin.cases with
      | zero => exact add_nonneg h₀ h₁
      | succ j => exact stdSimplex.zero_le w _, by
      have h : ∑ j, w j = 1 := stdSimplex.sum_eq_one w
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc] at h
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      exact h⟩
    rcases (add_nonneg h₀ h₁).eq_or_lt with h | h
    · have h₀' : w 0 = 0 := le_antisymm (h ▸ le_add_of_nonneg_right h₁) h₀
      have h₁' : w 1 = 0 := le_antisymm (h ▸ le_add_of_nonneg_left h₀) h₁
      refine ⟨(0, z), stdSimplex.ext (funext fun i => ?_)⟩
      induction i using Fin.cases with
      | zero => exact (zero_mul _).trans h₀'.symm
      | succ j =>
        induction j using Fin.cases with
        | zero =>
          exact (congrArg ((1 - ((0 : I) : ℝ)) * ·) h.symm).trans ((mul_zero _).trans h₁'.symm)
        | succ k => rfl
    · refine ⟨(⟨w 0 / (w 0 + w 1), div_nonneg h₀ h.le,
        (div_le_one h).2 (le_add_of_nonneg_right h₁)⟩, z), stdSimplex.ext (funext fun i => ?_)⟩
      induction i using Fin.cases with
      | zero => exact div_mul_cancel₀ _ h.ne'
      | succ j =>
        induction j using Fin.cases with
        | zero =>
          show (1 - w 0 / (w 0 + w 1)) * (w 0 + w 1) = w 1
          rw [sub_mul, div_mul_cancel₀ _ h.ne', one_mul, add_sub_cancel_left]
        | succ k => rfl
  boundary_iff p := by
    constructor
    · rintro ⟨i, hi⟩
      induction i using Fin.cases with
      | zero => exact (mul_eq_zero.1 hi).imp (fun h => Subtype.ext h) fun h => Or.inr ⟨0, h⟩
      | succ j =>
        induction j using Fin.cases with
        | zero => exact Or.inr ((mul_eq_zero.1 hi).imp (fun h => Subtype.ext (sub_eq_zero.1 h).symm)
            fun h => ⟨0, h⟩)
        | succ k => exact Or.inr (Or.inr ⟨k.succ, hi⟩)
    · rintro (h | h | ⟨j, h⟩)
      · exact ⟨0, (splitPrism_zero p).trans (by rw [h]; exact zero_mul _)⟩
      · exact ⟨1, (splitPrism_one p).trans (by rw [h, Set.Icc.coe_one, sub_self, zero_mul])⟩
      · induction j using Fin.cases with
        | zero => exact ⟨0, (splitPrism_zero p).trans (by rw [h, mul_zero])⟩
        | succ k => exact ⟨k.succ.succ, h⟩
  eq_or p p' h := by
    have hw (i : Fin (m + 2)) : splitPrism m p i = splitPrism m p' i := congrArg (fun w => w i) h
    have hs (x : I × stdSimplex ℝ (Fin (m + 1))) : splitPrism m x 0 + splitPrism m x 1 = x.2 0 := by
      rw [splitPrism_zero, splitPrism_one]
      ring
    have hz : p.2 = p'.2 := stdSimplex.ext (funext fun j => by
      induction j using Fin.cases with
      | zero => rw [← hs p, hw 0, hw 1, hs p']
      | succ k => exact hw k.succ.succ)
    rcases eq_or_ne (p.2 0) 0 with h₀ | h₀
    · exact Or.inr ⟨0, (splitPrism_zero p).trans (by rw [h₀, mul_zero])⟩
    · refine Or.inl (Prod.ext (Subtype.ext (mul_right_cancel₀ h₀ ?_)) hz)
      have h₁ : p.1 * p.2 0 = p'.1 * p'.2 0 := hw 0
      rw [h₁, hz]

end ComplementaryLemmas
