import Canon.Lemmas.DefectTQFT.Gray.NodeInterpolation
import Canon.Lemmas.DefectTQFT.Gray.PiecewiseAffine

/-!
# Ramps and interpolations on the line

A ramp climbs from `0` to `1` over an interval and is constant outside it; interpolations of
increasing nodes are piecewise affine and strictly increasing.

## Main definitions and results

* `DefectTQFT.ramp l u`, `DefectTQFT.ramp_map`.
* `DefectTQFT.isPiecewiseAffine_nodeMap`, `DefectTQFT.strictMono_nodeMap`.
-/

open Finset

namespace DefectTQFT

/-- The map of the line which is `0` before `l`, `1` after `u` and affine between. -/
noncomputable def ramp (l u x : ℝ) : ℝ := max 0 (min 1 ((x - l) / (u - l)))

/-- A ramp takes values between `0` and `1`. -/
theorem ramp_mem (l u x : ℝ) : ramp l u x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Before its interval a ramp is `0`. -/
theorem ramp_of_le {l u x : ℝ} (h : l < u) (hx : x ≤ l) : ramp l u x = 0 := by
  rw [ramp, max_eq_left]
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- After its interval a ramp is `1`. -/
theorem ramp_of_ge {l u x : ℝ} (h : l < u) (hx : u ≤ x) : ramp l u x = 1 := by
  rw [ramp, min_eq_left, max_eq_right zero_le_one]
  exact (one_le_div (by linarith)).2 (by linarith)

/-- On its interval a ramp is affine. -/
theorem ramp_of_mem {l u x : ℝ} (h : l < u) (hl : l ≤ x) (hu : x ≤ u) :
    ramp l u x = (x - l) / (u - l) := by
  rw [ramp, min_eq_right ((div_le_one (by linarith)).2 (by linarith)),
    max_eq_right (div_nonneg (by linarith) (by linarith))]

/-- A ramp is monotone. -/
theorem monotone_ramp {l u : ℝ} (h : l < u) : Monotone (ramp l u) := fun _ _ hxy =>
  max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) (by linarith)))

/-- A ramp is piecewise affine. -/
theorem isPiecewiseAffine_ramp (l u : ℝ) : IsPiecewiseAffine (ramp l u) :=
  (IsPiecewiseAffine.const (0 : ℝ)).max ((IsPiecewiseAffine.const (1 : ℝ)).min
    (by simpa only [div_eq_mul_inv] using
      (IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const l)).mul_const (u - l)⁻¹))

/-- An increasing map which is affine from one interval onto another respects their ramps. -/
theorem ramp_map {l u l' u' : ℝ} (h : l < u) (h' : l' < u') {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (he : ∀ x, l ≤ x → x ≤ u → ψ x = l' + (u' - l') * ((x - l) / (u - l))) (x : ℝ) :
    ramp l' u' (ψ x) = ramp l u x := by
  have hl : ψ l = l' := by simpa using he l le_rfl h.le
  have hu : ψ u = u' := by
    rw [he u h.le le_rfl, div_self (sub_pos.2 h).ne']
    ring
  rcases le_total x l with hx | hx
  · rw [ramp_of_le h hx, ramp_of_le h' (hl ▸ hψ hx)]
  rcases le_total u x with hx' | hx'
  · rw [ramp_of_ge h hx', ramp_of_ge h' (hu ▸ hψ hx')]
  · rw [ramp_of_mem h hx hx', ramp_of_mem h' (hl ▸ hψ hx) (hu ▸ hψ hx'), he x hx hx',
      add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_pos.2 h').ne']

/-- A finite sum of piecewise affine functions is piecewise affine. -/
theorem IsPiecewiseAffine.finset_sum {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset α) {f : α → E → F}
    (hf : ∀ i ∈ s, IsPiecewiseAffine (f i)) : IsPiecewiseAffine fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPiecewiseAffine.const (E := E) (0 : F)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- Interpolation between nodes is piecewise affine. -/
theorem isPiecewiseAffine_nodeMap (N : ℕ) (c c' : ℕ → ℝ) :
    IsPiecewiseAffine (nodeMap N c c') :=
  IsPiecewiseAffine.id.add (IsPiecewiseAffine.finset_sum _ fun j _ =>
    (((IsPiecewiseAffine.id.max (IsPiecewiseAffine.const (c j))).min
      (IsPiecewiseAffine.const (c (j + 1)))).sub (IsPiecewiseAffine.const (c j))).const_mul _)

/-- Interpolation between increasing nodes is strictly increasing. -/
theorem strictMono_nodeMap {N : ℕ} {c c' : ℕ → ℝ} (hc : ∀ j < N, c j < c (j + 1))
    (hc' : ∀ j < N, c' j < c' (j + 1)) : StrictMono (nodeMap N c c') := by
  intro x y hxy
  set d := fun j => (min (max y (c j)) (c (j + 1)) - c j) - (min (max x (c j)) (c (j + 1)) - c j)
  have hd : ∀ j, 0 ≤ d j := fun j => by
    have := min_le_min (max_le_max hxy.le (le_refl (c j))) (le_refl (c (j + 1)))
    simp only [d]
    linarith
  have hsum : ∑ j ∈ range N, d j ≤ y - x := by
    simp only [d, sum_sub_distrib (f := fun j => min (max y (c j)) (c (j + 1)) - c j)]
    rw [sum_clamp hc y le_rfl, sum_clamp hc x le_rfl]
    rcases max_cases y (c 0) with e | e <;> rcases max_cases x (c 0) with f | f <;>
      rcases min_cases (max y (c 0)) (c N) with g | g <;>
      rcases min_cases (max x (c 0)) (c N) with k | k <;> linarith
  have hdiff : nodeMap N c c' y - nodeMap N c c' x = (y - x - ∑ j ∈ range N, d j) +
      ∑ j ∈ range N, (c' (j + 1) - c' j) / (c (j + 1) - c j) * d j := by
    simp only [nodeMap, sub_mul, one_mul, sum_sub_distrib, d, mul_sub]
    ring
  have hterm : ∀ j ∈ range N, 0 ≤ (c' (j + 1) - c' j) / (c (j + 1) - c j) * d j := fun j hj =>
    mul_nonneg (div_nonneg (sub_pos.2 (hc' j (mem_range.1 hj))).le
      (sub_pos.2 (hc j (mem_range.1 hj))).le) (hd j)
  rcases hsum.lt_or_eq with h | h
  · linarith [sum_nonneg hterm]
  · obtain ⟨j, hj, hj'⟩ : ∃ j ∈ range N, 0 < d j := by
      by_contra hcon
      simp only [not_exists, not_and, not_lt] at hcon
      linarith [sum_nonpos hcon]
    have hpos : 0 < (c' (j + 1) - c' j) / (c (j + 1) - c j) * d j :=
      mul_pos (div_pos (sub_pos.2 (hc' j (mem_range.1 hj)))
        (sub_pos.2 (hc j (mem_range.1 hj)))) hj'
    linarith [sum_pos' hterm ⟨j, hj, hpos⟩]

end DefectTQFT
