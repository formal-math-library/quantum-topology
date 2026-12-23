/-
Homeomorphisms supported in the slabs over the handles.
-/
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.Lemmas.FiniteTypeFoundations.StandardSurface

/-!
# The slabs of the handles

In the slab of a handle the stretched coordinate is within `1/2` of its centre; in units of
`1/240` it is within `120`.  A homeomorphism of the model slab fixed outside it, repeated in each
slab, is a homeomorphism of space.

## Main definitions

* `FiniteTypeFoundations.Clasp.chart`: the coordinates of a slab in units of `1/240`.

## Main results

* `FiniteTypeFoundations.Clasp.exists_slabLift`.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

variable {g : ℕ}

/-- The coordinates of the slab of handle `i`, in units of `1/240`. -/
def chart (i : Fin g) : Space ≃ₜ ℝ × ℝ × ℝ where
  toFun q := (240 * handleCoord g i q, 240 * q 1, 240 * q 2)
  invFun p := handlePoint i (p.1 / 240) (p.2.1 / 240) (p.2.2 / 240)
  left_inv q := by simp [mul_div_cancel_left₀, handlePoint_handleCoord]
  right_inv p := by
    obtain ⟨X, y, z⟩ := p
    dsimp only
    rw [handleCoord_handlePoint, sub_self, add_zero]
    simp [handlePoint, mul_div_cancel₀]
  continuous_toFun := by unfold handleCoord; fun_prop
  continuous_invFun := by unfold handlePoint; fun_prop

theorem chart_apply (i : Fin g) (q : Space) :
    chart i q = (240 * handleCoord g i q, 240 * q 1, 240 * q 2) := rfl

/-- A point strictly inside a slab is outside the others. -/
theorem le_abs_chart_of_ne {i j : Fin g} (hij : i ≠ j) {q : Space}
    (h : |(chart i q).1| ≤ 120) : 120 ≤ |(chart j q).1| := by
  simp only [chart_apply, abs_mul, abs_of_pos (show (0 : ℝ) < 240 by norm_num)] at h ⊢
  linarith [one_le_abs_handleCoord_add hij q]

/-- A map of the model slab repeated in the slabs. -/
def slabMap (φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (g : ℕ) (q : Space) : Space :=
  q + ∑ i : Fin g, ((chart i).symm (φ (chart i q)) - q)

theorem slabMap_eq {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hφ : ∀ p, 120 ≤ |p.1| → φ p = p) {i : Fin g}
    {q : Space} (h : |(chart i q).1| ≤ 120) : slabMap φ g q = (chart i).symm (φ (chart i q)) := by
  rw [slabMap, Finset.sum_eq_single i (fun j _ hj => by
    rw [hφ _ (le_abs_chart_of_ne hj.symm h), Homeomorph.symm_apply_apply, sub_self])
    (fun hi => absurd (Finset.mem_univ i) hi), add_sub_cancel]

theorem slabMap_of_far {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : Space}
    (h : ∀ i : Fin g, φ (chart i q) = chart i q) : slabMap φ g q = q := by
  simp [slabMap, h]

theorem slabMap_slabMap {φ φ' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hφ : ∀ p, 120 ≤ |p.1| → φ p = p)
    (hφ' : ∀ p, 120 ≤ |p.1| → φ' p = p) (hinv : ∀ p, φ' (φ p) = p) (q : Space) :
    slabMap φ' g (slabMap φ g q) = q := by
  by_cases h : ∃ i : Fin g, |(chart i q).1| ≤ 120
  · obtain ⟨i, hi⟩ := h
    have hi' : |(φ (chart i q)).1| ≤ 120 := by
      by_contra hc
      have e := hφ' _ (not_le.1 hc).le
      rw [hinv] at e
      exact hc (e ▸ hi)
    rw [slabMap_eq hφ hi, slabMap_eq hφ' (i := i) (by rw [Homeomorph.apply_symm_apply]; exact hi'),
      Homeomorph.apply_symm_apply, hinv, Homeomorph.symm_apply_apply]
  · rw [not_exists] at h
    rw [slabMap_of_far fun i => hφ _ (not_le.1 (h i)).le,
      slabMap_of_far fun i => hφ' _ (not_le.1 (h i)).le]

/-- **Lifting to all slabs.** -/
theorem exists_slabLift (g : ℕ) (φ : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ))
    (hφ : ∀ p, 120 ≤ |p.1| → φ p = p) :
    ∃ Φ : Space ≃ₜ Space,
      (∀ (i : Fin g) q, |(chart i q).1| ≤ 120 →
        |(chart i (Φ q)).1| ≤ 120 ∧ chart i (Φ q) = φ (chart i q)) ∧
      ∀ q, (∀ i : Fin g, φ (chart i q) = chart i q) → Φ q = q := by
  have hφ' : ∀ p, 120 ≤ |p.1| → φ.symm p = p := fun p hp =>
    (Homeomorph.symm_apply_eq φ).2 (hφ p hp).symm
  have hc : ∀ ψ : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ), Continuous (slabMap ψ g) := fun ψ => by
    unfold slabMap
    exact continuous_id.add (continuous_finsetSum _ fun i _ =>
      ((chart i).symm.continuous.comp (ψ.continuous.comp (chart i).continuous)).sub continuous_id)
  refine ⟨{ toFun := slabMap φ g
            invFun := slabMap φ.symm g
            left_inv := slabMap_slabMap hφ hφ' φ.symm_apply_apply
            right_inv := slabMap_slabMap hφ' hφ φ.apply_symm_apply
            continuous_toFun := hc φ
            continuous_invFun := hc φ.symm }, fun i q hi => ?_, fun q h => slabMap_of_far h⟩
  have e : chart i (slabMap φ g q) = φ (chart i q) := by
    rw [slabMap_eq hφ hi, Homeomorph.apply_symm_apply]
  refine ⟨?_, e⟩
  show |(chart i (slabMap φ g q)).1| ≤ 120
  rw [e]
  by_contra hc'
  rw [φ.injective (hφ _ (not_le.1 hc').le)] at hc'
  exact hc' hi

end Clasp

end FiniteTypeFoundations

end
