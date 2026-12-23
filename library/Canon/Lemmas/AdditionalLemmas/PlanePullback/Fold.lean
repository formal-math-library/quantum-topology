import Canon.Lemmas.AdditionalLemmas.PlanePullback.Functor
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Planar functions and the coordinates of a bordism

The values of planar functions go to the box coordinate of any bordism, rising from its first
interval to its last one, or falling from the last one to the first.

## Main results

* `AdditionalLemmas.exists_isFold`: the rising values.
* `AdditionalLemmas.IsFold.flip`: the falling values.
-/

open Set HigherBord AdditionalLemmas.PBordSegal
open scoped ContDiff

namespace AdditionalLemmas

/-- There is a smooth function that rises between given bounds, is below `b` until the time `0` and
above `a` from the time `1` on. -/
theorem exists_contDiff_rise {A B a b : ℝ} (hAB : A < B) (hb : A < b) (ha : a < B) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t, 0 < deriv β t) ∧ (∀ t, A < β t ∧ β t < B) ∧
      (∀ t ≤ 0, β t ≤ b) ∧ ∀ t, 1 ≤ t → a ≤ β t := by
  have hC : 0 < B - A := sub_pos.2 hAB
  have mem : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ x, Real.sigmoid x = r := fun r hr => by
    rwa [← Real.range_sigmoid] at hr
  obtain ⟨x, hx⟩ := mem (min ((b - A) / (B - A)) 2⁻¹)
    ⟨lt_min (div_pos (sub_pos.2 hb) hC) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨y, hy⟩ := mem (max ((a - A) / (B - A)) (2 / 3))
    ⟨lt_max_of_lt_right (by norm_num), max_lt ((div_lt_one hC).2 (by linarith)) (by norm_num)⟩
  have hxy : 0 < y - x := sub_pos.2 <| Real.sigmoid_lt_iff.1 <| by
    rw [hx, hy]
    exact (min_le_right _ _).trans_lt (lt_max_of_lt_right (by norm_num))
  have hd : ∀ t, HasDerivAt (fun t => A + (B - A) * Real.sigmoid (x + t * (y - x)))
      ((B - A) * (Real.sigmoid (x + t * (y - x)) * (1 - Real.sigmoid (x + t * (y - x))) *
        (1 * (y - x)))) t := fun t =>
    (((Real.hasDerivAt_sigmoid _).comp t
      (((hasDerivAt_id t).mul_const (y - x)).const_add x)).const_mul (B - A)).const_add A
  refine ⟨fun t => A + (B - A) * Real.sigmoid (x + t * (y - x)), ?_, fun t => ?_, fun t => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · exact contDiff_const.add (contDiff_const.mul ((contDiff_sigmoid.of_le le_top).comp
      (contDiff_const.add (contDiff_id.mul contDiff_const))))
  · rw [(hd t).deriv]
    have := sub_pos.2 (Real.sigmoid_lt_one (x + t * (y - x)))
    have := Real.sigmoid_pos (x + t * (y - x))
    positivity
  · have h₁ := mul_pos hC (Real.sigmoid_pos (x + t * (y - x)))
    have h₂ := mul_lt_mul_of_pos_left (Real.sigmoid_lt_one (x + t * (y - x))) hC
    constructor <;> linarith
  · have h : Real.sigmoid (x + t * (y - x)) ≤ (b - A) / (B - A) :=
      (Real.sigmoid_le (by nlinarith)).trans (hx.trans_le (min_le_left _ _))
    have := (le_div_iff₀' hC).1 h
    linarith
  · have h : (a - A) / (B - A) ≤ Real.sigmoid (x + t * (y - x)) :=
      ((le_max_left _ _).trans_eq hy.symm).trans (Real.sigmoid_le (by nlinarith))
    have := (div_le_iff₀' hC).1 h
    linarith

variable {N : ℕ} {k : Fin N → ℕ} {J : ∀ i, IntSimplex (k i) 0} {p q : Fin N}

/-- The values of planar functions go to the coordinates of any bordism, rising from its first
interval to its last one. -/
theorem exists_isFold (J : ∀ i, IntSimplex (k i) 0) (p q : Fin N) :
    ∃ β c, IsFold J p q β c ∧ (∀ t, 0 < deriv β t) ∧ (∀ t s, t ≤ 0 → β t ≤ (J p).b 0 s) ∧
      ∀ t s, 1 ≤ t → (J p).a (Fin.last _) s ≤ β t := by
  have e (s : ExtSimplex 0) : .vertex 0 = s := Subsingleton.elim _ _
  obtain ⟨β, hβ, hβ', hJ, h₀, h₁⟩ := exists_contDiff_rise
    ((J p).a_zero_lt_b_last (.vertex 0)) ((J p).lt _ _) ((J p).lt _ _)
  obtain ⟨c, hc⟩ := exists_between ((J q).a_zero_lt_b_last (.vertex 0))
  exact ⟨β, c, ⟨hβ, fun t s => e s ▸ hJ t, fun t s ht => e s ▸ ht.elim
    (fun h => mem_iUnion.2 ⟨0, (hJ t).1.le, h₀ t h⟩)
    fun h => mem_iUnion.2 ⟨Fin.last _, h₁ t h, (hJ t).2.le⟩, fun t => (hβ' t).ne',
    fun s => e s ▸ hc⟩, hβ', fun t s h => e s ▸ h₀ t h, fun t s h => e s ▸ h₁ t h⟩

/-- The values may fall instead. -/
theorem IsFold.flip {l : ℕ} {J : ∀ i, IntSimplex (k i) l} {β : ℝ → ℝ} {c : ℝ}
    (h : IsFold J p q β c) : IsFold J p q (fun t => β (1 - t)) c where
  smooth := h.smooth.comp (contDiff_const.sub contDiff_id)
  box _ := h.box _
  cut t s ht := h.cut _ s (ht.symm.imp (fun h => by linarith) fun h => by linarith)
  deriv_ne_zero t := by
    rw [deriv_comp_const_sub]
    exact neg_ne_zero.2 (h.deriv_ne_zero _)
  level := h.level

end AdditionalLemmas
