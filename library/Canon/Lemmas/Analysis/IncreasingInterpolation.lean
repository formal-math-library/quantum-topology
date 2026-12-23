/-
Increasing smooth functions through given points.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue

/-!
# Increasing smooth functions through given points

A smooth function on the line whose slope is at least a positive number has a smooth inverse
function. There is such a function through any finite list of points that ascend to the right.

* `IncreasingInterpolation.exists_contDiff_inverse`
* `IncreasingInterpolation.exists_increasing_through`
-/

open Filter Set
open scoped ContDiff

namespace IncreasingInterpolation

theorem strictMono_of_monotone_sub {β : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hm : Monotone fun y => β y - c * y) : StrictMono β := fun x y h => by
  have h1 := hm h.le
  have h2 := mul_lt_mul_of_pos_left h hc
  simp only at h1
  linarith

/-- A smooth function with slope at least `c > 0` has an increasing smooth inverse function. -/
theorem exists_contDiff_inverse {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {c : ℝ} (hc : 0 < c)
    (hm : Monotone fun y => β y - c * y) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ StrictMono α ∧ (∀ y, α (β y) = y) ∧ ∀ y, β (α y) = y := by
  have hs := strictMono_of_monotone_sub hc hm
  have hsurj : Function.Surjective β := by
    refine hβ.continuous.surjective ?_ ?_
    · refine tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun y hy => ?_)
        (tendsto_atTop_add_const_left _ (β 0) (tendsto_id.const_mul_atTop hc))
      have := hm hy
      simp only [mul_zero, sub_zero] at this
      simp only [id]
      linarith
    · refine tendsto_atBot_mono' _ ((eventually_le_atBot 0).mono fun y hy => ?_)
        (tendsto_atBot_add_const_left _ (β 0) (tendsto_id.const_mul_atBot hc))
      have := hm hy
      simp only [mul_zero, sub_zero] at this
      simp only [id]
      linarith
  set e := hs.orderIsoOfSurjective β hsurj
  have hd : ∀ x, HasDerivAt β (deriv β x) x := fun x =>
    (hβ.differentiable (by simp) x).hasDerivAt
  have hpos : ∀ x, deriv β x ≠ 0 := fun x => by
    have h1 : HasDerivAt (fun y => β y - c * y) (deriv β x - c * 1) x :=
      (hd x).sub ((hasDerivAt_id x).const_mul c)
    have h2 := hm.deriv_nonneg (x := x)
    rw [h1.deriv] at h2
    linarith
  exact ⟨e.symm, e.toHomeomorph.contDiff_symm_deriv hpos hd hβ, e.symm.strictMono,
    e.symm_apply_apply, e.apply_symm_apply⟩

/-- An increasing smooth function through a list of ascending points, with any small slope to the
left of the first one. -/
theorem exists_increasing_of_slope : ∀ (l : List (ℝ × ℝ)) (p : ℝ × ℝ),
    (p :: l).Pairwise (fun p q => p.1 < q.1 ∧ p.2 < q.2) → ∃ C > 0, ∀ c ∈ Ioc 0 C, ∃ β : ℝ → ℝ,
      ContDiff ℝ ∞ β ∧ (Monotone fun y => β y - c * y) ∧ (∀ q ∈ p :: l, β q.1 = q.2) ∧
      ∀ y ≤ p.1, β y = p.2 + c * (y - p.1)
  | [], p, _ => by
    refine ⟨1, one_pos, fun c _ => ⟨fun y => p.2 + c * (y - p.1), by fun_prop, fun x y _ => ?_,
      fun q hq => ?_, fun _ _ => rfl⟩⟩
    · simp only
      linarith
    · rw [List.mem_singleton.1 hq]
      simp
  | q :: l, p, h => by
    rw [List.pairwise_cons] at h
    obtain ⟨C, hC, hβ⟩ := exists_increasing_of_slope l q h.2
    obtain ⟨h1, h2⟩ := h.1 q List.mem_cons_self
    have h1' := sub_pos.2 h1
    refine ⟨min C ((q.2 - p.2) / (q.1 - p.1)), lt_min hC (div_pos (sub_pos.2 h2) h1'),
      fun c hc => ?_⟩
    obtain ⟨β, hβ, hm, hβq, hβl⟩ := hβ c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
    have hca := (le_div_iff₀ h1').1 (hc.2.trans (min_le_right _ _))
    set s : ℝ → ℝ := fun y => Real.smoothTransition ((y - p.1) / (q.1 - p.1))
    have hs1 : ∀ y, q.1 ≤ y → s y = 1 := fun y hy =>
      Real.smoothTransition.one_of_one_le ((one_le_div h1').2 (by linarith))
    have hs0 : ∀ y ≤ p.1, s y = 0 := fun y hy =>
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h1'.le)
    have hleft : ∀ y ≤ p.1, β y - (q.2 - p.2 - c * (q.1 - p.1)) * (1 - s y) =
        p.2 + c * (y - p.1) := fun y hy => by
      rw [hs0 y hy, hβl y (hy.trans h1.le)]
      ring
    refine ⟨fun y => β y - (q.2 - p.2 - c * (q.1 - p.1)) * (1 - s y), ?_, fun x y hxy => ?_,
      fun r hr => ?_, hleft⟩
    · exact hβ.sub (contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _))))
    · have h3 := hm hxy
      have h4 : s x ≤ s y := Real.smoothTransition.monotone (by gcongr)
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ q.2 - p.2 - c * (q.1 - p.1) by linarith)
      simp only at h3 ⊢
      linarith
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact (hleft _ le_rfl).trans (by ring)
      · have : q.1 ≤ r.1 := by
          rcases List.mem_cons.1 hr with rfl | hr
          exacts [le_rfl, ((List.pairwise_cons.1 h.2).1 r hr).1.le]
        simp only [hs1 _ this, hβq r hr]
        ring

/-- **An increasing smooth function through ascending points.** -/
theorem exists_increasing_through {l : List (ℝ × ℝ)}
    (h : l.Pairwise fun p q => p.1 < q.1 ∧ p.2 < q.2) : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧
      (∃ c > 0, Monotone fun y => β y - c * y) ∧ ∀ p ∈ l, β p.1 = p.2 := by
  cases l with
  | nil => exact ⟨id, contDiff_id, ⟨1, one_pos, fun x y _ => by simp⟩, by simp⟩
  | cons p l =>
    obtain ⟨C, hC, h⟩ := exists_increasing_of_slope l p h
    obtain ⟨β, hβ, hm, hp, -⟩ := h C ⟨hC, le_rfl⟩
    exact ⟨β, hβ, ⟨C, hC, hm⟩, hp⟩

end IncreasingInterpolation
