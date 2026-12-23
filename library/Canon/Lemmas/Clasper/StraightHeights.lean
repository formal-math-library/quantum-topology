/-
Vertical string links that are straight without rising at unit speed.
-/
import Canon.Clasper.StringLinkMonoid
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Straight strings with bent heights

* `Clasper.exists_isVerticalStringLink_const_height_ne`: constant horizontal parts with heights
  that are not the identity form a vertical string link.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- Over any points there is a string link whose strands stay over their points and are not at
height `1 / 2` at the parameter `1 / 2`. -/
theorem exists_isVerticalStringLink_const_height_ne (x : Fin n ↪ I.interior S) :
    ∃ h : ℝ → ℝ, h (1 / 2) ≠ 1 / 2 ∧
      IsVerticalStringLink I x (fun i _ => (x i : S)) fun _ => h := by
  let φ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hd : ContDiff ℝ ∞ (φ : ℝ → ℝ) := φ.contDiff
  obtain ⟨C, hC⟩ := (hd.continuous_deriv (by simp)).bounded_above_of_compact_support
    φ.hasCompactSupport.deriv
  set c : ℝ := (2 * (|C| + 1))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  let h : ℝ → ℝ := fun s => s + c * φ s
  have hh : ContDiff ℝ ∞ h := contDiff_id.add (contDiff_const.mul hd)
  have hder : ∀ s, 0 < deriv h s := fun s => by
    have e : deriv h s = 1 + c * deriv (φ : ℝ → ℝ) s :=
      ((hasDerivAt_id s).add
        (((hd.differentiable (by simp)) s).hasDerivAt.const_mul c)).deriv
    have h1 : |deriv (φ : ℝ → ℝ) s| ≤ |C| + 1 := by
      have := (Real.norm_eq_abs _ ▸ hC s).trans (le_abs_self C)
      linarith
    have h2 : c * (|C| + 1) = 1 / 2 := by rw [hc]; field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hc0.le
    have h4 := mul_le_mul_of_nonneg_left (neg_abs_le (deriv (φ : ℝ → ℝ) s)) hc0.le
    rw [e]
    linarith
  have hmono : StrictMono h := strictMono_of_deriv_pos hder
  have hout : ∀ s : ℝ, s ≤ 1 / 4 ∨ 1 - 1 / 4 ≤ s → h s = s := fun s hs => by
    have : φ.rOut ≤ dist s (1 / 2) := by
      rw [Real.dist_eq]
      rcases hs with hs | hs
      · exact le_trans (show (1 / 4 : ℝ) ≤ -(s - 1 / 2) by linarith) (neg_le_abs _)
      · exact le_trans (show (1 / 4 : ℝ) ≤ s - 1 / 2 by linarith) (le_abs_self _)
    simp [h, φ.zero_of_le_dist this]
  refine ⟨h, ?_, fun i => contMDiff_const, fun _ => hh, ⟨1 / 4, by norm_num,
    fun i t ht => ⟨rfl, hout t ht⟩⟩, fun i t => (x i).2, fun i t h0 h1 => ?_,
    fun i t => Or.inr (hder t).ne', fun i j t t' hs ht => ?_⟩
  · have : φ (1 / 2 : ℝ) = 1 := φ.one_of_mem_closedBall (by simp [φ.rIn_pos.le])
    simp only [h, this, ne_eq, mul_one]
    linarith
  · have e0 := hout 0 (Or.inl (by norm_num))
    have e1 := hout 1 (Or.inr (by norm_num))
    exact ⟨e0 ▸ hmono h0, e1 ▸ hmono h1⟩
  · exact ⟨x.injective (Subtype.ext hs), hmono.injective ht⟩

end Clasper

end
