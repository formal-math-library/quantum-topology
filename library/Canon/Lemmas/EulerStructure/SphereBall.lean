/-
A ball of the 3-sphere outside of which a vector field is kept while its zeros are removed.
-/
import Canon.Lemmas.Manifold.QuaternionFrame
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Removing the zeros of a vector field of the 3-sphere inside a ball

A vector field of the 3-sphere is given by its coefficients in the quaternion frame, a map `c` to
`ℝ³`.  If `c` is continuous and does not vanish at a point `p`, then there are an open embedding
`φ` of `ℝ³` in the sphere and continuous coefficients `c'` without zeros which agree with `c`
outside the ball `φ (B(0, 1))`; the ball contains all the zeros of `c`.

The ball is the complement of a small neighbourhood of `p`, read in the stereographic projection
from `p`; on this neighbourhood the scalar product of `c` with `c p` is more than half of
`‖c p‖ ^ 2`, and `c'` is `c` plus a non-negative multiple of the constant `c p` that vanishes
there and keeps the scalar product with `c p` positive everywhere.
-/

open scoped Manifold ContDiff
open Metric Module Set Topology

namespace Manifold

/-- **Removing the zeros of a field inside a ball.**  For continuous coefficients `c` of a vector
field of the 3-sphere, not zero at a point `p`, there are an open embedding `φ` of `ℝ³` and
continuous coefficients `c'` without zeros which agree with `c` outside `φ (B(0, 1))`, and this
ball contains the zeros of `c`. -/
theorem exists_isOpenEmbedding_ball_of_ne_zero
    {c : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3)} (hc : Continuous c)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : c p ≠ 0) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (c' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3)),
      IsOpenEmbedding φ ∧ Continuous c' ∧ (∀ x, c' x ≠ 0) ∧
        (∀ x, x ∉ φ '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 → c' x = c x) ∧
        ∀ x, c x = 0 → x ∈ φ '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  set N : ℝ := inner ℝ (c p) (c p) with hN
  have hNpos : 0 < N := real_inner_self_pos.2 hp
  set m : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun x => inner ℝ (c x) (c p) with hm
  have hmc : Continuous m := hc.inner continuous_const
  -- the compact set where the field is not close to its value at `p`
  have hK : IsCompact {x | m x ≤ N / 2} := (isClosed_le hmc continuous_const).isCompact
  have hpK : ∀ x ∈ {x | m x ≤ N / 2}, x ∈ (stereographic' 3 p).source := fun x hx => by
    rw [stereographic'_source]
    rintro rfl
    have h1 : m x ≤ N / 2 := hx
    have h2 : m x = N := rfl
    linarith
  obtain ⟨r, hr⟩ := (hK.image_of_continuousOn
    ((stereographic' 3 p).continuousOn.mono hpK)).isBounded.subset_ball 0
  set R : ℝ := max r 1 with hR
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hin : ∀ x, m x ≤ N / 2 → x ∈ (fun v : EuclideanSpace ℝ (Fin 3) =>
      (stereographic' 3 p).symm (R • v)) '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x hx => by
    refine ⟨R⁻¹ • stereographic' 3 p x, ?_, ?_⟩
    · have h1 : ‖stereographic' 3 p x‖ < r := by
        have := hr ⟨x, hx, rfl⟩
        rwa [mem_ball_zero_iff] at this
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hRpos.le,
        inv_mul_lt_iff₀ hRpos, mul_one]
      exact lt_of_lt_of_le h1 (le_max_left _ _)
    · show (stereographic' 3 p).symm (R • R⁻¹ • stereographic' 3 p x) = x
      rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
      exact (stereographic' 3 p).left_inv (hpK x hx)
  refine ⟨fun v => (stereographic' 3 p).symm (R • v),
    fun x => c x + (2 / N * max 0 (N / 2 - m x)) • c p, ?_, ?_, fun x h0 => ?_, fun x hx => ?_,
    fun x hx => hin x ?_⟩
  · exact ((stereographic' 3 p).symm.isOpenEmbedding
      (by rw [OpenPartialHomeomorph.symm_source, stereographic'_target])).comp
        (Homeomorph.smulOfNeZero R hRpos.ne').isOpenEmbedding
  · exact hc.add ((continuous_const.mul
      (continuous_const.max (continuous_const.sub hmc))).smul continuous_const)
  · have h1 : inner ℝ (c x + (2 / N * max 0 (N / 2 - m x)) • c p) (c p) =
        m x + 2 * max 0 (N / 2 - m x) := by
      rw [inner_add_left, inner_smul_left]
      simp only [conj_trivial]
      rw [← hN, mul_right_comm, div_mul_cancel₀ _ hNpos.ne']
    have h0' : c x + (2 / N * max 0 (N / 2 - m x)) • c p = 0 := h0
    rw [h0', inner_zero_left] at h1
    have h2 : 0 ≤ max 0 (N / 2 - m x) := le_max_left _ _
    have h3 : N / 2 - m x ≤ max 0 (N / 2 - m x) := le_max_right _ _
    rcases le_total (N / 2) (m x) with h4 | h4 <;> linarith
  · have h1 : N / 2 < m x := by
      by_contra hle
      exact hx (hin x (not_lt.1 hle))
    show c x + (2 / N * max 0 (N / 2 - m x)) • c p = c x
    rw [max_eq_left (by linarith), mul_zero, zero_smul, add_zero]
  · show inner ℝ (c x) (c p) ≤ N / 2
    rw [hx, inner_zero_left]
    exact (half_pos hNpos).le

end Manifold
