/-
Where the axes and the levels of the handles of a surgery lie.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleModel

/-!
# The ends and the axes of handles

In the handles of a surgery a level point lies in an end only over the same point at the height of
the profile, the cores miss the outgoing end and the cocores the incoming one.

## Main results

* `BordismPresentation.Signature.IsHandleModel.of_left_eq_outMap`, `of_left_eq_inMap`.
* `BordismPresentation.Signature.IsHandleModel.handle_ne_outMap`, `handle_ne_inMap`.
-/

open scoped Manifold ContDiff Topology
open Set Function
open Canon (IsFramedSurgeryGluing coreCircle circleDir norm_mul_circleDir)
open Canon.RokhlinTrace (handleTube)

noncomputable section

namespace BordismPresentation.Signature

open BordismB

/-- Two handle points on the same axis with the same direction and height are equal. -/
theorem eq_of_circleDir_eq {a b : ℂ} (h : circleDir a = circleDir b) (hn : ‖a‖ ^ 2 = ‖b‖ ^ 2) :
    a = b := by
  rw [← norm_mul_circleDir a, ← norm_mul_circleDir b, h,
    (sq_eq_sq₀ (norm_nonneg a) (norm_nonneg b)).1 hn]

/-- A point of a first axis at a negative height over a point of the circle. -/
theorem handleTube_axis {h : ℝ} (hh : h < 0) (z : Circle) :
    handleTube ((√(-h) : ℂ) * z, 0) = ((z, 0), h) := by
  have hs : 0 < √(-h) := Real.sqrt_pos.2 (by linarith)
  have hne : ((√(-h) : ℂ) * z) ≠ 0 := mul_ne_zero (by simp [hs.ne']) (Circle.coe_ne_zero _)
  refine Prod.ext (Prod.ext (Circle.ext ?_) (by simp [handleTube])) ?_
  · show ((circleDir ((√(-h) : ℂ) * z) : Circle) : ℂ) = z
    rw [Canon.circleDir_coe hne, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs, ← mul_assoc, inv_mul_cancel₀ (by simp [hs.ne']), one_mul]
  · show ‖(0 : ℂ)‖ ^ 2 - ‖(√(-h) : ℂ) * z‖ ^ 2 = h
    simp [abs_of_pos hs, Circle.norm_coe, Real.sq_sqrt (show 0 ≤ -h by linarith)]

namespace IsHandleModel

variable {N N' : ClosedOrientedManifold 3} {ι : Type*} {ρ : ℝ → ℝ}
  {τ : ι → Circle × ℂ → N.carrier} {σ : ι → Circle × ℂ → N'.carrier}
  {ψ : N.carrier → N'.carrier} {H : EndCobordism N N'} {left : ℝ × N.carrier → H.carrier}
  {handle : ι → ℂ × ℂ → H.carrier} (hH : IsHandleModel ρ τ σ ψ H left handle)

include hH

/-- The point of a tube off its core is off all cores. -/
theorem tube_notMem (i : ι) {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    τ i q ∉ ⋃ j, coreCircle (τ j) := fun hm => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hm
  exact hH.gluing.notMem_core i j hq hj

/-- An outgoing point on the levels is over the image of the point. -/
theorem of_left_eq_outMap {v t : ℝ} {p : N.carrier} {y : N'.carrier}
    (hp : p ∉ ⋃ i, coreCircle (τ i)) (h : left (v, p) = H.outMap (t, y)) : v = ρ t ∧ y = ψ p := by
  by_cases hy : y ∈ ⋃ i, coreCircle (σ i)
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
    rw [hH.outMap_core] at h
    exact absurd h.symm (hH.handle_ne_left i _ v p (.inl rfl) hp)
  · obtain ⟨p', hp', rfl⟩ := hH.gluing.image_compl.ge hy
    rw [hH.outMap_eq t p' hp'] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hH.injOn_left hp hp' h)
    exact ⟨rfl, rfl⟩

/-- An incoming point on the levels is over the point. -/
theorem of_left_eq_inMap {v t : ℝ} {p y : N.carrier}
    (hp : p ∉ ⋃ i, coreCircle (τ i)) (h : left (v, p) = H.inMap (t, y)) :
    v = -ρ (-t) ∧ y = p := by
  by_cases hy : y ∈ ⋃ i, coreCircle (τ i)
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
    rw [hH.inMap_core] at h
    exact absurd h.symm (hH.handle_ne_left i _ v p (.inr rfl) hp)
  · rw [hH.inMap_eq t y hy] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hH.injOn_left hp hy h)
    exact ⟨rfl, rfl⟩

/-- The core of a handle misses the outgoing end. -/
theorem handle_ne_outMap (i : ι) {x : ℂ × ℂ} (hx : x.2 = 0) (q : ℝ × N'.carrier) :
    handle i x ≠ H.outMap q := fun h => by
  obtain ⟨t, y⟩ := q
  by_cases hy : y ∈ ⋃ i, coreCircle (σ i)
  · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hy
    rw [hH.outMap_core] at h
    obtain ⟨-, h'⟩ := hH.handle_eq_handle _ _ _ _ (.inr hx) h
    rw [h'] at hx
    exact (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hH.profile.pos t)).ne')
      (Circle.coe_ne_zero z)) hx
  · obtain ⟨p, hp, rfl⟩ := hH.gluing.image_compl.ge hy
    rw [hH.outMap_eq t p hp] at h
    exact hH.handle_ne_left i x _ p (.inr hx) hp h

/-- The cocore of a handle misses the incoming end. -/
theorem handle_ne_inMap (i : ι) {x : ℂ × ℂ} (hx : x.1 = 0) (q : ℝ × N.carrier) :
    handle i x ≠ H.inMap q := fun h => by
  obtain ⟨t, y⟩ := q
  by_cases hy : y ∈ ⋃ i, coreCircle (τ i)
  · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hy
    rw [hH.inMap_core] at h
    obtain ⟨-, h'⟩ := hH.handle_eq_handle _ _ _ _ (.inl hx) h
    rw [h'] at hx
    exact (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hH.profile.pos (-t))).ne')
      (Circle.coe_ne_zero z)) hx
  · rw [hH.inMap_eq t y hy] at h
    exact hH.handle_ne_left i x _ y (.inl hx) hy h

end IsHandleModel

end BordismPresentation.Signature
