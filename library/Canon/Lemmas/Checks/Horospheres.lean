/-
Horospheres are the limits of spheres whose radius tends to infinity.
-/
import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.Hyperbolic.CuspModel

/-!
# Horospheres as limits of spheres

Let `γ` be a complete geodesic of hyperbolic 3-space, run through at unit speed. The sphere of
radius `s` about `γ s` passes through `γ 0`. As `s` tends to infinity these spheres tend to the
set of the points `p` with `dist p (γ s) - s → 0`, the horosphere through `γ 0` about the end of
`γ`. The horospheres of the library, which are given by matrices, are exactly these limits.

## Main results

* `Checks.Horospheres.exists_smul_axisPoint`: the complete geodesics are the images of the
  vertical line over `0`.
* `Checks.Horospheres.exists_eq_horosphere_iff`: the horospheres are the limits of spheres.
* `Checks.Horospheres.abs_lt_dist`: a horosphere is orthogonal to the lines through its centre. It
  touches every sphere about a point of such a line that passes through its point on this line.
-/

open Filter Topology Matrix

namespace Checks.Horospheres

open Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.Geodesic

/-- The distances of a point from the points of the vertical line over `0`, compared with the
parameter, tend to minus the logarithm of the height of the point. -/
theorem tendsto_dist_axisPoint (p : UpperHalfSpace) :
    Tendsto (fun s => dist p (axisPoint s) - s) atTop (𝓝 (-Real.log p.t)) := by
  have ht := p.t_pos
  have h1 : ∀ s, Real.exp (dist p (axisPoint s) - s) =
      (Complex.normSq p.z + p.t ^ 2) / p.t * (Real.exp (-s) * Real.exp (-s)) + p.t⁻¹ -
        Real.exp (-dist p (axisPoint s) - s) := by
    intro s
    have h := cosh_dist p (axisPoint s)
    rw [Real.cosh_eq] at h
    simp only [axisPoint, mk_z, mk_t, sub_zero] at h ⊢
    have hs := Real.exp_pos s
    rw [sub_eq_add_neg _ s, sub_eq_add_neg _ s, Real.exp_add, Real.exp_add, Real.exp_neg s]
    field_simp at h ⊢
    linear_combination h
  have h2 : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h3 : Tendsto (fun s => Real.exp (-dist p (axisPoint s) - s)) atTop (𝓝 0) :=
    squeeze_zero (fun s => (Real.exp_pos _).le)
      (fun s => Real.exp_le_exp.2 (by linarith [dist_nonneg (x := p) (y := axisPoint s)])) h2
  have h4 : Tendsto (fun s => Real.exp (dist p (axisPoint s) - s)) atTop (𝓝 p.t⁻¹) := by
    simp_rw [h1]
    simpa using (((h2.mul h2).const_mul _).add_const _).sub h3
  simpa [Real.log_inv] using h4.log (inv_pos.2 ht).ne'

/-- A point lies on the horosphere with coordinate `g` exactly when it lies on the limit of the
spheres through `g • (0, 1)` about the points `g • (0, e ^ s)`. -/
theorem mem_horosphere_iff_tendsto (g : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    p ∈ horosphere g ↔ Tendsto (fun s => dist p (g • axisPoint s) - s) atTop (𝓝 0) := by
  have h : (fun s => dist p (g • axisPoint s) - s) = fun s => dist (g⁻¹ • p) (axisPoint s) - s := by
    funext s
    rw [← dist_smul g (g⁻¹ • p), smul_inv_smul]
  have h1 := tendsto_dist_axisPoint (g⁻¹ • p)
  rw [h]
  constructor
  · rintro ⟨q, hq, rfl⟩
    change q.t = 1 at hq
    simpa [hq] using tendsto_dist_axisPoint q
  · intro h2
    refine ⟨g⁻¹ • p, ?_, smul_inv_smul g p⟩
    have h3 := neg_eq_zero.1 (tendsto_nhds_unique h1 h2)
    exact Real.eq_one_of_pos_of_log_eq_zero (g⁻¹ • p).t_pos h3

/-- Every complete geodesic, run through at unit speed, is the image of the vertical line over `0`
under a Möbius transformation. -/
theorem exists_smul_axisPoint {γ : ℝ → UpperHalfSpace} (hγ : Isometry γ) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ, ∀ s, γ s = g • axisPoint s := by
  obtain ⟨g, hg⟩ := exists_range_eq_image_axis_of_isometry hγ
  have h1 : ∀ s, ∃ r, γ s = g • axisPoint r := by
    intro s
    obtain ⟨q, hq, h⟩ := hg ▸ Set.mem_range_self s
    rw [← range_axisPoint] at hq
    obtain ⟨r, rfl⟩ := hq
    exact ⟨r, h.symm⟩
  choose f hf using h1
  have h2 : ∀ s s', |f s - f s'| = |s - s'| := fun s s' => by
    rw [← dist_axisPoint, ← dist_smul g, ← hf, ← hf, hγ.dist_eq, Real.dist_eq]
  have hdil : ∀ a s : ℝ, dilationMatrix (Real.exp a) (Real.exp_pos a) • axisPoint s =
      axisPoint (a + s) := fun a s => UpperHalfSpace.ext
    (by rw [dilationMatrix_smul_z]; exact mul_zero _)
    (by rw [dilationMatrix_smul_t]; exact (Real.exp_add a s).symm)
  have hsq : ∀ s s', (f s - f s') ^ 2 = (s - s') ^ 2 := fun s s' => by
    rw [← sq_abs, h2, sq_abs]
  have h01 : f 1 - f 0 = 1 ∨ f 1 - f 0 = -1 := by
    have := hsq 1 0
    rw [sub_zero, one_pow, sq] at this
    exact mul_self_eq_one_iff.1 this
  rcases h01 with h01 | h01
  · refine ⟨g * dilationMatrix (Real.exp (f 0)) (Real.exp_pos _), fun s => ?_⟩
    have h3 : f s = f 0 + s := by nlinarith [hsq s 0, hsq s 1]
    rw [mul_smul, hdil, ← h3, hf]
  · obtain ⟨w, h00, h11, h10⟩ : ∃ w : SpecialLinearGroup (Fin 2) ℂ,
        w 0 0 = 0 ∧ w 1 1 = 0 ∧ w 1 0 = 1 :=
      ⟨⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩, rfl, rfl, rfl⟩
    have hw : ∀ s, w • axisPoint s = axisPoint (-s) := by
      refine fun s => UpperHalfSpace.ext ?_ ?_
      · rw [smul_z_of_z_eq_zero w (p := axisPoint s) rfl]
        simp [h00, h11, axisPoint]
      · rw [smul_t_of_z_eq_zero w (p := axisPoint s) rfl]
        simp [h10, h11, axisPoint, Real.exp_neg, sq]
    refine ⟨g * dilationMatrix (Real.exp (f 0)) (Real.exp_pos _) * w, fun s => ?_⟩
    have h3 : f s = f 0 + -s := by nlinarith [hsq s 0, hsq s 1]
    rw [mul_smul, mul_smul, hw, hdil, ← h3, hf]

/-- **Horospheres are the limits of spheres.** A set of points of hyperbolic 3-space is a
horosphere exactly when it is, for a complete geodesic `γ` of unit speed, the limit as `s` tends to
infinity of the spheres through `γ 0` about the points `γ s`. -/
theorem exists_eq_horosphere_iff (A : Set UpperHalfSpace) :
    (∃ g, A = horosphere g) ↔ ∃ γ : ℝ → UpperHalfSpace, Isometry γ ∧
      A = {p | Tendsto (fun s => dist p (γ s) - s) atTop (𝓝 0)} := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fun s => g • axisPoint s, Isometry.of_dist_eq fun s s' => ?_,
      Set.ext fun p => mem_horosphere_iff_tendsto g p⟩
    rw [dist_smul, dist_axisPoint, Real.dist_eq]
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨g, hg⟩ := exists_smul_axisPoint hγ
    refine ⟨g, Set.ext fun p => ?_⟩
    rw [mem_horosphere_iff_tendsto]
    simp_rw [← hg]
    rfl

/-- **A horosphere is orthogonal to the lines through its centre.** The points `g • (b, e ^ s)` run
at unit speed through such a line, which meets the horosphere at `s = 0`. All other points of the
horosphere lie outside the ball of radius `|s|` about the point with parameter `s`. -/
theorem abs_lt_dist (g : SpecialLinearGroup (Fin 2) ℂ) (b : ℂ) (s : ℝ) {p : UpperHalfSpace}
    (hp : p ∈ horosphere g) (hne : p ≠ g • mk b 1 one_pos) :
    |s| < dist p (g • mk b (Real.exp s) (Real.exp_pos s)) := by
  obtain ⟨q, hq, rfl⟩ := hp
  change q.t = 1 at hq
  have hz : q.z - b ≠ 0 := fun h => hne (congrArg (g • ·) (UpperHalfSpace.ext (sub_eq_zero.1 h) hq))
  have h1 := Complex.normSq_pos.2 hz
  have hs := Real.exp_pos s
  rw [dist_smul, ← abs_of_nonneg (dist_nonneg (x := q)), ← Real.cosh_lt_cosh, cosh_dist, hq,
    Real.cosh_eq, Real.exp_neg]
  simp only [mk_z, mk_t]
  rw [← sub_pos]
  have h2 : 1 + (Complex.normSq (q.z - b) + (1 - Real.exp s) ^ 2) / (2 * 1 * Real.exp s) -
      (Real.exp s + (Real.exp s)⁻¹) / 2 = Complex.normSq (q.z - b) / (2 * Real.exp s) := by
    field_simp
    ring
  rw [h2]
  positivity

end Checks.Horospheres
