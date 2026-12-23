/-
A triangle on the torus of two angles between three straight circles.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.PlaneTriangle
import Canon.Lemmas.HeegaardFloer.TorusModel

/-!
# A triangle on the torus

The circles of angle zero of each of the two coordinates and the circle on which the two angles
add up to `π` bound the image of the plane triangle, enlarged `π` times, under the projection of
the plane.  In the coordinate `x + i y` of the two angles their tangent lines are those of the
three lines of the plane triangle, so the boundary angles and the corner angles of a disk between
the circles are those of the plane triangle.

## Main results

* `FloerAnalysis.TorusTriangle.torusDisk`: the triangle, with its corners and edges.
* `FloerAnalysis.TorusTriangle.isBoundaryAngle_plane`: boundary angles go to the plane.
* `FloerAnalysis.TorusTriangle.isTangentVector_antidiagonal`: the tangent line of the third
  circle.
-/

noncomputable section

namespace FloerAnalysis

namespace TorusTriangle

open Complex Metric Set HeegaardFloer HeegaardFloer.PlaneModel HeegaardFloer.ModelDisk
open HeegaardFloer.AngleTorus Filter
open FloerAnalysis.PlaneTriangle
open scoped Real Topology Manifold

/-- The circle of second angle zero. -/
def meridian : Set AngleTorus := {q | q.2 = 1}

/-- The circle of first angle zero. -/
def longitude : Set AngleTorus := {q | q.1 = 1}

/-- The circle on which the two angles add up to `π`. -/
def antidiagonal : Set AngleTorus := {q | q.1 * q.2 = Circle.exp π}

/-- The triangle on the torus, as a map into its first power. -/
def torusDisk : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus) :=
  ⟨fun z _ => proj (π * triangleMap z),
    continuous_pi fun _ => continuous_proj.comp (continuous_const.mul triangleDisk.continuous)⟩

/-- The value of the triangle at a point of the disc. -/
theorem torusDisk_apply (z : closedBall (0 : ℂ) 1) (k : Fin 1) :
    torusDisk z k = proj (π * triangleMap z) := rfl

/-- The corners of the triangle on the torus. -/
theorem torusDisk_corners (z : closedBall (0 : ℂ) 1) :
    ((z : ℂ) = -I → torusDisk z = fun _ => proj 0) ∧
      ((z : ℂ) = I → torusDisk z = fun _ => proj π) ∧
      ((z : ℂ) = -1 → torusDisk z = fun _ => proj (π * I)) := by
  obtain ⟨h0, h1, hI⟩ := triangleMap_corners
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> funext k <;> rw [torusDisk_apply, h]
  · rw [h0, mul_zero]
  · rw [h1, mul_one]
  · rw [hI]

/-- The three edges of the triangle lie on the three circles. -/
theorem torusDisk_mem (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) :
    (0 ≤ (z : ℂ).re → torusDisk z 0 ∈ meridian) ∧
      ((z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im → torusDisk z 0 ∈ antidiagonal) ∧
      ((z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → torusDisk z 0 ∈ longitude) := by
  obtain ⟨h1, h2, h3⟩ := triangleDisk_mem z hz
  refine ⟨fun h => ?_, fun h hi => ?_, fun h hi => ?_⟩
  · have e : (triangleMap z).im = 0 := h1 h
    show Circle.exp (π * triangleMap z : ℂ).im = 1
    rw [im_ofReal_mul, e, mul_zero, Circle.exp_zero]
  · have e : (triangleMap z).re + (triangleMap z).im = 1 := h2 h hi
    show Circle.exp (π * triangleMap z : ℂ).re * Circle.exp (π * triangleMap z : ℂ).im = _
    rw [← Circle.exp_add, re_ofReal_mul, im_ofReal_mul, ← mul_add, e, mul_one]
  · have e : (triangleMap z).re = 0 := h3 h hi
    show Circle.exp (π * triangleMap z : ℂ).re = 1
    rw [re_ofReal_mul, e, mul_zero, Circle.exp_zero]

/-- A tangent vector of the third circle has coordinates with sum zero. -/
theorem add_eq_zero_of_isTangentVector {p : AngleTorus} {τ : ℂ}
    (h : IsTangentVector antidiagonal p τ) : τ.re + τ.im = 0 := by
  obtain ⟨γ, h0, hγ, hc, hd⟩ := h
  have h1 : HasDerivAt (fun t => (chartAt ℂ p (γ t)).re + (chartAt ℂ p (γ t)).im)
      (τ.re + τ.im) 0 :=
    (reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).add (imCLM.hasFDerivAt.comp_hasDerivAt 0 hd)
  have hev : (fun t => (chartAt ℂ p (γ t)).re + (chartAt ℂ p (γ t)).im) =ᶠ[𝓝 0] fun _ => 0 := by
    have hp : (γ 0).1 ∈ (angleChart p.1).source := by
      rw [h0]
      exact self_mem_angleChart_source p.1
    filter_upwards [(AngleTorus.continuous_fst.continuousAt.comp hc).eventually
      ((angleChart p.1).open_source.mem_nhds hp)] with t ht
    have e1 : (γ t).1 * (γ t).2 = p.1 * p.2 := (hγ t).trans (by rw [← h0]; exact (hγ 0).symm)
    have e2 : (γ t).2 / p.2 = ((γ t).1 / p.1)⁻¹ := by
      rw [inv_div, div_eq_div_iff_mul_eq_mul, mul_comm, e1, mul_comm]
    change (chart p (γ t)).re + (chart p (γ t)).im = 0
    rw [chart_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_self,
      add_zero, add_im, mul_im, mul_one, zero_add]
    have h3 := (Complex.mem_slitPlane_iff_arg.1 ((mem_angleChart_source _ _).1 ht)).1
    rw [angleChart_apply, angleChart_apply, e2, Circle.coe_inv, Complex.arg_inv]
    split_ifs with h4
    · exact absurd h4 h3
    · exact add_neg_cancel _
  exact h1.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hev)

/-- The vector `i - 1` is tangent to the third circle at each of its points. -/
theorem isTangentVector_antidiagonal {p : AngleTorus} (hp : p ∈ antidiagonal) :
    IsTangentVector antidiagonal p (I - 1) := by
  refine ⟨fun t => AngleTorus.mk (p.1 * Circle.exp (-t)) (p.2 * Circle.exp t), ?_, fun t => ?_,
    ?_, ?_⟩
  · change AngleTorus.mk (p.1 * Circle.exp (-0)) (p.2 * Circle.exp 0) = p
    rw [neg_zero, Circle.exp_zero, mul_one, mul_one]
    rfl
  · show p.1 * Circle.exp (-t) * (p.2 * Circle.exp t) = Circle.exp π
    rw [mul_mul_mul_comm, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, mul_one]
    exact hp
  · exact (AngleTorus.continuous_mk
      (continuous_const.mul (Circle.exp.continuous.comp continuous_neg))
      (continuous_const.mul Circle.exp.continuous)).continuousAt
  · have hev : (fun t : ℝ => chartAt ℂ p
        (AngleTorus.mk (p.1 * Circle.exp (-t)) (p.2 * Circle.exp t))) =ᶠ[𝓝 0]
          fun t => (t : ℂ) * (I - 1) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos] with t ht
      change chart p _ = _
      rw [chart_apply]
      change ((angleChart p.1 (p.1 * Circle.exp (-t)) : ℝ) : ℂ) +
        ((angleChart p.2 (p.2 * Circle.exp t) : ℝ) : ℂ) * I = _
      rw [angleChart_mul_exp p.1 (θ := -t) (by linarith [ht.2]) (by linarith [ht.1]),
        angleChart_mul_exp p.2 ht.1 ht.2]
      push_cast
      ring
    have hd : HasDerivAt (fun t : ℝ => (t : ℂ) * (I - 1)) (I - 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (I - 1)
    exact hd.congr_of_eventuallyEq hev

/-- A tangent vector of one of the three circles is one of the corresponding line at any of its
points. -/
theorem isTangentVector_plane {p : AngleTorus} {τ : ℂ} :
    (IsTangentVector meridian p τ → ∀ w ∈ horizontal, IsTangentVector horizontal w τ) ∧
      (IsTangentVector longitude p τ → ∀ w ∈ vertical, IsTangentVector vertical w τ) ∧
      (IsTangentVector antidiagonal p τ → ∀ w ∈ oblique, IsTangentVector oblique w τ) := by
  refine ⟨fun h w hw => (isTangentVector_real_iff hw).2
      (TorusModel.im_eq_zero_of_isTangentVector h),
    fun h w hw => (isTangentVector_imag_iff hw).2 (TorusModel.re_eq_zero_of_isTangentVector h),
    fun h w hw => (isTangentVector_oblique_iff hw).2 ⟨τ.im, ?_⟩⟩
  have := add_eq_zero_of_isTangentVector h
  apply Complex.ext <;> simp
  linarith

/-- A boundary angle of a disk in the first power of the torus on the circle `A` is one of a disk
of the plane on the line `L`, when tangent vectors of `A` are tangent to `L` along the arc. -/
theorem isBoundaryAngle_plane {A : Set AngleTorus} {L : Set ℂ}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus)} {v : C(closedBall (0 : ℂ) 1, ℂ)}
    {Ψ : ℂ → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)} {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ}
    (hL : ∀ t ∈ Icc t₀ t₁, v (circlePt t) ∈ L)
    (hAL : ∀ p τ, IsTangentVector A p τ → ∀ w ∈ L, IsTangentVector L w τ)
    (h : IsBoundaryAngle (fun p : Fin 1 → AngleTorus => p) (fun _ => A) u Ψ t₀ t₁ ϑ) :
    IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => L) (planeDisk v) Ψ t₀ t₁ ϑ := by
  obtain ⟨hc, P, τ, D, hD⟩ := h
  refine ⟨hc, fun t _ => v (circlePt t), τ, D, fun t ht => ?_⟩
  obtain ⟨-, hτ, hdet, hD0, hsq⟩ := hD t ht
  refine ⟨?_, fun k => ⟨hL t ht, hAL _ _ (hτ k).2 _ (hL t ht)⟩, ?_, hD0, hsq⟩
  · rw [diskExtension_planeDisk, diskExtension_exp]
  · exact hdet.trans ((TorusModel.det_eq Ψ _ (P t) (τ t)).trans
      (PlaneModel.det_eq Ψ _ _ (τ t)).symm)

/-- A corner angle of two of the circles is one of two lines through a point `w`, when their
tangent vectors are tangent to the lines there. -/
theorem isCornerAngle_plane {A B : Set AngleTorus} {L M : Set ℂ} {x : Fin 1 → AngleTorus} {w : ℂ}
    {Θ : ℝ} (hL : w ∈ L) (hM : w ∈ M)
    (hAL : ∀ p τ, IsTangentVector A p τ → ∀ w ∈ L, IsTangentVector L w τ)
    (hBM : ∀ p τ, IsTangentVector B p τ → ∀ w ∈ M, IsTangentVector M w τ)
    (h : IsCornerAngle (fun p : Fin 1 → AngleTorus => p) (fun _ => A) (fun _ => B) x Θ) :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => L) (fun _ => M) (fun _ => w) Θ := by
  obtain ⟨p, ta, tb, -, hk, hΘ⟩ := h
  refine ⟨fun _ => w, ta, tb, rfl, fun k => ?_, hΘ⟩
  obtain ⟨-, h1, h2, h3, h4⟩ := hk k
  rw [Set.iUnion_const] at h3 ⊢
  exact ⟨hL, hAL _ _ h1 _ hL, h2, hBM _ _ h3 _ hM, h4⟩

end TorusTriangle

end FloerAnalysis
