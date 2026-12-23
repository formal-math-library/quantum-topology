/-
Two unit circles of the plane that cross in two points, and the homotopies between them.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic

/-!
# Two circles in the plane

The unit circle and its translate by `1` cross in two points.  The translation is a homotopy
between them off every point of real part at least `5 / 2`, and there is no homotopy between them
off the point `3 / 2`, which lies inside the second circle only.

## Main results

* `FloerAnalysis.TwoCircles.velocity_circle`: the velocity of a translate of the unit circle.
* `FloerAnalysis.TwoCircles.isSmoothEmbedding_circle`, `disjoint_range_circle`: translates are
  smoothly embedded, and disjoint when far apart.
* `FloerAnalysis.TwoCircles.ncard_inter`: the two circles meet in two points.
* `FloerAnalysis.TwoCircles.not_exists_homotopy`: no homotopy avoids `3 / 2`.
-/

noncomputable section

namespace FloerAnalysis.TwoCircles

open Set HeegaardFloer
open scoped Real Topology Manifold ContDiff

/-- The unit circle with centre `c`. -/
def circle (c : ℂ) (u : Circle) : ℂ := c + u

/-- A circle as a family of one. -/
def family (c : ℂ) : Fin 1 → Circle → ℂ := fun _ => circle c

/-- The velocity of a circle. -/
theorem velocity_circle (c : ℂ) (s : Circle) :
    velocity (circle c) s = Complex.I * (s : ℂ) := by
  have h : HasDerivAt (fun θ : ℝ => c + (s : ℂ) * Complex.exp (θ * Complex.I))
      ((s : ℂ) * Complex.I) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => Complex.exp (θ * Complex.I)) Complex.I 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp)
    exact (h1.const_mul (s : ℂ)).const_add c
  rw [mul_comm, ← h.deriv]
  simp only [velocity, circle, chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq,
    Circle.coe_mul, Circle.coe_exp]

/-- A translate of the unit circle is smoothly embedded. -/
theorem isSmoothEmbedding_circle (c : ℂ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (circle c) :=
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl)
    (fun u v h => Subtype.ext (by simpa [circle] using h))
    (contMDiff_iff_contDiff.2 <| by
      simp only [circle, Circle.coe_exp]
      exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
    fun s => by
      show velocity (circle c) s ≠ 0
      rw [velocity_circle]
      exact mul_ne_zero Complex.I_ne_zero s.coe_ne_zero

/-- Unit circles with centres more than `2` apart are disjoint. -/
theorem disjoint_range_circle {c c' : ℂ} (h : 2 < ‖c - c'‖) :
    Disjoint (range (circle c)) (range (circle c')) :=
  disjoint_left.2 fun w ⟨u, hu⟩ ⟨v, hv⟩ => by
    have e : c - c' = (v : ℂ) - u := by
      rw [← hv] at hu
      simp only [circle] at hu
      linear_combination hu
    have h2 := norm_sub_le (v : ℂ) u
    rw [Circle.norm_coe, Circle.norm_coe, ← e] at h2
    linarith

/-- The circles about `0` and `1` meet at the parameters with real part `1 / 2`. -/
theorem circle_eq_circle {s t : Circle} (h : circle 0 s = circle 1 t) : (s : ℂ).re = 1 / 2 := by
  have hs := Complex.sq_norm (s : ℂ)
  have ht := Complex.sq_norm (t : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at hs ht
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [circle] at h1 h2
  rw [← h2, show (t : ℂ).re = (s : ℂ).re - 1 by linarith] at ht
  nlinarith

/-- Where the circles about `0` and `1` meet their velocities are independent. -/
theorem im_conj_velocity_ne_zero {s t : Circle} (h : circle 0 s = circle 1 t) :
    ((starRingEnd ℂ) (velocity (circle 0) s) * velocity (circle 1) t).im ≠ 0 := by
  have hr := circle_eq_circle h
  have hs := Complex.sq_norm (s : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply, hr] at hs
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [circle] at h1 h2
  rw [velocity_circle, velocity_circle]
  simp [hr]
  intro h0
  have : (s : ℂ).im = 0 := by rw [← h2] at h0; nlinarith
  rw [this] at hs
  norm_num at hs

/-- The circles about `0` and `1` meet in two points. -/
theorem ncard_inter : (range (circle 0) ∩ range (circle 1)).ncard = 2 := by
  set r : ℝ := Real.sqrt 3 / 2 with hr
  have hr2 : r ^ 2 = 3 / 4 := by rw [hr, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hr0 : 0 < r := by rw [hr]; positivity
  have key : range (circle 0) ∩ range (circle 1) = {(⟨1 / 2, r⟩ : ℂ), ⟨1 / 2, -r⟩} := by
    ext w
    constructor
    · rintro ⟨⟨s, rfl⟩, t, ht⟩
      have h := circle_eq_circle ht.symm
      have hs := Complex.sq_norm (s : ℂ)
      rw [Circle.norm_coe, Complex.normSq_apply, h] at hs
      have : ((s : ℂ).im - r) * ((s : ℂ).im + r) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact Or.inl (Complex.ext (by simp [circle, h]) (by simp [circle]; linarith))
      · exact Or.inr (Complex.ext (by simp [circle, h]) (by simp [circle]; linarith))
    · have mem : ∀ (c w : ℂ), ‖w - c‖ = 1 → w ∈ range (circle c) := fun c w h =>
        ⟨⟨w - c, mem_sphere_zero_iff_norm.2 h⟩, by simp [circle]⟩
      have norm1 : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → ‖(⟨x, y⟩ : ℂ)‖ = 1 := fun x y h => by
        have := Complex.sq_norm (⟨x, y⟩ : ℂ)
        rw [Complex.normSq_apply] at this
        nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]
      rintro (rfl | rfl) <;> refine ⟨mem 0 _ ?_, mem 1 _ ?_⟩
      · rw [sub_zero]; exact norm1 _ _ (by nlinarith)
      · rw [show (⟨1 / 2, r⟩ : ℂ) - 1 = ⟨-(1 / 2), r⟩ by apply Complex.ext <;> norm_num]
        exact norm1 _ _ (by nlinarith)
      · rw [sub_zero]; exact norm1 _ _ (by nlinarith)
      · rw [show (⟨1 / 2, -r⟩ : ℂ) - 1 = ⟨-(1 / 2), -r⟩ by apply Complex.ext <;> norm_num]
        exact norm1 _ _ (by nlinarith)
  rw [key, ncard_pair]
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

/-- A continuous map of the circle to the line takes equal values at some two opposite
points. -/
theorem not_injective_of_continuous {f : Circle → ℝ} (hf : Continuous f) :
    ¬ Function.Injective f := by
  intro hinj
  set g : Circle → ℝ := fun u => f u - f (u * Circle.exp π) with hg
  have hgc : Continuous g := hf.sub (hf.comp (continuous_id.mul continuous_const))
  have hneg : ∀ u, g (u * Circle.exp π) = -g u := fun u => by
    simp only [hg, mul_assoc, ← Circle.exp_add, show π + π = 2 * π by ring, Circle.exp_two_pi,
      mul_one]
    ring
  have hne : ∀ u, g u ≠ 0 := fun u h => by
    have he : u = u * Circle.exp π := hinj (sub_eq_zero.1 h)
    have h1 : Circle.exp π = 1 := by simpa using he.symm
    have := congrArg (fun z : Circle => (z : ℂ).re) h1
    norm_num [Circle.coe_exp] at this
  have hconn : IsPreconnected (univ : Set Circle) := by
    rw [← Circle.exp_surjective.range_eq]
    exact isPreconnected_range Circle.exp.continuous
  rcases lt_or_gt_of_ne (hne 1) with h | h
  · obtain ⟨u, -, hu⟩ := hconn.intermediate_value (mem_univ 1) (mem_univ (1 * Circle.exp π))
      hgc.continuousOn ⟨h.le, by rw [hneg]; linarith⟩
    exact hne u hu
  · obtain ⟨u, -, hu⟩ := hconn.intermediate_value (mem_univ (1 * Circle.exp π)) (mem_univ 1)
      hgc.continuousOn ⟨by rw [hneg]; linarith, h.le⟩
    exact hne u hu

/-- The circle about `0` is not homotopic off `3 / 2` to an injectively parametrised circle
about `1`. -/
theorem not_exists_homotopy {F : unitInterval × Circle → ℂ} (hF : Continuous F)
    (h0 : ∀ u, F (0, u) = circle 0 u) (hinj : Function.Injective fun u => F (1, u))
    (hrange : range (fun u => F (1, u)) = range (circle 1)) : ∃ p, F p = 3 / 2 := by
  by_contra hoff
  push Not at hoff
  have hne : ∀ p, F p - 3 / 2 ≠ 0 := fun p => sub_ne_zero.2 (hoff p)
  let D : C(unitInterval × Circle, Circle) :=
    ⟨fun p => ⟨(F p - 3 / 2) / (‖F p - 3 / 2‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne p))])⟩,
      Continuous.subtype_mk ((hF.sub continuous_const).div
        (Complex.continuous_ofReal.comp (hF.sub continuous_const).norm)
        fun p => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne p))) _⟩
  have hslit : ∀ u : Circle, -(F (0, u) - 3 / 2) ∈ Complex.slitPlane := fun u => by
    refine Or.inl ?_
    have := (Complex.re_le_norm (u : ℂ)).trans (Circle.norm_coe u).le
    rw [h0]
    simp [circle]
    linarith
  let f : C(Circle, ℝ) := ⟨fun u => (-(F (0, u) - 3 / 2)).arg + π,
    (continuous_iff_continuousAt.2 fun u =>
      (Complex.continuousAt_arg (hslit u)).comp (f := fun u => -(F (0, u) - 3 / 2))
        (((hF.comp (continuous_const.prodMk continuous_id)).sub
          continuous_const).neg.continuousAt)).add continuous_const⟩
  have hf : ∀ u, D (0, u) = Circle.exp (f u) := fun u => by
    apply Subtype.ext
    show (F (0, u) - 3 / 2) / (‖F (0, u) - 3 / 2‖ : ℂ) =
      (Circle.exp ((-(F (0, u) - 3 / 2)).arg + π) : ℂ)
    have h := Complex.norm_mul_exp_arg_mul_I (-(F (0, u) - 3 / 2))
    rw [norm_neg] at h
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne _)))]
    linear_combination h
  let H := Circle.isCoveringMap_exp.liftHomotopy D f hf
  have hH : ∀ p, Circle.exp (H p) = D p := fun p =>
    congr_fun (Circle.isCoveringMap_exp.liftPath_lifts _ _ _) p.1
  refine not_injective_of_continuous (f := fun u => H (1, u))
    (H.continuous.comp (continuous_const.prodMk continuous_id)) fun u v huv => hinj ?_
  show F (1, u) = F (1, v)
  have hD : (D (1, u) : ℂ) = D (1, v) := by rw [← hH, ← hH]; exact congrArg _ (congrArg _ huv)
  obtain ⟨s, hs⟩ := hrange.le ⟨u, rfl⟩
  obtain ⟨t, ht⟩ := hrange.le ⟨v, rfl⟩
  change circle 1 s = F (1, u) at hs
  change circle 1 t = F (1, v) at ht
  set w := F (1, u) - 3 / 2 with hw
  set w' := F (1, v) - 3 / 2 with hw'
  change w / (‖w‖ : ℂ) = w' / (‖w'‖ : ℂ) at hD
  have hd : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 (hne _)
  have hd' : (0 : ℝ) < ‖w'‖ := norm_pos_iff.2 (hne _)
  set k : ℝ := ‖w'‖ / ‖w‖ with hk
  have hk0 : 0 < k := div_pos hd' hd
  have hkw : w' = k * w := by
    rw [hk, Complex.ofReal_div]
    rw [div_eq_div_iff (Complex.ofReal_ne_zero.2 hd.ne') (Complex.ofReal_ne_zero.2 hd'.ne')] at hD
    field_simp [Complex.ofReal_ne_zero.2 hd.ne']
    linear_combination -hD
  have es := Complex.sq_norm (s : ℂ)
  have et := Complex.sq_norm (t : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at es et
  have s1 : (s : ℂ).re = w.re + 1 / 2 := by
    rw [hw, ← hs]; simp [circle]; ring
  have s2 : (s : ℂ).im = w.im := by rw [hw, ← hs]; simp [circle]
  have t1 : (t : ℂ).re = k * w.re + 1 / 2 := by
    have := congrArg Complex.re hkw
    rw [hw', ← ht] at this
    simp [circle] at this
    linarith
  have t2 : (t : ℂ).im = k * w.im := by
    have := congrArg Complex.im hkw
    rw [hw', ← ht] at this
    simp [circle] at this
    linarith
  rw [s1, s2] at es
  rw [t1, t2] at et
  have : (k - 1) * ((k + 1) * (w.re * w.re + w.im * w.im) + w.re) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h | h
  · have h1 : k = 1 := by linarith
    rw [h1, Complex.ofReal_one, one_mul] at hkw
    have : w' + 3 / 2 = w + 3 / 2 := by rw [hkw]
    simpa [hw, hw'] using this.symm
  · exfalso
    nlinarith

end FloerAnalysis.TwoCircles
