/-
Heegaard diagrams of the three-sphere whose circles are not smooth or not in general position.
-/
import Canon.Lemmas.HeegaardFloer.CliffordFrame
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.Manifold3.PointedCliffordBasepoint
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Mathlib.Topology.TietzeExtension

/-!
# Pointed diagrams whose circles are not smooth and transverse

Three pointed Heegaard diagrams of genus one on the Clifford torus of the unit sphere of `ℝ⁴`, with
one lower and one upper circle which meet in one point.  In each of them one thing is missing for
smooth circles in general position, and everything else holds.

## Main results

* `ComplementaryLemmas.HeegaardSurface.exists_tangent_circles`: two smooth circles with the same tangent at
  the common point, where each of them passes from one side of the other to the other side.
* `ComplementaryLemmas.HeegaardSurface.exists_stopped_lower_circle`,
  `ComplementaryLemmas.HeegaardSurface.exists_stopped_upper_circle`: two circles which cross with a sign,
  one of which is smooth while the other is run with a stop.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology HeegaardFloer Manifold3

namespace ComplementaryLemmas.HeegaardSurface

/-! ### A circle run with a stop -/

/-- The angle `θ - sin θ` increases strictly with `θ`. -/
theorem strictMono_id_sub_sin : StrictMono fun θ : ℝ => θ - Real.sin θ := by
  intro a b hab
  have hd : 0 < (b - a) / 2 := by linarith
  have h2 : |Real.sin ((b - a) / 2)| < (b - a) / 2 := by
    have := Real.abs_sin_lt_abs hd.ne'
    rwa [abs_of_pos hd] at this
  have h3 : |Real.sin ((b - a) / 2) * Real.cos ((b + a) / 2)| ≤ |Real.sin ((b - a) / 2)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h4 := (abs_le.1 (h3.trans h2.le)).2
  have h5 := Real.sin_sub_sin b a
  have h6 := le_abs_self (Real.sin ((b - a) / 2) * Real.cos ((b + a) / 2))
  change a - Real.sin a < b - Real.sin b
  linarith

/-- The map `u ↦ u exp (-i Im u)` of the circle sends the angle `θ` to `θ - sin θ`. -/
theorem stop_exp (θ : ℝ) :
    Circle.exp θ * Circle.exp (-((Circle.exp θ : Circle) : ℂ).im) =
      Circle.exp (θ - Real.sin θ) := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sub_eq_add_neg, Circle.exp_add]

/-- The map `u ↦ u exp (-i Im u)`, which sends the angle `θ` to `θ - sin θ`, is a homeomorphism of
the circle. -/
theorem exists_homeomorph_stop :
    ∃ σ : Circle ≃ₜ Circle, ∀ u, σ u = u * Circle.exp (-(u : ℂ).im) := by
  have hc : Continuous fun u : Circle => u * Circle.exp (-(u : ℂ).im) :=
    continuous_id.mul (Circle.exp.continuous.comp
      (Complex.continuous_im.comp continuous_subtype_val).neg)
  have hi : Function.Injective fun u : Circle => u * Circle.exp (-(u : ℂ).im) := by
    intro u v h
    obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = u := ⟨_, Circle.exp_arg u⟩
    obtain ⟨b, rfl⟩ : ∃ b, Circle.exp b = v := ⟨_, Circle.exp_arg v⟩
    simp only [stop_exp] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    refine Circle.exp_eq_exp.2 ⟨m, strictMono_id_sub_sin.injective ?_⟩
    rw [Real.sin_add_int_mul_two_pi]
    linarith
  have hs : Function.Surjective fun u : Circle => u * Circle.exp (-(u : ℂ).im) := by
    intro v
    obtain ⟨b, rfl⟩ : ∃ b, Circle.exp b = v := ⟨_, Circle.exp_arg v⟩
    have hcont : Continuous fun θ : ℝ => θ - Real.sin θ :=
      continuous_id.sub Real.continuous_sin
    obtain ⟨a, -, ha⟩ := intermediate_value_Icc (a := b - 1) (b := b + 1) (by linarith)
      hcont.continuousOn (show b ∈ Icc _ _ from
        ⟨by linarith [Real.neg_one_le_sin (b - 1)], by linarith [Real.sin_le_one (b + 1)]⟩)
    exact ⟨Circle.exp a, by simp only [stop_exp]; rw [← ha]⟩
  exact ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hi, hs⟩), fun u => rfl⟩

/-! ### A turn of the sphere -/

/-- The point of `ℝ⁴` whose first two coordinates are those of `x` turned by the angle `k`. -/
private noncomputable def turned (k : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos k * x 0 - Real.sin k * x 1, Real.sin k * x 0 + Real.cos k * x 1, x 2, x 3]

private theorem norm_turned (k : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ‖turned k x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  change (Real.cos k * x 0 - Real.sin k * x 1) ^ 2 + (Real.sin k * x 0 + Real.cos k * x 1) ^ 2 +
    x 2 ^ 2 + x 3 ^ 2 = _
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq k

private theorem turned_turned (k : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    turned (-k) (turned k x) = x := by
  have h := Real.sin_sq_add_cos_sq k
  ext i
  fin_cases i
  · change Real.cos (-k) * (Real.cos k * x 0 - Real.sin k * x 1) -
      Real.sin (-k) * (Real.sin k * x 0 + Real.cos k * x 1) = x 0
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination x 0 * h
  · change Real.sin (-k) * (Real.cos k * x 0 - Real.sin k * x 1) +
      Real.cos (-k) * (Real.sin k * x 0 + Real.cos k * x 1) = x 1
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination x 1 * h
  · rfl
  · rfl

/-- Turning the first two coordinates of a point of the unit sphere of `ℝ⁴` by an angle which
depends continuously on the last two coordinates is a homeomorphism of the sphere. -/
theorem exists_homeomorph_turn (K : C(ℂ, ℝ)) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∀ x, (Φ x : EuclideanSpace ℝ (Fin 4)) =
        !₂[Real.cos (K ⟨x.1 2, x.1 3⟩) * x.1 0 - Real.sin (K ⟨x.1 2, x.1 3⟩) * x.1 1,
          Real.sin (K ⟨x.1 2, x.1 3⟩) * x.1 0 + Real.cos (K ⟨x.1 2, x.1 3⟩) * x.1 1,
          x.1 2, x.1 3] := by
  have hcoord : ∀ i : Fin 4, Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 i := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
  have hpair : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (⟨x.1 2, x.1 3⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp ((hcoord 2).prodMk (hcoord 3))
  have hcont : ∀ L : C(ℂ, ℝ), Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (⟨turned (L ⟨x.1 2, x.1 3⟩) x.1, mem_sphere_zero_iff_norm.2
        ((norm_turned _ _).trans (mem_sphere_zero_iff_norm.1 x.2))⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    intro L
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    have hc := Real.continuous_cos.comp (L.continuous.comp hpair)
    have hs := Real.continuous_sin.comp (L.continuous.comp hpair)
    fin_cases i
    · exact (hc.mul (hcoord 0)).sub (hs.mul (hcoord 1))
    · exact (hs.mul (hcoord 0)).add (hc.mul (hcoord 1))
    · exact hcoord 2
    · exact hcoord 3
  refine ⟨⟨⟨_, _, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩, hcont K, hcont (-K)⟩,
    fun x => rfl⟩
  · exact turned_turned (K ⟨x.1 2, x.1 3⟩) x.1
  · have h := turned_turned (-K ⟨x.1 2, x.1 3⟩) x.1
    rw [neg_neg] at h
    exact h

/-- **A shear of the Clifford torus.** For a continuous real function `h` on the circle there is a
homeomorphism of the unit sphere of `ℝ⁴` which maps each of the two standard solid tori onto itself
and turns the first angle of the point `(u, v) / √2` of the Clifford torus by `h v`. -/
theorem exists_homeomorph_cliffordShear (h : C(Circle, ℝ)) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Φ '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∧
      Φ '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} ∧
      ∀ u v, Φ (cliffordLower v u) = cliffordLower v (u * Circle.exp (h v)) := by
  have h2 : (√2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  have hc : Continuous fun v : Circle => (v : ℂ) / √2 := continuous_subtype_val.div_const _
  have he : IsClosedEmbedding fun v : Circle => (v : ℂ) / √2 :=
    hc.isClosedEmbedding fun v v' hv => Circle.ext ((div_left_inj' h2).1 hv)
  obtain ⟨K, hK⟩ := h.exists_extension' he
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_turn K
  have h01 : ∀ x, (Φ x).1 0 ^ 2 + (Φ x).1 1 ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := fun x => by
    rw [hΦ]
    change (Real.cos (K ⟨x.1 2, x.1 3⟩) * x.1 0 - Real.sin (K ⟨x.1 2, x.1 3⟩) * x.1 1) ^ 2 +
      (Real.sin (K ⟨x.1 2, x.1 3⟩) * x.1 0 + Real.cos (K ⟨x.1 2, x.1 3⟩) * x.1 1) ^ 2 = _
    linear_combination (x.1 0 ^ 2 + x.1 1 ^ 2) * Real.sin_sq_add_cos_sq (K ⟨x.1 2, x.1 3⟩)
  have h23 : ∀ x, (Φ x).1 2 ^ 2 + (Φ x).1 3 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 := fun x => by
    rw [hΦ]
    rfl
  refine ⟨Φ, ?_, ?_, fun u v => Subtype.ext ?_⟩
  · rw [Φ.image_eq_preimage_symm]
    ext x
    have e1 := h01 (Φ.symm x)
    have e2 := h23 (Φ.symm x)
    rw [Φ.apply_symm_apply] at e1 e2
    simp only [mem_preimage, mem_ofPred_eq, e1, e2]
  · rw [Φ.image_eq_preimage_symm]
    ext x
    have e1 := h01 (Φ.symm x)
    have e2 := h23 (Φ.symm x)
    rw [Φ.apply_symm_apply] at e1 e2
    simp only [mem_preimage, mem_ofPred_eq, e1, e2]
  · have hv : K ⟨(v : ℂ).re / √2, (v : ℂ).im / √2⟩ = h v := by
      rw [← congrFun hK v, Function.comp_apply]
      congr 1
      apply Complex.ext <;> simp
    rw [hΦ, coe_cliffordLower, coe_cliffordLower]
    ext i
    fin_cases i
    · change Real.cos (K ⟨(v : ℂ).re / √2, (v : ℂ).im / √2⟩) * ((u : ℂ).re / √2) -
        Real.sin (K ⟨(v : ℂ).re / √2, (v : ℂ).im / √2⟩) * ((u : ℂ).im / √2) =
          ((u * Circle.exp (h v) : Circle) : ℂ).re / √2
      rw [hv, Circle.coe_mul, Complex.mul_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      ring
    · change Real.sin (K ⟨(v : ℂ).re / √2, (v : ℂ).im / √2⟩) * ((u : ℂ).re / √2) +
        Real.cos (K ⟨(v : ℂ).re / √2, (v : ℂ).im / √2⟩) * ((u : ℂ).im / √2) =
          ((u * Circle.exp (h v) : Circle) : ℂ).im / √2
      rw [hv, Circle.coe_mul, Complex.mul_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      ring
    · rfl
    · rfl

/-! ### The diagram -/

/-- **Circles that cross and are tangent.** On the Clifford torus of the unit sphere of `ℝ⁴` there
are two smooth circles which form, with a basepoint and the two standard solid tori, a pointed
Heegaard diagram of genus one; at their only common point, the circles pass from one side of each
other to the other side and have the same tangent, so they do not cross there with a sign. -/
theorem exists_tangent_circles :
    ∃ (ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s t : Circle),
      (∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
        !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2]) ∧
      IsPointedHeegaardDiagram 1 1
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} α β w ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i)) ∧
      (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β j)) ∧
      α 0 s = β 0 t ∧
      ∀ ε, ¬ IsHeegaardCrossing (Manifold.sphereOrientation 3)
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
        (α 0) (β 0) s t ε := by
  obtain ⟨σ, hσ⟩ := exists_homeomorph_stop
  have hσ1 : σ 1 = 1 := by simp [hσ]
  -- the angle by which the shear turns, as a function of the second angle
  let h : C(Circle, ℝ) := ⟨fun v => ((σ.symm (v / Circle.exp π) : Circle) : ℂ).im,
    Complex.continuous_im.comp (continuous_subtype_val.comp
      (σ.symm.continuous.comp (continuous_id.div_const _)))⟩
  have hh : ∀ u, h (Circle.exp π * σ u) = (u : ℂ).im := fun u => by
    change ((σ.symm (Circle.exp π * σ u / Circle.exp π) : Circle) : ℂ).im = _
    rw [mul_div_cancel_left, σ.symm_apply_apply]
  obtain ⟨Φ, hΦ1, hΦ2, hΦ⟩ := exists_homeomorph_cliffordShear h
  obtain ⟨w, hw⟩ := exists_clifford_basepoint
  -- the standard diagram
  have hα : ∀ (i : Fin 1) u, (cliffordLower (Circle.exp π) u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0] := fun _ u => by
    rw [coe_cliffordLower, circle_exp_pi_re, circle_exp_pi_im, zero_div]
  have hβ : ∀ (i : Fin 1) u, (cliffordUpper (Circle.exp π) u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2] := fun _ u => by
    rw [coe_cliffordUpper, circle_exp_pi_re, circle_exp_pi_im, zero_div]
  have hd := isPointedHeegaardDiagram_clifford_sphere
    (α := fun _ => cliffordLower (Circle.exp π)) (β := fun _ => cliffordUpper (Circle.exp π))
    hα hβ hw
  -- the sheared diagram
  obtain ⟨d1, d2, d3⟩ := isPointedHeegaardDiagram_one_iff.1 hd
  have d1' := d1.image Φ
  rw [hΦ1, hΦ2] at d1'
  have hd' := (isPointedHeegaardDiagram_one_iff (w := fun _ => Φ w)).2 ⟨d1', fun p hp => by
      rw [circleSet_comp, circleSet_comp, ← image_inter Φ.injective] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨c, hc⟩ := d2 q hq
      have h1 : ∃ c, IsCrossingChart _ _ _ (Φ q) c := ⟨_, hc.imageChart Φ.isEmbedding⟩
      rw [image_inter Φ.injective, hΦ1, hΦ2] at h1
      rwa [circleSet_comp, circleSet_comp], by
      rw [circleSet_comp, circleSet_comp, ← hΦ1, ← hΦ2, ← image_inter Φ.injective, ← image_union,
        ← image_sdiff Φ.injective]
      exact mem_image_of_mem Φ d3⟩
  -- the two curves on the torus of two angles
  let ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p => cliffordLower p.2 p.1
  have hι : ∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2] :=
    fun u v => coe_cliffordLower v u
  let b : Circle → AngleTorus := fun u =>
    AngleTorus.mk (Circle.exp π * Circle.exp (u : ℂ).im) (Circle.exp π * σ u)
  have hb : ∀ θ : ℝ, b (Circle.exp θ) = AngleTorus.proj
      (((π + Real.sin θ : ℝ) : ℂ) + ((π + (θ - Real.sin θ) : ℝ) : ℂ) * Complex.I) := fun θ => by
    change AngleTorus.mk _ _ = _
    rw [AngleTorus.proj_ofReal_add, hσ, stop_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      Circle.exp_add, Circle.exp_add]
  have hbΦ : ∀ u, ι (b u) = Φ (cliffordUpper (Circle.exp π) (Circle.exp π * σ u)) := fun u => by
    change cliffordLower _ _ = Φ (cliffordLower _ _)
    rw [hΦ, hh]
    rfl
  have haΦ : ∀ u, cliffordLower (Circle.exp π) u = Φ (cliffordLower (Circle.exp π) u) := fun u => by
    have h1 := hh 1
    rw [hσ1, mul_one, Circle.coe_one, Complex.one_im] at h1
    rw [hΦ, h1, Circle.exp_zero, mul_one]
  let ρ : Circle ≃ₜ Circle := σ.trans (Homeomorph.mulLeft (Circle.exp π))
  have hbe : IsEmbedding fun u => ι (b u) := by
    have h1 := (hd'.upper_isEmbedding 0).comp ρ.isEmbedding
    rwa [show ((Φ ∘ cliffordUpper (Circle.exp π)) ∘ ρ) = fun u => ι (b u) from
      funext fun u => (hbΦ u).symm] at h1
  obtain ⟨hs1, hs2⟩ := AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq hι
  have hvb : ∀ θ₀ : ℝ, deriv (fun θ : ℝ => chartAt ℂ (b (Circle.exp θ₀))
      (b (Circle.exp θ₀ * Circle.exp θ))) 0 =
        ((Real.cos θ₀ : ℝ) : ℂ) + ((1 - Real.cos θ₀ : ℝ) : ℂ) * Complex.I := fun θ₀ => by
    refine AngleTorus.deriv_chartAt_of_eq_proj (fun θ => by rw [← Circle.exp_add, hb]) ?_
    have h0 : HasDerivAt (fun θ : ℝ => θ₀ + θ) 1 0 := (hasDerivAt_id 0).const_add θ₀
    have h1 : HasDerivAt (fun θ : ℝ => Real.sin (θ₀ + θ)) (Real.cos θ₀) 0 := by
      simpa using h0.sin
    exact (h1.const_add π).ofReal_comp.add
      (((h0.sub h1).const_add π).ofReal_comp.mul_const Complex.I)
  refine ⟨ι, fun _ => cliffordLower (Circle.exp π), fun _ u => ι (b u), fun _ => Φ w,
    Circle.exp π, 1, hι, hd'.congr (fun _ => d1.lower_isEmbedding 0) (fun _ => hbe) (fun _ => ?_)
      (fun _ => ?_), fun _ => ?_, fun _ => ?_, ?_, fun ε hε => ?_⟩
  · exact congrArg range (funext haΦ)
  · rw [← ρ.surjective.range_comp (Φ ∘ cliffordUpper (Circle.exp π))]
    exact congrArg range (funext hbΦ)
  · refine SmoothEmbedding.isSmoothEmbedding_comp_circle
      (a := fun u => AngleTorus.mk u (Circle.exp π)) hs1 hs2 (fun _ => rfl)
      (d1.lower_isEmbedding 0).injective (AngleTorus.contMDiff_fst _) fun s => ?_
    rw [AngleTorus.deriv_chartAt_fst]
    exact one_ne_zero
  · refine SmoothEmbedding.isSmoothEmbedding_comp_circle (a := b) hs1 hs2 (fun _ => rfl)
      hbe.injective (AngleTorus.contMDiff_of_eq_proj hb ?_) fun s => ?_
    · have h1 : ContDiff ℝ ∞ Real.sin := Real.contDiff_sin
      exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.add h1)).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_id.sub h1))).mul
          contDiff_const)
    · obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = s := ⟨_, Circle.exp_arg s⟩
      rw [hvb]
      intro h0
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp at hre him
      linarith
  · change cliffordLower _ _ = cliffordLower (Circle.exp π * σ 1)
      (Circle.exp π * Circle.exp ((1 : Circle) : ℂ).im)
    rw [hσ1, Circle.coe_one, Complex.one_im, Circle.exp_zero, mul_one]
  · have hv1 := hvb 0
    rw [Circle.exp_zero] at hv1
    have h1 := pos_of_isHeegaardCrossing_clifford hι
      (c := fun u => AngleTorus.mk u (Circle.exp π)) (c' := b) (s := Circle.exp π) (t := 1)
      (by rw [AngleTorus.deriv_chartAt_fst]; exact one_ne_zero)
      (by rw [hv1]; simp) hε
    rw [AngleTorus.deriv_chartAt_fst, hv1] at h1
    simp at h1

/-! ### A circle with a stop -/

/-- The directions and the sign of a crossing at the parameter `-1` of the first curve stay the same
when that curve is run with the angle `θ - sin θ` in place of `θ`. -/
theorem isHeegaardCrossing_comp_stop {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {H₁ H₂ : Set M}
    {a b : Circle → M} {t : Circle} {ε : ℤˣ} {σ : Circle ≃ₜ Circle}
    (hσ : ∀ u, σ u = u * Circle.exp (-(u : ℂ).im))
    (h : IsHeegaardCrossing o H₁ H₂ a b (Circle.exp π) t ε) :
    IsHeegaardCrossing o H₁ H₂ (a ∘ σ) b (Circle.exp π) t ε := by
  obtain ⟨hT, ha, hb, ra, rb, ψ, h1, h2, h3, h4, h5, h6, h7, hx, hy⟩ := h
  have hπ : σ (Circle.exp π) = Circle.exp π := by
    rw [hσ, stop_exp, Real.sin_pi, sub_zero]
  refine ⟨hT, ha.comp σ.isEmbedding, hb, (range_comp_subset_range _ _).trans ra, rb, ψ, h1, h2, h3,
    by rw [h4, Function.comp_apply, hπ], h5, h6, h7, fun x => ?_, hy⟩
  obtain ⟨θ, hθ, hxθ, e⟩ := hx x
  have hcont : Continuous fun τ : ℝ => τ + Real.sin τ := continuous_id.add Real.continuous_sin
  obtain ⟨τ, hτ, rfl⟩ := intermediate_value_Icc (a := -π) (b := π) (by linarith [Real.pi_pos])
    hcont.continuousOn (show θ ∈ Icc _ _ by
      rw [Real.sin_neg, Real.sin_pi]
      exact ⟨by linarith [(abs_lt.1 hθ).1], by linarith [(abs_lt.1 hθ).2]⟩)
  have key : σ (Circle.exp π * Circle.exp τ) = Circle.exp π * Circle.exp (τ + Real.sin τ) := by
    rw [← Circle.exp_add, hσ, stop_exp, ← Circle.exp_add, add_comm π τ, Real.sin_add_pi]
    congr 1
    ring
  simp only at hθ hxθ
  refine ⟨τ, abs_lt.2 ⟨lt_of_le_of_ne hτ.1 ?_, lt_of_le_of_ne hτ.2 ?_⟩, ?_, ?_⟩
  · rintro rfl
    simp [abs_of_pos Real.pi_pos] at hθ
  · rintro rfl
    simp [abs_of_pos Real.pi_pos] at hθ
  · rcases lt_trichotomy τ 0 with h0 | rfl | h0
    · have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le h0.le hτ.1
      have hx0 : x ≤ 0 := nonpos_of_mul_nonneg_left hxθ (by linarith)
      exact mul_nonneg_of_nonpos_of_nonpos hx0 h0.le
    · simp
    · have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0.le hτ.2
      have hx0 : 0 ≤ x := nonneg_of_mul_nonneg_left hxθ (by linarith)
      exact mul_nonneg hx0 h0.le
  · rw [e, Function.comp_apply, key]

/-- **A lower circle with a stop.** On the Clifford torus of the unit sphere of `ℝ⁴` there are two
circles which form, with a basepoint and the two standard solid tori, a pointed Heegaard diagram of
genus one and cross with a sign at every common point; the upper circle is smoothly embedded, and
the lower circle is not: it is run with a stop. -/
theorem exists_stopped_lower_circle :
    ∃ (ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
        !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2]) ∧
      IsPointedHeegaardDiagram 1 1
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} α β w ∧
      (∀ i, ¬ Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i)) ∧
      (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β j)) ∧
      ∀ i j s t, α i s = β j t → ∃ ε, IsHeegaardCrossing (Manifold.sphereOrientation 3)
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
        (α i) (β j) s t ε := by
  obtain ⟨σ, hσ⟩ := exists_homeomorph_stop
  obtain ⟨ι, -, α, β, hι, -, hα, hβ⟩ := exists_clifford_data
  obtain ⟨w, hw⟩ := exists_clifford_basepoint
  have hd := isPointedHeegaardDiagram_clifford_sphere hα hβ hw
  obtain ⟨hs1, hs2⟩ := AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq hι
  have hιe := (isEmbedding_and_range_of_coe_eq hι).1
  have hπ : σ (Circle.exp π) = Circle.exp π := by
    rw [hσ, stop_exp, Real.sin_pi, sub_zero]
  refine ⟨ι, fun i => α i ∘ σ, β, ![w], hι,
    hd.congr (fun i => (hd.lower_isEmbedding i).comp σ.isEmbedding) hd.upper_isEmbedding
      (fun i => σ.surjective.range_comp (α i)) fun _ => rfl, fun i h => ?_, fun j => ?_,
    fun i j s t hst => ⟨1, ?_⟩⟩
  · have : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real AngleTorus
    have h1 := (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      (a := fun u => AngleTorus.mk (u * Circle.exp (-(u : ℂ).im)) (Circle.exp π)) hιe hs1 hs2
      (fun u => Subtype.ext (by
        refine Eq.trans ?_ (hα i (σ u)).symm
        rw [hι, hσ, circle_exp_pi_re, circle_exp_pi_im, zero_div])) h).2 1
    exact h1 (AngleTorus.deriv_chartAt_stop (Circle.exp π))
  · refine SmoothEmbedding.isSmoothEmbedding_comp_circle
      (a := fun u => AngleTorus.mk (Circle.exp π) u) hs1 hs2
      (fun u => Subtype.ext (by rw [hι, hβ, circle_exp_pi_re, circle_exp_pi_im, zero_div]))
      (hd.upper_isEmbedding j).injective (AngleTorus.contMDiff_snd _) fun s => ?_
    rw [AngleTorus.deriv_chartAt_snd]
    exact Complex.I_ne_zero
  · obtain ⟨h1, rfl⟩ := eq_exp_pi_of_clifford_eq (hα i) (hβ j) hst
    obtain rfl := σ.injective (h1.trans hπ.symm)
    exact isHeegaardCrossing_comp_stop hσ (isHeegaardCrossing_clifford_exp_pi (hα i) (hβ j))

/-- **An upper circle with a stop.** On the Clifford torus of the unit sphere of `ℝ⁴` there are two
circles which form, with a basepoint and the two standard solid tori, a pointed Heegaard diagram of
genus one and cross with a sign at every common point; the lower circle is smoothly embedded, and
the upper circle is not: it is run with a stop. -/
theorem exists_stopped_upper_circle :
    ∃ (ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
        !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2]) ∧
      IsPointedHeegaardDiagram 1 1
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} α β w ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i)) ∧
      (∀ j, ¬ Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β j)) ∧
      ∀ i j s t, α i s = β j t → ∃ ε, IsHeegaardCrossing (Manifold.sphereOrientation 3)
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
        (α i) (β j) s t ε := by
  obtain ⟨σ, hσ⟩ := exists_homeomorph_stop
  obtain ⟨ι, -, α, β, hι, -, hα, hβ⟩ := exists_clifford_data
  obtain ⟨w, hw⟩ := exists_clifford_basepoint
  have hd := isPointedHeegaardDiagram_clifford_sphere hα hβ hw
  obtain ⟨hs1, hs2⟩ := AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq hι
  have hιe := (isEmbedding_and_range_of_coe_eq hι).1
  have hπ : σ (Circle.exp π) = Circle.exp π := by
    rw [hσ, stop_exp, Real.sin_pi, sub_zero]
  have hstop : deriv (fun θ : ℝ => chartAt ℂ
      (AngleTorus.mk (Circle.exp π) ((1 : Circle) * Circle.exp (-((1 : Circle) : ℂ).im)))
      (AngleTorus.mk (Circle.exp π)
        (1 * Circle.exp θ * Circle.exp (-((1 * Circle.exp θ : Circle) : ℂ).im)))) 0 = 0 := by
    refine AngleTorus.deriv_chartAt_of_eq_proj
      (c := fun u => AngleTorus.mk (Circle.exp π) (u * Circle.exp (-(u : ℂ).im))) (s := 1)
      (φ := fun θ : ℝ => ((π : ℝ) : ℂ) + ((θ - Real.sin θ : ℝ) : ℂ) * Complex.I)
      (fun θ => by rw [AngleTorus.proj_ofReal_add, one_mul, stop_exp]) ?_
    have h1 : HasDerivAt (fun θ : ℝ => θ - Real.sin θ) (1 - Real.cos 0) 0 :=
      HasDerivAt.sub (hasDerivAt_id 0) (Real.hasDerivAt_sin 0)
    simpa using (h1.ofReal_comp.mul_const Complex.I).const_add ((π : ℝ) : ℂ)
  refine ⟨ι, α, fun j => β j ∘ σ, ![w], hι,
    hd.congr hd.lower_isEmbedding (fun j => (hd.upper_isEmbedding j).comp σ.isEmbedding)
      (fun _ => rfl) fun j => σ.surjective.range_comp (β j), fun i => ?_, fun j h => ?_,
    fun i j s t hst => ⟨1, ?_⟩⟩
  · refine SmoothEmbedding.isSmoothEmbedding_comp_circle
      (a := fun u => AngleTorus.mk u (Circle.exp π)) hs1 hs2
      (fun u => Subtype.ext (by rw [hι, hα, circle_exp_pi_re, circle_exp_pi_im, zero_div]))
      (hd.lower_isEmbedding i).injective (AngleTorus.contMDiff_fst _) fun s => ?_
    rw [AngleTorus.deriv_chartAt_fst]
    exact one_ne_zero
  · have : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real AngleTorus
    exact (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      (a := fun u => AngleTorus.mk (Circle.exp π) (u * Circle.exp (-(u : ℂ).im))) hιe hs1 hs2
      (fun u => Subtype.ext (by
        refine Eq.trans ?_ (hβ j (σ u)).symm
        rw [hι, hσ, circle_exp_pi_re, circle_exp_pi_im, zero_div])) h).2 1 hstop
  · obtain ⟨rfl, h1⟩ := eq_exp_pi_of_clifford_eq (hα i) (hβ j) hst
    obtain rfl := σ.injective (h1.trans hπ.symm)
    exact (isHeegaardCrossing_comp_stop hσ
      (isHeegaardCrossing_clifford_exp_pi (hα i) (hβ j)).symm).symm

end ComplementaryLemmas.HeegaardSurface
