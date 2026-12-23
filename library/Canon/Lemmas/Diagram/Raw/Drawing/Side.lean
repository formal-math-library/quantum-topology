/-
The values of the winding sum of a flow on the two sides of the curves of a drawing.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen

/-!
# Side values of the winding sum

Let `A` be a drawing of an oriented code and `z` a flow.  The winding sum of `z` is not defined on
the curves, but next to a point `p` of a curve, in a direction `w` transversal to the curve, it
takes one value: the side value of the winding sum at `p` in the direction `w`.

## Main results

* `Diagram.RawPD.ComplexDrawing.exists_sideValue_nhds`: near a simple parameter point and a
  transversal direction the side value exists and is locally constant.
* `Diagram.RawPD.ComplexDrawing.exists_sideValue_of_simple`: along an open interval of simple
  parameter points, the side value is the same at all points and in all directions that point to
  the same side of the curve.
-/

open Set ComplexCurve

open scoped Topology

namespace Diagram

namespace RawPD

namespace ComplexDrawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ} (A : P.ComplexDrawing o k)

/-- The number `v` is the value of the winding sum of `z` at the points of the plane that lie
off the curves next to `p` in the direction `w`. -/
def HasSideValue (z : P.Dart → ℤ) (p w v : ℂ) : Prop :=
  ∀ᶠ ε : ℝ in 𝓝[>] 0, p + ε * w ∉ A.support ∧ A.windingSum z (p + ε * w) = v

variable {A}

/-- The value on a side is unique. -/
theorem HasSideValue.unique {z : P.Dart → ℤ} {p w v v' : ℂ} (h : A.HasSideValue z p w v)
    (h' : A.HasSideValue z p w v') : v = v' := by
  obtain ⟨ε, h1, h2⟩ := (h.and h').exists
  exact h1.2.symm.trans h2.2

/-- A side value of the winding sum of a flow is an integer multiple of `2πi`. -/
theorem HasSideValue.exists_int {z : P.Dart → ℤ} (hz : ∀ d, z (P.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) {p w v : ℂ} (h : A.HasSideValue z p w v) :
    ∃ n : ℤ, v = n * (2 * Real.pi * Complex.I) := by
  obtain ⟨ε, h1, h2⟩ := h.exists
  rw [← h2]
  exact A.exists_int_windingSum z hz hc h1

variable (A)

/-- Next to a simple parameter point, in the directions near a transversal one, there is a thin
connected region off the curves. -/
theorem exists_thin_region {i : Fin k} {t₁ : ℝ} (hs : A.IsSimple i t₁) {w₁ : ℂ}
    (hw : cross (A.velocity i t₁) w₁ ≠ 0) :
    ∃ η > 0, ∃ R > 0, ∃ T : Set ℂ, IsPreconnected T ∧ T ⊆ A.supportᶜ ∧
      ∀ t : ℝ, |t - t₁| < η → ∀ w : ℂ, ‖w - w₁‖ < η → ∀ ε : ℝ, ε ∈ Ioo 0 R →
        A.curve i t + ε * w ∈ T := by
  obtain ⟨η₀, hη₀, hoff⟩ := exists_offset_ne (A.hasDerivAt i) (A.continuous_velocity i) hw
  obtain ⟨r₀, hr₀, hnear⟩ := exists_near_param_of_dist_lt Real.two_pi_pos A.continuous_curve
    A.periodic (A.curve i t₁) hη₀
  -- the curve stays close to its point at `t₁`
  obtain ⟨η₁, hη₁, hcont⟩ := Metric.continuous_iff.1 (A.continuous_curve i) t₁ (r₀ / 2)
    (by positivity)
  set η := min η₀ η₁ with hη
  have hηpos : 0 < η := lt_min hη₀ hη₁
  set R := r₀ / (2 * (‖w₁‖ + η₀ + 1)) with hR
  have hden : 0 < 2 * (‖w₁‖ + η₀ + 1) := by positivity
  have hRpos : 0 < R := div_pos hr₀ hden
  -- the region next to the curve
  set T : Set ℂ := (fun p : ℝ × ℂ × ℝ => A.curve i p.1 + p.2.2 * p.2.1) ''
    (Ioo (t₁ - η) (t₁ + η) ×ˢ Metric.ball w₁ η ×ˢ Ioo 0 R) with hT
  have hTpre : IsPreconnected T := by
    refine (isPreconnected_Ioo.prod ((convex_ball w₁ η).isPreconnected.prod
      isPreconnected_Ioo)).image _ (Continuous.continuousOn ?_)
    exact ((A.continuous_curve i).comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).mul
        (continuous_fst.comp continuous_snd))
  have hTsub : T ⊆ A.supportᶜ := by
    rintro _ ⟨⟨t, w, ε⟩, ⟨ht, hw', hε⟩, rfl⟩ ⟨j, s, hjs⟩
    simp only at hjs
    have ht' : |t - t₁| < η := by
      rw [abs_lt]
      exact ⟨lt_sub_iff_add_lt'.2 ht.1, sub_lt_iff_lt_add'.2 ht.2⟩
    have hw'' : ‖w - w₁‖ < η := by rwa [← dist_eq_norm]
    -- the point is close to the point at `t₁`
    have hwn : ‖w‖ ≤ ‖w₁‖ + η₀ := by
      have h1 : ‖w‖ ≤ ‖w₁‖ + ‖w - w₁‖ := by
        have := norm_add_le w₁ (w - w₁)
        rwa [add_sub_cancel] at this
      linarith [min_le_left η₀ η₁]
    have hεw : ‖(ε : ℂ) * w‖ < r₀ / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
      have h1 : ε * ‖w‖ ≤ ε * (‖w₁‖ + η₀) := mul_le_mul_of_nonneg_left hwn hε.1.le
      have h2 : ε * (‖w₁‖ + η₀ + 1) < r₀ / 2 := by
        have := hε.2
        rw [hR, lt_div_iff₀ hden] at this
        linarith
      nlinarith [hε.1]
    have hdist : dist (A.curve j s) (A.curve i t₁) < r₀ := by
      rw [hjs]
      have h1 : dist (A.curve i t) (A.curve i t₁) < r₀ / 2 :=
        hcont t (by rw [Real.dist_eq]; exact lt_of_lt_of_le ht' (min_le_right _ _))
      have h2 : dist (A.curve i t + ε * w) (A.curve i t) < r₀ / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact hεw
      linarith [dist_triangle (A.curve i t + ε * w) (A.curve i t) (A.curve i t₁)]
    obtain ⟨s', hs', hss'⟩ := hnear j s hdist
    obtain ⟨rfl, m, hm⟩ := hs j s' hs'
    -- the point lies on the same piece of the curve
    have hcurve : A.curve j s = A.curve j (s - m * (2 * Real.pi)) :=
      ((A.periodic j).sub_int_mul_eq m).symm
    have hpar : |s - m * (2 * Real.pi) - t₁| < η₀ := by
      have : s - m * (2 * Real.pi) - t₁ = s - s' := by linarith
      rw [this]
      exact hss'
    refine (hoff t (s - m * (2 * Real.pi)) (lt_of_lt_of_le ht' (min_le_left _ _)) hpar w
      (lt_of_lt_of_le hw'' (min_le_left _ _))).2 ε hε.1.ne' ?_
    rw [← hcurve, hjs]
  refine ⟨η, hηpos, R, hRpos, T, hTpre, hTsub,
    fun t ht w hw' ε hε => ⟨(t, w, ε), ⟨?_, ?_, hε⟩, rfl⟩⟩
  · rw [abs_lt] at ht
    exact ⟨by linarith [ht.1], sub_lt_iff_lt_add'.1 ht.2⟩
  · rwa [Metric.mem_ball, dist_eq_norm]

/-- **Side values exist and are locally constant.**  Near a simple parameter point `(i, t₁)` and a
direction `w₁` transversal to the curve there, the winding sum of a flow has one and the same side
value at all points `curve i t` in all directions `w`. -/
theorem exists_sideValue_nhds (z : P.Dart → ℤ) (hz : ∀ d, z (P.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) {i : Fin k} {t₁ : ℝ} (hs : A.IsSimple i t₁) {w₁ : ℂ}
    (hw : cross (A.velocity i t₁) w₁ ≠ 0) :
    ∃ v, ∃ η > 0, ∀ t : ℝ, |t - t₁| < η → ∀ w : ℂ, ‖w - w₁‖ < η →
      A.HasSideValue z (A.curve i t) w v := by
  obtain ⟨η, hη, R, hR, T, hTpre, hTsub, hT⟩ := A.exists_thin_region hs hw
  have hmem₁ : A.curve i t₁ + (R / 2 : ℝ) * w₁ ∈ T :=
    hT t₁ (by simpa using hη) w₁ (by simpa using hη) _ ⟨div_pos hR zero_lt_two, half_lt_self hR⟩
  refine ⟨A.windingSum z (A.curve i t₁ + (R / 2 : ℝ) * w₁), η, hη, fun t ht w hw' => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
  exact ⟨hTsub (hT t ht w hw' ε hε),
    A.windingSum_eq_of_isPreconnected z hz hc hTpre hTsub (hT t ht w hw' ε hε) hmem₁⟩

/-- **The side value is constant along an arc.**  On an open interval `(a, b)` of simple
parameter points of the curve `i`, the winding sum of a flow has one and the same side value at
all points `curve i t` and in all directions `w` on one side of the curve: the side given by the
sign of `σ`, that is `0 < σ * cross (velocity i t) w`. -/
theorem exists_sideValue_of_simple (z : P.Dart → ℤ) (hz : ∀ d, z (P.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) {i : Fin k} {a b : ℝ}
    (hs : ∀ t ∈ Ioo a b, A.IsSimple i t) (σ : ℝ) :
    ∃ v, ∀ t ∈ Ioo a b, ∀ w : ℂ, 0 < σ * cross (A.velocity i t) w →
      A.HasSideValue z (A.curve i t) w v := by
  -- the set of the pairs of a parameter and a direction on the given side
  set S : Set (ℝ × ℂ) := {p | p.1 ∈ Ioo a b ∧ 0 < σ * cross (A.velocity i p.1) p.2} with hS
  have hSpre : IsPreconnected S := by
    have himg : S = (fun p : ℝ × ℂ => (p.1, A.velocity i p.1 * p.2)) ''
        (Ioo a b ×ˢ {u : ℂ | 0 < σ * u.im}) := by
      ext ⟨t, w⟩
      constructor
      · rintro ⟨ht, hw⟩
        have hv := A.velocity_ne_zero i t
        refine ⟨(t, w / A.velocity i t), ⟨ht, ?_⟩, ?_⟩
        · have h1 : w = A.velocity i t * (w / A.velocity i t) := by field_simp
          rw [h1, cross_mul_self_left] at hw
          have hn : 0 < Complex.normSq (A.velocity i t) := Complex.normSq_pos.2 hv
          have h2 : σ * (Complex.normSq (A.velocity i t) * (w / A.velocity i t).im) =
              Complex.normSq (A.velocity i t) * (σ * (w / A.velocity i t).im) := mul_left_comm _ _ _
          rw [h2] at hw
          exact (mul_pos_iff_of_pos_left hn).1 hw
        · simp only [Prod.mk.injEq, true_and]
          field_simp
      · rintro ⟨⟨t', u⟩, ⟨ht, hu⟩, heq⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        refine ⟨ht, ?_⟩
        have hn : 0 < Complex.normSq (A.velocity i t') :=
          Complex.normSq_pos.2 (A.velocity_ne_zero i t')
        change 0 < σ * cross (A.velocity i t') (A.velocity i t' * u)
        rw [cross_mul_self_left]
        have h2 : σ * (Complex.normSq (A.velocity i t') * u.im) =
            Complex.normSq (A.velocity i t') * (σ * u.im) := mul_left_comm _ _ _
        rw [h2]
        exact mul_pos hn hu
    rw [himg]
    have hconv : Convex ℝ {u : ℂ | 0 < σ * u.im} := by
      intro u hu u' hu' s t hs ht hst
      simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
        at hu hu' ⊢
      rcases hs.eq_or_lt with rfl | hs'
      · have : t = 1 := by linarith
        rw [this]
        linarith
      · nlinarith [mul_pos hs' hu, mul_nonneg ht hu'.le]
    refine (isPreconnected_Ioo.prod hconv.isPreconnected).image _ (Continuous.continuousOn ?_)
    exact continuous_fst.prodMk (((A.continuous_velocity i).comp continuous_fst).mul continuous_snd)
  -- having a common side value is an equivalence relation with open classes
  have hrel : ∀ x ∈ S, ∀ y ∈ S, ∃ v, A.HasSideValue z (A.curve i x.1) x.2 v ∧
      A.HasSideValue z (A.curve i y.1) y.2 v := by
    intro x hx y hy
    refine hSpre.induction₂ (fun x y => ∃ v, A.HasSideValue z (A.curve i x.1) x.2 v ∧
      A.HasSideValue z (A.curve i y.1) y.2 v) ?_ ?_ ?_ hx hy
    · rintro ⟨t, w⟩ ⟨ht, hw⟩
      have hne : cross (A.velocity i t) w ≠ 0 := by
        intro h0
        simp only [h0, mul_zero, lt_self_iff_false] at hw
      obtain ⟨v, η, hη, hv⟩ := A.exists_sideValue_nhds z hz hc (hs t ht) hne
      have hball : Metric.ball (t, w) η ∈ 𝓝[S] (t, w) :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hη)
      filter_upwards [hball] with y hy
      rw [← ball_prod_same] at hy
      refine ⟨v, hv t (by simpa using hη) w (by simpa using hη), hv y.1 ?_ y.2 ?_⟩
      · have := hy.1
        rwa [Metric.mem_ball, Real.dist_eq] at this
      · have := hy.2
        rwa [Metric.mem_ball, dist_eq_norm] at this
    · rintro x y y' - - - ⟨v, h1, h2⟩ ⟨v', h3, h4⟩
      rw [h2.unique h3] at h1
      exact ⟨v', h1, h4⟩
    · rintro x y - - ⟨v, h1, h2⟩
      exact ⟨v, h2, h1⟩
  rcases S.eq_empty_or_nonempty with hSe | ⟨x₀, hx₀⟩
  · refine ⟨0, fun t ht w hw => ?_⟩
    have : (t, w) ∈ S := ⟨ht, hw⟩
    rw [hSe] at this
    exact absurd this (notMem_empty _)
  · obtain ⟨v₀, hv₀, -⟩ := hrel x₀ hx₀ x₀ hx₀
    refine ⟨v₀, fun t ht w hw => ?_⟩
    obtain ⟨v, h1, h2⟩ := hrel x₀ hx₀ (t, w) ⟨ht, hw⟩
    rw [hv₀.unique h1]
    exact h2

end ComplexDrawing

end RawPD

end Diagram
