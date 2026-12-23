/-
Non-degenerate extrema of the height of a plane curve are parabolas in a suitable coordinate.
-/
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.Lemmas.Analysis.MorseReparam
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Coordinates
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Turns

/-!
# Non-degenerate extrema are parabolas

The Morse lemma in one variable near a point, and its consequence for plane curves: where a curve is
the graph of a smooth function with a non-degenerate extremum, it is a parabola in a suitable
coordinate on the horizontal axis.
-/

open Set Filter TangleB
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- **The Morse lemma in one variable.** Near a non-degenerate maximum a smooth function is the
maximal value minus the square of an increasing diffeomorphism. -/
theorem exists_isIncrDiffeo_sq_of_neg {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x₀ : ℝ}
    (hc : deriv f x₀ = 0) (h2 : deriv (deriv f) x₀ < 0) :
    ∃ a, IsIncrDiffeo a ∧ a x₀ = 0 ∧ ∀ᶠ x in 𝓝 x₀, f x = f x₀ - a x ^ 2 := by
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hf'' : Continuous (deriv (deriv f)) := hf'.continuous_deriv (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hf''.continuousAt.eventually_lt_const h2)
  have hanti : StrictAntiOn (deriv f) (Icc (x₀ - δ / 2) (x₀ + δ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hf'.continuous.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      refine hball ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
  have hx₀ : x₀ ∈ Icc (x₀ - δ / 2) (x₀ + δ / 2) := ⟨by linarith, by linarith⟩
  obtain ⟨a, ha, ha0, h⟩ := MorseReparam.exists_isIncrDiffeo_sq_of_max hf
    (p := x₀ - δ / 2) (q := x₀ + δ / 2) (t₀ := x₀) (by linarith) (by linarith) hc h2
    (fun t ht => hc ▸ hanti ⟨ht.1, by linarith [ht.2]⟩ hx₀ ht.2)
    (fun t ht => hc ▸ hanti hx₀ ⟨by linarith [ht.1], ht.2⟩ ht.1)
  refine ⟨a, ha, ha0, ?_⟩
  filter_upwards [Icc_mem_nhds (show x₀ - δ / 2 < x₀ by linarith)
    (show x₀ < x₀ + δ / 2 by linarith)] with x hx using h x hx

/-- Near a non-degenerate minimum a smooth function is the minimal value plus the square of an
increasing diffeomorphism. -/
theorem exists_isIncrDiffeo_sq_of_pos {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x₀ : ℝ}
    (hc : deriv f x₀ = 0) (h2 : 0 < deriv (deriv f) x₀) :
    ∃ a, IsIncrDiffeo a ∧ a x₀ = 0 ∧ ∀ᶠ x in 𝓝 x₀, f x = f x₀ + a x ^ 2 := by
  have hdf : deriv (fun t => -f t) = fun t => -deriv f t := funext fun t => deriv.neg
  have hddf : deriv (deriv fun t => -f t) x₀ = -deriv (deriv f) x₀ := by
    rw [hdf]
    exact deriv.neg
  obtain ⟨a, ha, ha0, h⟩ := exists_isIncrDiffeo_sq_of_neg (f := fun t => -f t) (x₀ := x₀) hf.neg
    (by rw [hdf]; simp [hc]) (by rw [hddf]; linarith)
  refine ⟨a, ha, ha0, ?_⟩
  filter_upwards [h] with x hx
  linarith

/-- A curve that near its point `q` is the graph of a smooth function with a non-degenerate extremum
is a parabola there, opening downwards at a maximum (`b = true`) and upwards at a minimum. -/
theorem exists_isParabolaAt {X : Set ℂ} {q : ℂ} (hq : q ∈ X) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hX : ∀ᶠ z in 𝓝 q, z ∈ X ↔ z.im = f z.re) (hc : deriv f q.re = 0) {b : Bool}
    (h2 : if b then deriv (deriv f) q.re < 0 else 0 < deriv (deriv f) q.re) :
    ∃ a, IsParabolaAt X q (if b then -1 else 1) a := by
  have hfq : q.im = f q.re := hX.self_of_nhds.1 hq
  cases b
  · obtain ⟨a, ha, ha0, h⟩ := exists_isIncrDiffeo_sq_of_pos hf hc (by simpa using h2)
    refine ⟨a, ha, ha0, ?_⟩
    filter_upwards [hX, Complex.continuous_re.continuousAt.eventually h] with z h1 h3
    rw [h1, h3, hfq]
    simp
  · obtain ⟨a, ha, ha0, h⟩ := exists_isIncrDiffeo_sq_of_neg hf hc (by simpa using h2)
    refine ⟨a, ha, ha0, ?_⟩
    filter_upwards [hX, Complex.continuous_re.continuousAt.eventually h] with z h1 h3
    rw [h1, h3, hfq]
    simp [sub_eq_add_neg]

/-- A plane curve whose height is, up to sign, the square of a smooth function of the place that
increases in horizontal direction is a parabola in a suitable coordinate. -/
theorem exists_isParabolaAt_of_eventually {X : Set ℂ} {q : ℂ} {s : ℝ} {β : ℂ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (h0 : β q = 0) (h1 : 0 < fderiv ℝ β q 1)
    (h : ∀ᶠ z in 𝓝 q, z ∈ X ↔ z.im = q.im + s * β z ^ 2) : ∃ a, IsParabolaAt X q s a := by
  let Φ : ℝ × ℝ → ℝ := fun v => v.2 - q.im - s * β ⟨v.1, v.2⟩ ^ 2
  have hΦ : ContDiff ℝ ∞ Φ := (contDiff_snd.sub contDiff_const).sub
    (contDiff_const.mul ((hβ.comp (contDiff_mk contDiff_fst contDiff_snd)).pow 2))
  have hd : HasDerivAt (fun y => Φ (q.re, y)) 1 q.im := by
    have h2 : HasDerivAt (fun y : ℝ => β ⟨q.re, y⟩) (deriv (fun y : ℝ => β ⟨q.re, y⟩) q.im) q.im :=
      ((hβ.comp (contDiff_mk contDiff_const contDiff_id)).differentiable (by simp) q.im).hasDerivAt
    have h3 := ((hasDerivAt_id q.im).sub_const q.im).sub ((h2.pow 2).const_mul s)
    have h4 : β ⟨q.re, q.im⟩ = 0 := h0
    exact h3.congr_deriv (by simp [h4])
  obtain ⟨ψ, ε, δ, hε, hδ, -, hψ, hψ0, hsol⟩ := ParametricMorse.exists_contDiff_implicit hΦ
    (p₀ := q.re) (y₀ := q.im) (by
      have h4 : β ⟨q.re, q.im⟩ = 0 := h0
      simp [Φ, h4]) (by rw [hd.deriv]; exact one_ne_zero) one_pos
  -- the coordinate
  let b : ℝ → ℝ := fun x => β ⟨x, ψ x⟩
  have hb : ContDiff ℝ ∞ b := hβ.comp (contDiff_mk contDiff_id hψ)
  have hqψ : (⟨q.re, ψ q.re⟩ : ℂ) = q := by rw [hψ0]
  have hb0 : b q.re = 0 := by
    simp only [b, hqψ, h0]
  have hψb : ∀ᶠ x in 𝓝 q.re, ψ x = q.im + s * b x ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds q.re hε] with x hx
    have h2 := (hsol x hx).2.1
    simp only [Φ] at h2
    simp only [b]
    linarith
  have hψ' : HasDerivAt ψ 0 q.re := by
    have h2 := (((hb.differentiable (by simp)) q.re).hasDerivAt.pow 2).const_mul s
    have h3 := (h2.const_add q.im).congr_deriv (show _ = (0 : ℝ) by simp [hb0])
    exact h3.congr_of_eventuallyEq hψb
  have hb' : deriv b q.re = fderiv ℝ β q 1 := by
    have h2 : HasDerivAt (fun x : ℝ => (⟨x, ψ x⟩ : ℂ)) 1 q.re :=
      Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt q.re
        ((hasDerivAt_id q.re).prodMk hψ')
    have h3 : HasFDerivAt β (fderiv ℝ β q) (⟨q.re, ψ q.re⟩ : ℂ) := by
      rw [hqψ]
      exact (hβ.differentiable (by simp) q).hasFDerivAt
    exact (h3.comp_hasDerivAt q.re h2).deriv
  obtain ⟨r, hr, hpos⟩ := Metric.eventually_nhds_iff.1
    (((hb.continuous_deriv (by simp)).continuousAt (x := q.re)).eventually_const_lt
      (show 0 < deriv b q.re by rw [hb']; exact h1))
  obtain ⟨a, ha, hab⟩ := IsIncrDiffeo.exists_extension (a := q.re - r / 2) (b := q.re + r / 2)
    (by linarith) isOpen_univ (subset_univ _) hb.contDiffOn fun t ht => hpos (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
  have hab' : ∀ᶠ x in 𝓝 q.re, a x = b x := by
    filter_upwards [Icc_mem_nhds (show q.re - r / 2 < q.re by linarith)
      (show q.re < q.re + r / 2 by linarith)] with x hx using hab hx
  refine ⟨a, ha, hab'.self_of_nhds.trans hb0, ?_⟩
  have hre := Complex.continuous_re.continuousAt (x := q)
  filter_upwards [h, hre.eventually hab', hre.eventually hψb,
    hre.eventually (Metric.ball_mem_nhds q.re hε),
    Complex.continuous_im.continuousAt.eventually (Metric.ball_mem_nhds q.im hδ)] with
    z h2 h3 h4 h5 h6
  obtain ⟨-, h7, h8⟩ := hsol z.re h5
  rw [h2, h3, ← h4]
  constructor
  · intro h9
    exact h8 z.im h6 (by simp only [Φ]; linarith)
  · intro h9
    rw [← h9] at h7
    simp only [Φ] at h7
    linarith

end ComparisonTheorems.AnnularIsotopy
