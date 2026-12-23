/-
Coordinates in the chart at `-1` of points of the strip, and back.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleOfCharts

/-!
# Between the chart of the strip and the chart at the vertex `-1`

A point of the closed disc off the vertices has coordinates in the strip and, unless it is `1`,
in the strip turned by `-i`.  Multiplying by `i` or `-i` on the disc gives the change of
coordinates.  Near the puncture the time of the turned strip tends to minus infinity.  A map
that solves the equation in a turned chart is smooth and holomorphic at the points inside over
it.

## Main definitions

* `FloerAnalysis.turnCoord r p`: the coordinates of `r` times the point with coordinates `p`.

## Main results

* `FloerAnalysis.turnCoord_neg_I_spec`, `FloerAnalysis.turnCoord_I_spec`: the two changes.
* `FloerAnalysis.eventually_turnCoord_I_lt`: the time near the puncture.
* `FloerAnalysis.contMDiffAt_and_equation_of_cornerForm`: inside the disc, from a turned chart.
-/

open Complex Filter Set HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- The coordinates in the strip of `r` times the point of the disc with coordinates `p`. -/
def turnCoord (r : ℂ) (p : ℝ × ℝ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (stripInv (r * stripMap (p.1 + p.2 * I)))

/-- As a number it is the point that `stripInv` gives. -/
theorem coe_turnCoord (r : ℂ) (p : ℝ × ℝ) :
    ((turnCoord r p).1 : ℂ) + (turnCoord r p).2 * I = stripInv (r * stripMap (p.1 + p.2 * I)) := by
  simp [turnCoord]

/-- The change of coordinates is continuous where the turned point is no end of the strip. -/
theorem continuousWithinAt_turnCoord {r : ℂ} (hr : ‖r‖ = 1) {M : Set (ℝ × ℝ)}
    (hM : M ⊆ Icc (0 : ℝ) 1 ×ˢ univ)
    (hne : ∀ p ∈ M, r * stripMap (p.1 + p.2 * I) ∉ ({-I, I} : Set ℂ)) :
    ContinuousOn (turnCoord r) M := by
  refine Complex.equivRealProdCLM.continuous.comp_continuousOn
    (continuousOn_stripInv.comp (ContinuousOn.mul continuousOn_const fun p hp => ?_) fun p hp => ?_)
  · refine (((StripDisc.contDiffAt_stripMap (n := 0) ?_).continuousAt.comp
      (f := fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) (by fun_prop))).continuousWithinAt
    exact exp_pi_I_mul_add_I_ne_zero (by simpa using (hM hp).1.1) (by simpa using (hM hp).1.2)
  · refine ⟨mem_closedBall_zero_iff.2 ?_, hne p hp⟩
    rw [norm_mul, hr, one_mul]
    exact mem_closedBall_zero_iff.1 (StripDisc.stripMap_mem_closedBall (re_coord_mem (hM hp)))

/-- From the chart at `-1` to the strip. -/
theorem turnCoord_neg_I_spec {p : ℝ × ℝ} (hp : p ∈ cornerDomain ∩ Icc (0 : ℝ) 1 ×ˢ univ) :
    turnCoord (-I) p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧ turnCoord (-I) p ≠ 0 ∧
      discChart 1 ((turnCoord (-I) p).1 + (turnCoord (-I) p).2 * I) =
        discChart (-I) (p.1 + p.2 * I) ∧
      -I * stripMap (p.1 + p.2 * I) ∉ ({-I, I} : Set ℂ) ∧
      turnCoord I (turnCoord (-I) p) = p := by
  have hw := re_coord_mem hp.2
  have hv := discChart_notMem_vertices hw (by rw [im_coord]; exact hp.1)
  have hn : ‖-I * stripMap (p.1 + p.2 * I)‖ ≤ 1 := by
    simpa using mem_closedBall_zero_iff.1 (StripDisc.stripMap_mem_closedBall hw)
  simp only [triangleVertices, discChart, mem_insert_iff, mem_singleton_iff, not_or] at hv
  have hinv := stripMap_stripInv_of_ne hn hv.1 hv.2.2
  refine ⟨⟨re_stripInv_mem hn hv.1 hv.2.2, mem_univ _⟩, fun h => hv.2.1 ?_, ?_,
    fun h => h.elim hv.1 hv.2.2, ?_⟩
  · rw [← hinv, ← coe_turnCoord, h]
    simpa using stripMap_zero_eq
  · rw [coe_turnCoord, discChart, one_mul, hinv]
    rfl
  · show Complex.equivRealProdCLM _ = p
    rw [coe_turnCoord, hinv, ← mul_assoc, show I * -I = 1 by simp, one_mul,
      stripInv_stripMap hw]
    simp

/-- From the strip, off the puncture and the middle of its other edge, to the chart at `-1`. -/
theorem turnCoord_I_spec {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (h0 : p ≠ 0)
    (h1 : p ≠ (1, 0)) :
    turnCoord I p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
      discChart (-I) ((turnCoord I p).1 + (turnCoord I p).2 * I) =
        discChart 1 (p.1 + p.2 * I) ∧
      I * stripMap (p.1 + p.2 * I) ∉ ({-I, I} : Set ℂ) ∧
      turnCoord (-I) (turnCoord I p) = p := by
  have hw := re_coord_mem hp
  have hn : ‖I * stripMap (p.1 + p.2 * I)‖ ≤ 1 := by
    simpa using mem_closedBall_zero_iff.1 (StripDisc.stripMap_mem_closedBall hw)
  have hone : stripMap 1 = 1 := by
    have hne : cexp (Real.pi * I * 1) + I ≠ 0 :=
      exp_pi_I_mul_add_I_ne_zero (w := 1) (by simp) (by simp)
    have he : cexp (Real.pi * I * 1) = -1 := by rw [mul_one, exp_pi_mul_I]
    rw [stripMap, div_eq_iff hne, he]
    linear_combination I_mul_I
  have hnI : I * stripMap (p.1 + p.2 * I) ≠ -I := fun h => h0 (by
    have h' : stripMap (p.1 + p.2 * I) = -1 := mul_left_cancel₀ I_ne_zero (by rw [h]; ring)
    have h'' := (stripMap_eq_neg_one_iff hw).1 h'
    exact Prod.ext (by simpa using congrArg Complex.re h'') (by simpa using congrArg Complex.im h''))
  have hI : I * stripMap (p.1 + p.2 * I) ≠ I := fun h => h1 (by
    have h' : stripMap (p.1 + p.2 * I) = stripMap 1 :=
      (mul_left_cancel₀ I_ne_zero (by rw [h, mul_one])).trans hone.symm
    have h'' := congrArg stripInv h'
    rw [stripInv_stripMap hw, stripInv_stripMap (by simp)] at h''
    exact Prod.ext (by simpa using congrArg Complex.re h'') (by simpa using congrArg Complex.im h''))
  have hinv := stripMap_stripInv_of_ne hn hnI hI
  refine ⟨⟨re_stripInv_mem hn hnI hI, mem_univ _⟩, ?_, fun h => h.elim hnI hI, ?_⟩
  · rw [coe_turnCoord, discChart, hinv, discChart, ← mul_assoc, show -I * I = 1 by simp]
  · show Complex.equivRealProdCLM _ = p
    rw [coe_turnCoord, hinv, ← mul_assoc, show -I * I = 1 by simp, one_mul, stripInv_stripMap hw]
    simp

/-- Near the puncture the time in the chart at `-1` is far back. -/
theorem eventually_turnCoord_I_lt (c : ℝ) :
    ∀ᶠ p in 𝓝[Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) \ {0}] (0 : ℝ × ℝ),
      (turnCoord I p).2 < c := by
  have hc : Tendsto (fun p : ℝ × ℝ => I * stripMap (p.1 + p.2 * I))
      (𝓝[Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) \ {0}] 0) (𝓝[≠] (-I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun p hp h => ?_⟩
    · have h : ContinuousAt (fun p : ℝ × ℝ => I * stripMap (p.1 + p.2 * I)) 0 := by
        refine continuousAt_const.mul ((StripDisc.contDiffAt_stripMap (n := 0) ?_).continuousAt.comp
          (f := fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) (by fun_prop))
        exact exp_pi_I_mul_add_I_ne_zero (by simp) (by simp)
      have h' : Tendsto (fun p : ℝ × ℝ => I * stripMap (p.1 + p.2 * I)) (𝓝 0) (𝓝 (-I)) := by
        have := h.tendsto
        simpa [stripMap_zero_eq] using this
      exact h'.mono_left nhdsWithin_le_nhds
    · refine hp.2 ?_
      have h' : stripMap (p.1 + p.2 * I) = -1 :=
        mul_left_cancel₀ I_ne_zero (by rw [mem_singleton_iff.1 h]; ring)
      have h'' := (stripMap_eq_neg_one_iff (re_coord_mem hp.1)).1 h'
      exact Prod.ext (by simpa using congrArg Complex.re h'')
        (by simpa using congrArg Complex.im h'')
  have h := tendsto_stripInv_inv_mul_atBot one_ne_zero
  simp only [inv_one, one_mul] at h
  filter_upwards [(h.comp hc).eventually_lt_atBot c] with p hp
  simpa [turnCoord] using hp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X} {f : ℂ → X}
  {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- Inside the disc, over a turned chart in which the map solves the equation, it is smooth and
solves the equation. -/
theorem contMDiffAt_and_equation_of_cornerForm {r : ℂ} (hr : ‖r‖ = 1) {D : Set (ℝ × ℝ)}
    (hJ : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      J z x (J z x v) = -v)
    (hsol : IsStripSolution T₀ T₁ (fun p => J (discChart r (p.1 + p.2 * I))) D (cornerForm r f))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hzD : ((stripInv (r⁻¹ * z)).re, (stripInv (r⁻¹ * z)).im) ∈ D) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f z ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z I = J z (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ)) := by
  have hr0 : r ≠ 0 := fun h => by simp [h] at hr
  set w := r⁻¹ * z with hw
  have hwb : w ∈ Metric.ball (0 : ℂ) 1 := by simpa [hw, hr] using hz
  have hrw : r * w = z := mul_inv_cancel_left₀ hr0 z
  set g : ℂ → X := fun y => f (r * y) with hg
  have hsol' : IsStripSolution T₀ T₁ (fun p => J (r * discChart 1 (p.1 + p.2 * I))) D
      (cornerForm 1 g) := by
    have h1 : cornerForm 1 g = cornerForm r f := by
      funext p; simp [cornerForm, discChart, hg]
    rw [h1]
    simpa [discChart] using hsol
  have hJ' : ∀ y ∈ Metric.ball (0 : ℂ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      J (r * y) x (J (r * y) x v) = -v := fun y hy => hJ _ (by simpa [hr] using hy)
  have heq := mfderiv_I_eq_of_isStripSolution (J := fun y => J (r * y)) hJ' hsol' hwb hzD
  have hcm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ g w := by
    have hwv : w ∈ Metric.closedBall (0 : ℂ) 1 \ {-I, I} :=
      ⟨Metric.ball_subset_closedBall hwb, fun h => by
        rcases h with h | h <;> simp [mem_singleton_iff.1 h] at hwb⟩
    refine (contMDiffWithinAt_of_cornerForm (J₁ := fun p => J (r * discChart 1 (p.1 + p.2 * I)))
      hsol' hwv hzD).contMDiffAt ?_
    exact mem_of_superset (Metric.isOpen_ball.mem_nhds hwb) fun y hy =>
      ⟨Metric.ball_subset_closedBall hy, fun h => by
        rcases h with h | h <;> simp [mem_singleton_iff.1 h] at hy⟩
  have hfun : f = fun y => g (r⁻¹ * y) := by
    funext y
    simp [hg, mul_inv_cancel_left₀ hr0]
  have hd : HasDerivAt (fun y : ℂ => r⁻¹ * y) r⁻¹ z := by
    simpa using (hasDerivAt_id z).const_mul r⁻¹
  constructor
  · rw [hfun]
    exact hcm.comp z (f := fun y : ℂ => r⁻¹ * y)
      (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt
  · have hJz := hJ z hz
    rw [← hrw] at hJz ⊢
    have key := HeegaardFloer.mfderiv_comp_I_eq (f := g) (g := fun y : ℂ => r⁻¹ * y) (w := z)
      (j := J (r * w) (g w)) (hJz _) (hcm.mdifferentiableAt (by simp)) hd heq
    rw [hrw] at key ⊢
    conv_lhs => rw [hfun]
    conv_rhs => rw [hfun]
    exact key

end FloerAnalysis
