/-
The sum in the torus of a function over the points of a strip, and its lift to the plane.
-/
import Canon.Lemmas.FloerAnalysis.Stab.Model
import Canon.Lemmas.FloerAnalysis.EN.Bound
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Sums in the torus over the points of a strip

For a map `π` of a surface to the torus of two angles the sum of the `π p - c` over the points of
a tuple, `c` the point opposite to the crossing, gives a function with values in the torus, added
to `c`.  Along a strip in a symmetric product it lifts to the plane, and near every time the lift
is the sum of the chart values along a representative, up to a constant.  In the stabilisation
of the minus complex `π` reads the torus coordinate in the neck.

## Main definitions

* `FloerAnalysis.Stab.torusSum π`: the sum.

## Main results

* `FloerAnalysis.Stab.exists_lift_torusSum`: the lift, zero on the axes along the edges.
* `FloerAnalysis.Stab.eventually_lift_eq`: its local form.
-/

open Set Filter Topology Metric SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

open HeegaardFloer

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The sum over an unordered tuple of the differences to the centre, added to the centre. -/
def torusSum (π : S → AngleTorus) (x : SymmetricProductSpace S d) : AngleTorus :=
  AngleTorus.mk (torusCenter.1 * ((points x).map fun p => (π p).1 / torusCenter.1).prod)
    (torusCenter.2 * ((points x).map fun p => (π p).2 / torusCenter.2).prod)

/-- The sum over an ordered representative. -/
theorem torusSum_mk (π : S → AngleTorus) (p : Fin d → S) :
    torusSum π (SymmetricProductSpace.mk p) =
      AngleTorus.mk (torusCenter.1 * ∏ k, (π (p k)).1 / torusCenter.1)
        (torusCenter.2 * ∏ k, (π (p k)).2 / torusCenter.2) := by
  rw [torusSum, points_mk, Multiset.map_coe, Multiset.map_coe, Multiset.prod_coe,
    Multiset.prod_coe, List.map_ofFn, List.map_ofFn, List.prod_ofFn, List.prod_ofFn]
  rfl

/-- The sum is continuous. -/
theorem continuous_torusSum {π : S → AngleTorus} (hπ : Continuous π) :
    Continuous (torusSum π : SymmetricProductSpace S d → AngleTorus) := by
  have h1 : Continuous fun p => (π p).1 := AngleTorus.continuous_fst.comp hπ
  have h2 : Continuous fun p => (π p).2 := AngleTorus.continuous_snd.comp hπ
  rw [isQuotientMap_mk.continuous_iff]
  simp only [Function.comp_def, torusSum_mk]
  exact AngleTorus.continuous_mk
    (continuous_const.mul (continuous_finsetProd _ fun k _ =>
      (h1.comp (continuous_apply k)).div_const _))
    (continuous_const.mul (continuous_finsetProd _ fun k _ =>
      (h2.comp (continuous_apply k)).div_const _))

/-- A tuple of which one point only is off the centre has that point's value as its sum. -/
theorem torusSum_eq_of_forall_eq {π : S → AngleTorus} {p : Fin d → S} {k : Fin d}
    (h : ∀ j ≠ k, π (p j) = torusCenter) : torusSum π (SymmetricProductSpace.mk p) = π (p k) := by
  rw [torusSum_mk, Finset.prod_eq_single_of_mem k (Finset.mem_univ k) fun j _ hj => by
      rw [h j hj, div_self'],
    Finset.prod_eq_single_of_mem k (Finset.mem_univ k) fun j _ hj => by rw [h j hj, div_self']]
  rw [mul_div_cancel, mul_div_cancel]
  rfl

/-- The strip is simply connected. -/
theorem simplyConnectedSpace_strip :
    SimplyConnectedSpace ↥(Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have := ((convex_Icc (0 : ℝ) 1).prod (convex_univ (𝕜 := ℝ) (E := ℝ))).contractibleSpace
    ⟨(0, 0), by simp⟩
  infer_instance

/-- A function of the strip with values in the circle that is one on the edge `s = a` has a
continuous angle that vanishes there. -/
theorem exists_angle {f : ℝ × ℝ → Circle} (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ univ)) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hedge : ∀ t, f (a, t) = 1) :
    ∃ θ : ℝ × ℝ → ℝ, ContinuousOn θ (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Circle.exp (θ z) = f z) ∧ ∀ t, θ (a, t) = 0 := by
  classical
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hT
  have hTc : Convex ℝ T := (convex_Icc (0 : ℝ) 1).prod convex_univ
  have : SimplyConnectedSpace T := simplyConnectedSpace_strip
  have : LocallyPathConnectedSpace T := hTc.locallyPathConnectedSpace
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (A := T) ⟨T.domRestrict f, hf.domRestrict⟩ ⟨(a, 0), ha, mem_univ _⟩ 0
    (by rw [Circle.exp_zero]; exact (hedge 0).symm)
  have hG' : ∀ z (hz : z ∈ T), Circle.exp (G ⟨z, hz⟩) = f z := fun z hz => congrFun hG ⟨z, hz⟩
  refine ⟨fun z => if h : z ∈ T then G ⟨z, h⟩ else 0, ?_, fun z hz => ?_, fun t => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine G.continuous.congr fun z => ?_
    simp [Set.domRestrict_apply]
  · simp only [dif_pos hz, hG' z hz]
  · have hmem : ∀ u : ℝ, (a, u) ∈ T := fun u => ⟨ha, mem_univ _⟩
    have hline : Continuous fun u : ℝ => G ⟨(a, u), hmem u⟩ := G.continuous.comp (by fun_prop)
    have h : G ⟨(a, t), hmem t⟩ = G ⟨(a, 0), hmem 0⟩ :=
      Circle.isCoveringMap_exp.const_of_comp hline
        (fun u u' => by rw [hG', hG', hedge, hedge]) t 0
    simp only [dif_pos (hmem t)]
    exact h.trans hG0

/-- Two continuous angles of one function differ near a point by a constant. -/
theorem eventually_angle_eq {X : Type*} [TopologicalSpace X] {s : Set X} {θ θ' : X → ℝ} {z : X}
    (hθ : ContinuousWithinAt θ s z) (hθ' : ContinuousWithinAt θ' s z) (hz : z ∈ s)
    (h : ∀ᶠ w in 𝓝[s] z, Circle.exp (θ w) = Circle.exp (θ' w)) :
    ∀ᶠ w in 𝓝[s] z, θ w = θ' w + (θ z - θ' z) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h.self_of_nhdsWithin hz)
  have hsub : ContinuousWithinAt (fun w => θ w - θ' w) s z := hθ.sub hθ'
  filter_upwards [h, hsub.eventually (Metric.ball_mem_nhds _ (mul_pos two_pos Real.pi_pos))]
    with w hw hball
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hw
  rw [Real.dist_eq, hn, hm, show θ' w + n * (2 * Real.pi) - θ' w - (θ' z + m * (2 * Real.pi) - θ' z) =
    ((n - m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, abs_mul, abs_of_pos Real.two_pi_pos] at hball
  have h1 : |((n - m : ℤ) : ℝ)| < 1 := by
    nlinarith [abs_nonneg (((n - m : ℤ) : ℝ)), Real.two_pi_pos]
  have h0 : n = m := by
    have h2 : |n - m| < 1 := by exact_mod_cast h1
    rw [abs_lt] at h2
    omega
  rw [hn, hm, h0]
  ring

/-- **The lift.**  Where the edges lie on the two circles through the crossing, the sum along a
continuous strip has a continuous lift to the plane, real on the edge `s = 0` and imaginary on
the edge `s = 1`. -/
theorem exists_lift_torusSum {π : S → AngleTorus} (hπ : Continuous π)
    {v : ℝ × ℝ → SymmetricProductSpace S d} (hv : ContinuousOn v (Icc (0 : ℝ) 1 ×ˢ univ))
    (h₀ : ∀ t, (torusSum π (v (0, t))).2 = 1) (h₁ : ∀ t, (torusSum π (v (1, t))).1 = 1) :
    ∃ F : ℝ × ℝ → ℂ, ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (F z) = torusSum π (v z)) ∧
      (∀ t, (F (0, t)).im = 0) ∧ ∀ t, (F (1, t)).re = 0 := by
  have hc := (continuous_torusSum hπ).comp_continuousOn hv
  obtain ⟨θ, hθc, hθ, hθ1⟩ := exists_angle (AngleTorus.continuous_fst.comp_continuousOn hc)
    (right_mem_Icc.2 zero_le_one) h₁
  obtain ⟨η, hηc, hη, hη0⟩ := exists_angle (AngleTorus.continuous_snd.comp_continuousOn hc)
    (left_mem_Icc.2 zero_le_one) h₀
  refine ⟨fun z => (θ z : ℂ) + η z * Complex.I,
    (Complex.continuous_ofReal.comp_continuousOn hθc).add
      ((Complex.continuous_ofReal.comp_continuousOn hηc).mul continuousOn_const),
    fun z hz => ?_, fun t => by simp [hη0], fun t => by simp [hθ1]⟩
  simp only [AngleTorus.proj, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, hθ z hz, hη z hz]
  rfl

/-- The point itself from its angle about another point. -/
theorem mul_exp_angleChart {g : Circle} {u : Circle} (hu : u ∈ (AngleTorus.angleChart g).source) :
    g * Circle.exp (AngleTorus.angleChart g u) = u :=
  (AngleTorus.angleChart g).left_inv hu

/-- **The local form of a lift.**  Near a time at which a representative is continuous the lift is,
up to a constant, the sum of the chart values of the representative. -/
theorem eventually_lift_eq {π : S → AngleTorus} (hπ : Continuous π)
    {v : ℝ × ℝ → SymmetricProductSpace S d} {s : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℂ}
    (hF : ∀ w ∈ s, AngleTorus.proj (F w) = torusSum π (v w)) {z : ℝ × ℝ} (hz : z ∈ s)
    (hFc : ContinuousWithinAt F s z) {P : ℝ × ℝ → Fin d → S} (hP : ContinuousWithinAt P s z)
    (hPv : ∀ᶠ w in 𝓝[s] z, SymmetricProductSpace.mk (P w) = v w) :
    ∀ᶠ w in 𝓝[s] z,
      F w = ∑ k, chartAt ℂ (π (P z k)) (π (P w k)) +
        (F z - ∑ k, chartAt ℂ (π (P z k)) (π (P z k))) := by
  have hk : ∀ k, ContinuousWithinAt (fun w => π (P w k)) s z := fun k =>
    hπ.continuousAt.comp_continuousWithinAt ((continuous_apply k).continuousAt.comp_continuousWithinAt hP)
  have hsrc : ∀ᶠ w in 𝓝[s] z, ∀ k, π (P w k) ∈ (chartAt ℂ (π (P z k))).source :=
    eventually_all.2 fun k => (hk k).eventually
      ((chartAt ℂ (π (P z k))).open_source.mem_nhds (mem_chart_source _ _))
  set σ : ℝ × ℝ → ℂ := fun w => ∑ k, chartAt ℂ (π (P z k)) (π (P w k)) with hσ
  have hσc : ContinuousWithinAt σ s z := tendsto_finsetSum _ fun k _ =>
    ContinuousAt.comp_continuousWithinAt (g := chartAt ℂ (π (P z k)))
      (f := fun w => π (P w k)) ((chartAt ℂ (π (P z k))).continuousAt (mem_chart_source _ _)) (hk k)
  have hexp : ∀ {c : Fin d → Circle} {u : Fin d → Circle} (e : Fin d → ℝ),
      (∀ k, c k * Circle.exp (e k) = u k) → ∏ k, u k = (∏ k, c k) * Circle.exp (∑ k, e k) := by
    intro c u e h
    have hsum : ∀ t : Finset (Fin d), Circle.exp (∑ k ∈ t, e k) = ∏ k ∈ t, Circle.exp (e k) :=
      fun t => Finset.induction_on t (by simp) fun a t ha ih => by
        rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]
    rw [hsum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => (h k).symm
  have hz0 := hPv.self_of_nhdsWithin hz
  have key : ∀ᶠ w in 𝓝[s] z,
      Circle.exp (F w).re = Circle.exp ((F z).re - (σ z).re + (σ w).re) ∧
      Circle.exp (F w).im = Circle.exp ((F z).im - (σ z).im + (σ w).im) := by
    filter_upwards [hPv, hsrc, self_mem_nhdsWithin] with w hw hws hwm
    have hFw := hF w hwm
    have hFz := hF z hz
    rw [← hw, torusSum_mk] at hFw
    rw [← hz0, torusSum_mk] at hFz
    have h1 : ∀ x k, π x ∈ (chartAt ℂ (π (P z k))).source →
        (π (P z k)).1 * Circle.exp (chartAt ℂ (π (P z k)) (π x)).re = (π x).1 ∧
        (π (P z k)).2 * Circle.exp (chartAt ℂ (π (P z k)) (π x)).im = (π x).2 := by
      intro x k hx
      change π x ∈ (AngleTorus.chart _).source at hx
      change _ * Circle.exp (AngleTorus.chart _ _).re = _ ∧
        _ * Circle.exp (AngleTorus.chart _ _).im = _
      rw [AngleTorus.chart_apply]
      constructor <;> simp [mul_exp_angleChart hx.1, mul_exp_angleChart hx.2]
    have e1 := congrArg Prod.fst hFw
    have e2 := congrArg Prod.snd hFw
    have f1 := congrArg Prod.fst hFz
    have f2 := congrArg Prod.snd hFz
    have hsz : ∀ k, π (P z k) ∈ (chartAt ℂ (π (P z k))).source := fun k => mem_chart_source _ _
    have a1 := hexp _ fun k => (h1 (P w k) k (hws k)).1
    have a2 := hexp _ fun k => (h1 (P w k) k (hws k)).2
    have b1 := hexp _ fun k => (h1 (P z k) k (hsz k)).1
    have b2 := hexp _ fun k => (h1 (P z k) k (hsz k)).2
    simp only [hσ, Complex.re_sum, Complex.im_sum] at *
    simp only [AngleTorus.proj, AngleTorus.mk, Finset.prod_div_distrib] at e1 e2 f1 f2
    have hcancel : ∀ a b c e f : Circle, a * (b * f / c) = a * (b * e / c) / e * f :=
      fun a b c e f => Subtype.ext (by push_cast; field_simp [Circle.coe_ne_zero])
    constructor
    · rw [Circle.exp_add, Circle.exp_sub, e1, f1, a1]
      nth_rewrite 2 [b1]
      exact hcancel _ _ _ _ _
    · rw [Circle.exp_add, Circle.exp_sub, e2, f2, a2]
      nth_rewrite 2 [b2]
      exact hcancel _ _ _ _ _
  have hr := eventually_angle_eq (Complex.continuous_re.continuousAt.comp_continuousWithinAt hFc)
    ((continuousWithinAt_const (b := (F z).re - (σ z).re)).add
      (Complex.continuous_re.continuousAt.comp_continuousWithinAt hσc)) hz
    (key.mono fun w h => h.1)
  have hi := eventually_angle_eq (Complex.continuous_im.continuousAt.comp_continuousWithinAt hFc)
    ((continuousWithinAt_const (b := (F z).im - (σ z).im)).add
      (Complex.continuous_im.continuousAt.comp_continuousWithinAt hσc)) hz
    (key.mono fun w h => h.2)
  filter_upwards [hr, hi] with w h1 h2
  simp only [Function.comp_apply, Pi.add_apply] at h1 h2
  refine Complex.ext ?_ ?_
  · rw [Complex.add_re, Complex.sub_re]; linarith
  · rw [Complex.add_im, Complex.sub_im]; linarith

end FloerAnalysis.Stab
