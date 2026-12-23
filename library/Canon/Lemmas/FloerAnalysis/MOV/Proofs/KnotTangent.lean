/-
Fields tangent to a knot: their charts, their orbits and the heights which they raise.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.KeptBranches
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Manifold.TangentOrbits
import Mathlib.Analysis.Calculus.Darboux

/-!
# Fields tangent to a knot

In a chart in which a knot is the first axis a vector is tangent to the knot when its components
across the axis vanish.  The orbits of a field tangent to a knot stay in the knot, and a flow which
carries a knot from its source to its sink raises the height along both arcs.

## Main results

* `FloerAnalysis.mem_range_differential_iff_perp`: the tangent line of a knot in a chart.
* `FloerAnalysis.flow_mem_range_knot`: the orbits of a tangent field.
* `FloerAnalysis.sin_mul_deriv_height_pos`: the height along a knot which a flow carries.
-/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics
open scoped Manifold ContDiff Topology Real

namespace FloerAnalysis

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier}

/-- In a chart in which the knot is the axis the tangent vectors of the knot are those along the
axis. -/
theorem mem_range_differential_iff_perp (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier)
    (hax : ∀ x ∈ φ.source, x ∈ range K ↔ perp (φ x) = 0) {z : Circle} (hz : K z ∈ φ.source)
    (v : EuclideanSpace ℝ (Fin 3)) : v ∈ range (differential (𝓡 1) (𝓡 3) K z) ↔
      perp (differential (𝓡 3) (𝓡 3) φ (K z) v) = 0 := by
  have hi := hK.isEmbeddedSubmanifold
  have hd := mdifferentiable_chart hφ
  constructor
  · rintro ⟨u, rfl⟩
    have h0 : perpMap ∘ φ ∘ K =ᶠ[𝓝 z] fun _ => (0 : EuclideanSpace ℝ (Fin 3)) := by
      filter_upwards [hi.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds hz)] with w hw
      exact (hax _ hw).1 ⟨w, rfl⟩
    have h1 := (perpMap.hasMFDerivAt (x := φ (K z))).comp z
      ((hd.mdifferentiableAt hz).hasMFDerivAt.comp z
        (hi.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt)
    exact DFunLike.congr_fun (hasMFDerivAt_unique h1
      ((hasMFDerivAt_const (0 : EuclideanSpace ℝ (Fin 3)) z).congr_of_eventuallyEq h0)) u
  · intro hv
    set w := differential (𝓡 3) (𝓡 3) φ (K z) v
    have hl : HasDerivAt (fun s : ℝ => φ (K z) + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (φ (K z))
    have h0 : φ (K z) + (0 : ℝ) • w = φ (K z) := by simp
    have hs : HasMFDerivAt (𝓡 3) (𝓡 3) φ.symm (φ (K z) + (0 : ℝ) • w)
        (differential (𝓡 3) (𝓡 3) φ.symm (φ (K z))) := by
      rw [h0]
      exact (hd.mdifferentiableAt_symm (φ.map_source hz)).hasMFDerivAt
    refine hi.mem_range_mfderiv (t := 0) (γ := fun s : ℝ => φ.symm (φ (K z) + s • w))
      ((hs.comp 0 hl.hasFDerivAt.hasMFDerivAt).congr_mfderiv
        (ContinuousLinearMap.ext_ring ?_)) ?_ ?_
    · change differential (𝓡 3) (𝓡 3) φ.symm (φ (K z)) ((1 : ℝ) • w) = (1 : ℝ) • v
      rw [one_smul, one_smul]
      exact DFunLike.congr_fun (hd.symm_comp_deriv hz) v
    · filter_upwards [hl.continuousAt.preimage_mem_nhds
        (φ.open_target.mem_nhds (h0.symm ▸ φ.map_source hz))] with s hs
      refine (hax _ (φ.map_target hs)).2 ?_
      have h1 := (hax _ hz).1 ⟨z, rfl⟩
      change perpMap (φ (φ.symm (φ (K z) + s • w))) = 0
      rw [φ.right_inv hs, map_add, map_smul, show perpMap (φ (K z)) = 0 from h1,
        show perpMap w = 0 from hv, smul_zero, add_zero]
    · show φ.symm (φ (K z) + (0 : ℝ) • w) = K z
      rw [h0, φ.left_inv hz]

/-- The orbits of a smooth field tangent to a knot through its points stay in it. -/
theorem flow_mem_range_knot (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {X : M.carrier → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → M.carrier → M.carrier}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hφ : IsFlowOf φ X) (htan : ∀ z, X (K z) ∈ range (differential (𝓡 1) (𝓡 3) K z))
    (t : ℝ) (z : Circle) : φ t (K z) ∈ range K :=
  hK.isEmbeddedSubmanifold.mem_range_of_isMIntegralCurve hX htan (hφ.isIntegralCurve (K z))
    (t := 0) ⟨z, (hφ.map_zero _).symm⟩ t

/-- A function without critical points in an interval rises there when it is higher at the end. -/
private theorem deriv_pos_of_lt {g : ℝ → ℝ} (hg : Differentiable ℝ g) {a b : ℝ} (hab : a < b)
    (h : g a < g b) (hne : ∀ s ∈ Ioo a b, deriv g s ≠ 0) {s : ℝ} (hs : s ∈ Ioo a b) :
    0 < deriv g s := by
  obtain ⟨c, hc, hgc⟩ := exists_deriv_eq_slope g hab hg.continuous.continuousOn
    hg.differentiableOn
  have hpos : 0 < deriv g c := hgc ▸ div_pos (sub_pos.2 h) (sub_pos.2 hab)
  exact ((hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo a b)
    (fun u _ => (hg u).hasDerivAt.hasDerivWithinAt) hne).resolve_left
      fun hneg => (hneg c hc).not_gt hpos) s hs

/-- A flow which carries a knot raises the height along the upper arc and along the reversed lower
arc. -/
theorem sin_mul_deriv_height_pos {H : LinearZeroFlow M} (hcK : H.CarriesKnot K)
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) {f : M.carrier → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hg : IsGradientLike f H.field)
    (hcrit : ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i, p ∈ H.zeros i) (h0 : f (K 1) < f (K (-1)))
    {θ : ℝ} (hθ : Real.sin θ ≠ 0) : 0 < Real.sin θ * deriv (fun s => f (K (Circle.exp s))) θ := by
  have hi := hK.isEmbeddedSubmanifold
  set g := fun s => f (K (Circle.exp s))
  have hgd : Differentiable ℝ g := (contMDiff_iff_contDiff.1
    (hf.comp (hi.contMDiff.comp contMDiff_circleExp))).differentiable (by simp)
  have him : ∀ s, (Circle.exp s : ℂ).im = Real.sin s := fun s => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  -- the height is stationary at the ends only, since the field is tangent to the knot
  have hne : ∀ s, Real.sin s ≠ 0 → deriv g s ≠ 0 := fun s hs h => by
    have hx : ¬ IsCriticalPoint (𝓡 3) f (K (Circle.exp s)) := fun hx => by
      obtain ⟨i, hi⟩ := hcrit _ hx
      rw [← him] at hs
      rcases hcK.eq_or_eq_of_mem_zeros hi with e | e <;> simp [e] at hs
    obtain ⟨u, hu⟩ := hi.mem_range_mfderiv (t := 0) (γ := fun t => H.flow t (K (Circle.exp s)))
      (u := H.field (H.flow 0 (K (Circle.exp s)))) (H.isFlow.isIntegralCurve _ 0)
      (.of_forall fun t => hcK.flow_mem t _) (H.isFlow.map_zero _)
    rw [H.isFlow.map_zero] at hu
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one (K := ℝ) (V := EuclideanSpace ℝ (Fin 1))
      finrank_euclideanSpace_fin (Manifold.circleExpVelocity_ne_zero s) u
    have h1 : HasFDerivAt g ((differential (𝓡 3) 𝓘(ℝ, ℝ) f (K (Circle.exp s))).comp
        ((differential (𝓡 1) (𝓡 3) K (Circle.exp s)).comp
          (differential 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s))) s :=
      hasMFDerivAt_iff_hasFDerivAt.1 ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
        ((hi.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
          (Manifold.mdifferentiableAt_circleExp s).hasMFDerivAt))
    have h2 : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f (K (Circle.exp s)) (differential (𝓡 1) (𝓡 3) K
        (Circle.exp s) (a • Manifold.circleExpVelocity s)) := by
      rw [ha]
      exact hu ▸ hg.2.1 _ hx
    have h3 : differential (𝓡 3) 𝓘(ℝ, ℝ) f (K (Circle.exp s)) (differential (𝓡 1) (𝓡 3) K
        (Circle.exp s) (Manifold.circleExpVelocity s)) = 0 := h1.hasDerivAt.deriv.symm.trans h
    rw [map_smul, map_smul, h3, smul_zero] at h2
    exact lt_irrefl 0 h2
  -- the arc of the angle
  obtain ⟨a, b, hab, hb, hb', hb1⟩ : ∃ a b, a + b = θ ∧ -π < b ∧ b ≤ π ∧
      Circle.exp b = Circle.exp θ :=
    ⟨_, _, sub_add_cancel _ _, Complex.neg_pi_lt_arg _, Complex.arg_le_pi _, Circle.exp_arg _⟩
  have ha : ∀ s, Circle.exp (a + s) = Circle.exp s := fun s => by
    rw [← hab, Circle.exp_add, eq_comm, mul_eq_right] at hb1
    rw [Circle.exp_add, hb1, one_mul]
  have hsin : ∀ s, Real.sin (a + s) = Real.sin s := fun s => by rw [← him, ha, him]
  have hg1 : g a = f (K 1) := by
    show f (K (Circle.exp a)) = _
    rw [← add_zero a, ha, Circle.exp_zero]
  have hg2 : ∀ s, Circle.exp s = -1 → g (a + s) = f (K (-1)) := fun s hs => by
    show f (K (Circle.exp (a + s))) = _
    rw [ha, hs]
  have hθb : Real.sin θ = Real.sin b := by rw [← hab, hsin]
  rcases hθ.lt_or_gt with h | h
  · have h1 : b < 0 := by
      by_contra! h1
      exact (hθb ▸ h).not_ge (Real.sin_nonneg_of_nonneg_of_le_pi h1 hb')
    have h2 := deriv_pos_of_lt (g := fun s => -g s) hgd.neg (a := a + -π) (b := a) (s := θ)
      (by linarith [Real.pi_pos]) (by
        rw [hg1, hg2 _ (Circle.ext (by simp))]
        exact neg_lt_neg h0) (fun s hs => ?_) ⟨by linarith, by linarith⟩
    · rw [deriv.fun_neg, neg_pos] at h2
      exact mul_pos_of_neg_of_neg h h2
    · rw [deriv.fun_neg, neg_ne_zero]
      refine hne s ?_
      rw [← add_sub_cancel a s, hsin]
      exact (Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.2 hs.2) (by linarith [hs.1])).ne
  · have h1 : 0 < b := by
      by_contra! h1
      exact (hθb ▸ h).not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le h1 hb.le)
    have h2 : b ≠ π := fun e => by
      rw [hθb, e, Real.sin_pi] at h
      exact lt_irrefl 0 h
    refine mul_pos h (deriv_pos_of_lt hgd (a := a) (b := a + π) (by linarith [Real.pi_pos]) ?_
      (fun s hs => hne s ?_) ⟨by linarith, by linarith [lt_of_le_of_ne hb' h2]⟩)
    · rw [hg1, hg2 _ (Circle.ext (by simp))]
      exact h0
    · rw [← add_sub_cancel a s, hsin]
      exact (Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hs.1) (by linarith [hs.2])).ne'

end FloerAnalysis

end
