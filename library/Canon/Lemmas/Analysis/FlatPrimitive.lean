/-
Primitives of flat one-forms with values in a normed algebra.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall

/-!
# Primitives of flat one-forms with values in a normed algebra

Let `a` be a smooth one-form on a ball of a finite-dimensional space with values in a
finite-dimensional normed algebra, and let it be flat: `da + a ∧ a = 0`.  Transport from the
centre along the rays solves `h' = h a` and gives a smooth function `g` that is one at the centre
and has `dg = g a` on every smaller ball.

The transport is read off the flow of a vector field with compact support on the triples of a
point, a direction and a value.  By Grönwall's inequality the solutions on the unit time interval
stay in a fixed compact set, on which the field is not cut off.

## Main results

* `FlatPrimitive.exists_rayTransport`: the transport along the rays, smooth in time and direction.
* `FlatPrimitive.exists_primitive`: the function `g`.
* `FlatPrimitive.exists_primitive_of_convex`: the same on a convex set, flatness asked there
  alone, for forms on domains with boundary.
-/

open Set Metric
open scoped ContDiff Topology

noncomputable section

namespace FlatPrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ 𝔸] in
/-- A solution of `P' = P c` on `[0, 1]` with continuous coefficient that starts at zero is
zero. -/
theorem eq_zero_of_hasDerivAt_mul {P c : ℝ → 𝔸} (hc : ContinuousOn c (Icc 0 1))
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt P (P t * c t) t) (h0 : P 0 = 0) :
    P 1 = 0 := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
    (f' := fun t => P t * c t) (fun t ht => (hP t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hP t (Ico_subset_Icc_self ht)).hasDerivWithinAt) h0
    (fun t ht => ?_) 1 (right_mem_Icc.2 zero_le_one)
  calc ‖P t * c t‖ ≤ ‖P t‖ * ‖c t‖ := norm_mul_le _ _
    _ ≤ ‖P t‖ * K := mul_le_mul_of_nonneg_left (hK t (Ico_subset_Icc_self ht)) (norm_nonneg _)
    _ = K * ‖P t‖ := mul_comm _ _

/-- A form that is smooth on a ball agrees on every smaller ball with a form that is smooth
everywhere and has its values among the multiples of those of the given one. -/
theorem exists_contDiff_eqOn_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : E → V} {c : E} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (ha : ContDiffOn ℝ ∞ a (ball c R)) :
    ∃ b : E → V, ContDiff ℝ ∞ b ∧ EqOn b a (closedBall c r) ∧
      ∀ x, ∃ s : ℝ, b x = s • a x ∧ (x ∉ ball c R → s = 0) := by
  let χ : ContDiffBump c := ⟨r, (r + R) / 2, hr, by linarith⟩
  refine ⟨fun x => χ x • a x, contDiff_iff_contDiffAt.2 fun x => ?_,
    fun x hx => by simp [χ.one_of_mem_closedBall hx],
    fun x => ⟨χ x, rfl, fun hx => χ.zero_of_le_dist ?_⟩⟩
  · by_cases hx : x ∈ ball c R
    · exact χ.contDiffAt.smul (ha.contDiffAt (isOpen_ball.mem_nhds hx))
    · have hx' : x ∉ tsupport χ := fun h => by
        rw [χ.tsupport_eq, mem_closedBall] at h
        rw [mem_ball, not_lt] at hx
        have : R ≤ (r + R) / 2 := hx.trans h
        linarith
      refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with z hz
      simp [hz]
  · rw [mem_ball, not_lt] at hx
    show (r + R) / 2 ≤ dist x c
    linarith

/-- **Transport along the rays.**  For a smooth one-form `a` there is a smooth function of a time
and a direction that solves `h' = h a` along the rays from `c` up to time one and starts at
one. -/
theorem exists_rayTransport {a : E → E →L[ℝ] 𝔸} (ha : ContDiff ℝ ∞ a) (c : E) (r : ℝ) :
    ∃ G : ℝ × E → 𝔸, ContDiff ℝ ∞ G ∧ (∀ v, G (0, v) = 1) ∧
      ∀ v, ‖v‖ < r → ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => G (s, v)) (G (t, v) * a (c + t • v) v) t := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall c |r|).exists_bound_of_continuousOn
    ha.continuous.continuousOn
  let B : ℝ := ‖(1 : 𝔸)‖ * Real.exp (max M 0 * |r|)
  let N : ℝ := ‖c‖ + |r| + B + 1
  have hN : 0 < N := by positivity
  let χ : ContDiffBump (0 : E × E × 𝔸) := ⟨N, N + 1, hN, by linarith⟩
  let W : E × E × 𝔸 → E × E × 𝔸 := fun p => χ p • (p.2.1, (0 : E), p.2.2 * a p.1 p.2.1)
  have hW : ContDiff ℝ ∞ W := χ.contDiff.smul <| (contDiff_fst.comp contDiff_snd).prodMk <|
    contDiff_const.prodMk <| (contDiff_snd.comp contDiff_snd).mul <|
      (ha.comp contDiff_fst).clm_apply (contDiff_fst.comp contDiff_snd)
  have hWs : HasCompactSupport W := χ.hasCompactSupport.smul_right
  obtain ⟨Φ, hΦ, hΦ0, hΦd, -, -⟩ := SmoothFlow.exists_contDiff_flow hW hWs
  let p : ℝ → E → E × E × 𝔸 := fun t v => Φ t (c, v, 1)
  have hp : ContDiff ℝ ∞ fun q : ℝ × E => p q.1 q.2 :=
    hΦ.comp (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_const)))
  refine ⟨fun q => (p q.1 q.2).2.2, (contDiff_snd.comp contDiff_snd).comp hp,
    fun v => by simp [p, hΦ0], fun v hv t ht => ?_⟩
  have hd : ∀ s, HasDerivAt (fun u => p u v) (W (p s v)) s := fun s => hΦd s _
  have hdir : ∀ s, (p s v).2.1 = v := by
    intro s
    have h : ∀ u, HasDerivAt (fun u => (p u v).2.1) (0 : E) u := fun u => by
      have := (((ContinuousLinearMap.fst ℝ E 𝔸).comp
        (ContinuousLinearMap.snd ℝ E (E × 𝔸))).hasFDerivAt).comp_hasDerivAt u (hd u)
      simpa [W, Function.comp_def] using this
    have h1 := is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt)
      (fun u => (h u).deriv) s 0
    simpa [p, hΦ0] using h1
  have hval : ∀ s, HasDerivAt (fun u => (p u v).2.2)
      (χ (p s v) • ((p s v).2.2 * a (p s v).1 v)) s := fun s => by
    have := (((ContinuousLinearMap.snd ℝ E 𝔸).comp
      (ContinuousLinearMap.snd ℝ E (E × 𝔸))).hasFDerivAt).comp_hasDerivAt s (hd s)
    simpa [W, Function.comp_def, hdir s] using this
  have hpos : ∀ s, HasDerivAt (fun u => (p u v).1) (χ (p s v) • v) s := fun s => by
    have := ((ContinuousLinearMap.fst ℝ E (E × 𝔸)).hasFDerivAt).comp_hasDerivAt s (hd s)
    simpa [W, Function.comp_def, hdir s] using this
  have hr : ‖v‖ ≤ |r| := hv.le.trans (le_abs_self r)
  have hnear : ∀ s ∈ Icc (0 : ℝ) 1, ‖(p s v).1 - c‖ ≤ |r| := by
    intro s hs
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hpos u).hasDerivWithinAt) (C := ‖v‖) (fun u _ => ?_)
      (left_mem_Icc.2 zero_le_one) hs
    · rw [sub_zero, Real.norm_of_nonneg hs.1, show (p 0 v).1 = c by simp [p, hΦ0]] at this
      exact (this.trans (mul_le_of_le_one_right (norm_nonneg _) hs.2)).trans hr
    · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
  have hgrow : ∀ s ∈ Icc (0 : ℝ) 1, ‖(p s v).2.2‖ ≤ B := by
    intro s hs
    have := norm_le_gronwallBound_of_norm_deriv_right_le (δ := ‖(1 : 𝔸)‖) (K := max M 0 * |r|)
      (ε := 0) (f := fun u => (p u v).2.2) (fun u _ => (hval u).continuousAt.continuousWithinAt)
      (fun u _ => (hval u).hasDerivWithinAt) (by simp [p, hΦ0]) (fun u hu => ?_) s hs
    · rw [gronwallBound_ε0, sub_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_of_le_one_right (by positivity) hs.2)) (norm_nonneg _))
    · rw [norm_smul, Real.norm_of_nonneg χ.nonneg, add_zero]
      calc χ (p u v) * ‖(p u v).2.2 * a (p u v).1 v‖ ≤ ‖(p u v).2.2 * a (p u v).1 v‖ :=
            mul_le_of_le_one_left (norm_nonneg _) χ.le_one
        _ ≤ ‖(p u v).2.2‖ * ‖a (p u v).1 v‖ := norm_mul_le _ _
        _ ≤ ‖(p u v).2.2‖ * (max M 0 * |r|) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            refine ((a (p u v).1).le_opNorm v).trans ?_
            exact mul_le_mul ((hM _ (mem_closedBall_iff_norm.2
              (hnear u (Ico_subset_Icc_self hu)))).trans (le_max_left M 0)) hr (norm_nonneg _)
              (le_max_right M 0)
        _ = _ := mul_comm _ _
  have hone : ∀ s ∈ Icc (0 : ℝ) 1, χ (p s v) = 1 := by
    intro s hs
    refine χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    have h1 := norm_le_norm_add_norm_sub' (p s v).1 c
    have h2 := hnear s hs
    have h3 := hgrow s hs
    simp only [Prod.norm_def, max_le_iff, hdir s]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [χ, N] <;>
      linarith [norm_nonneg c, norm_nonneg (p s v).2.2, abs_nonneg r]
  have hline : (p t v).1 = c + t • v := by
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => (p u v).1 - u • v) (C := 0) (f' := fun _ => (0 : E))
      (fun u hu => (((hpos u).sub ((hasDerivAt_id u).smul_const v)).congr_deriv
        (by simp [hone u hu])).hasDerivWithinAt) (fun u _ => by simp)
      (left_mem_Icc.2 zero_le_one) ht
    have h0 : (p 0 v).1 = c := by simp [p, hΦ0]
    simp only [h0, zero_smul, sub_zero, zero_mul, norm_le_zero_iff] at this
    rw [← sub_eq_zero, ← this]
    abel
  simpa [hone t ht, hline] using hval t

/-- **A one-form that is flat on a convex set has a primitive there near each of its points.**
The form is smooth everywhere; its flatness is asked on the convex set alone, so that the centre
may be a boundary point. -/
theorem exists_primitive_of_convex {b : E → E →L[ℝ] 𝔸} (hb : ContDiff ℝ ∞ b) {K : Set E}
    (hK : Convex ℝ K) {c : E} (hc : c ∈ K) {r : ℝ} (hr : 0 < r)
    (hflat : ∀ x ∈ K ∩ ball c r, ∀ u v,
      fderiv ℝ b x u v - fderiv ℝ b x v u + (b x u * b x v - b x v * b x u) = 0) :
    ∃ g : E → 𝔸, ContDiff ℝ ∞ g ∧ g c = 1 ∧ ∀ y ∈ K ∩ ball c r,
      HasFDerivAt g ((ContinuousLinearMap.mul ℝ 𝔸 (g y)).comp (b y)) y := by
  obtain ⟨G, hG, hG0, hGd⟩ := exists_rayTransport hb c r
  have hGdiff : Differentiable ℝ G := hG.differentiable (by simp)
  refine ⟨fun y => G (1, y - c), hG.comp (contDiff_const.prodMk (contDiff_id.sub contDiff_const)),
    ?_, fun y hy => ?_⟩
  · -- along the constant ray the transport stays one
    have h := eq_zero_of_hasDerivAt_mul (P := fun t => G (t, 0) - 1) (c := fun _ => (0 : 𝔸))
      continuousOn_const (fun t ht => ?_) (by simp [hG0])
    · simpa [sub_eq_zero] using h
    · simpa using (hGd 0 (by simpa using hr) t ht).sub_const 1
  obtain ⟨v, rfl⟩ : ∃ v, y = c + v := ⟨y - c, by abel⟩
  have hv : ‖v‖ < r := by simpa using hy.2
  -- the derivative in a direction `w`
  have hkey : ∀ w, fderiv ℝ G (1, v) ((0 : ℝ), w) = G (1, v) * b (c + v) w := by
    intro w
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, c + t • v ∈ K ∩ ball c r := by
      intro t ht
      refine ⟨?_, ?_⟩
      · simpa using hK.add_smul_sub_mem hc hy.1 ht
      · simp only [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.1]
        nlinarith [norm_nonneg v, ht.1, ht.2]
    have hline : ∀ t, HasDerivAt (fun s : ℝ => c + s • v) v t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const v).const_add c
    have hP : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
        (fun s => fderiv ℝ G (s, v) ((0 : ℝ), w) - s • (G (s, v) * b (c + s • v) w))
        ((fderiv ℝ G (t, v) ((0 : ℝ), w) - t • (G (t, v) * b (c + t • v) w)) *
          b (c + t • v) v) t := by
      intro t ht
      set x := c + t • v with hx
      -- the derivative of the time derivative in the direction `w`
      have hG2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (t, v)) (t, v) :=
        (((hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _).hasFDerivAt
      have hsym : fderiv ℝ (fderiv ℝ G) (t, v) ((1 : ℝ), (0 : E)) ((0 : ℝ), w) =
          fderiv ℝ (fderiv ℝ G) (t, v) ((0 : ℝ), w) ((1 : ℝ), (0 : E)) :=
        ((hG.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).contDiffAt.isSymmSndFDerivAt
          (by simp)).eq _ _
      have htime : ∀ u, ‖u‖ < r →
          fderiv ℝ G (t, u) ((1 : ℝ), (0 : E)) = G (t, u) * b (c + t • u) u := fun u hu =>
        ((hGdiff (t, u)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t u))).unique (hGd u hu t ht)
      have hG1 : HasFDerivAt (fun u => G (t, u))
          ((fderiv ℝ G (t, v)).comp (ContinuousLinearMap.inr ℝ ℝ E)) v :=
        (hGdiff (t, v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right t v)
      have hb1 : HasFDerivAt (fun u => b (c + t • u))
          ((fderiv ℝ b x).comp (t • ContinuousLinearMap.id ℝ E)) v :=
        ((hb.differentiable (by simp)) x).hasFDerivAt.comp v
          (((hasFDerivAt_id v).const_smul t).const_add c)
      have hL : HasFDerivAt (fun u => fderiv ℝ G (t, u) ((1 : ℝ), (0 : E))) _ v :=
        ((ContinuousLinearMap.apply ℝ 𝔸 ((1 : ℝ), (0 : E))).hasFDerivAt).comp v
          (hG2.comp v (hasFDerivAt_prodMk_right t v))
      have hev : (fun u => fderiv ℝ G (t, u) ((1 : ℝ), (0 : E))) =ᶠ[𝓝 v]
          fun u => G (t, u) * b (c + t • u) u := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hv)] with u hu
        exact htime u (mem_ball_zero_iff.1 hu)
      have heq := congrArg (fun L : E →L[ℝ] 𝔸 => L w)
        ((hL.congr_of_eventuallyEq hev.symm).unique
          (hG1.mul' (hb1.clm_apply (hasFDerivAt_id v))))
      have hQ : HasDerivAt (fun s => fderiv ℝ G (s, v) ((0 : ℝ), w))
          (fderiv ℝ (fderiv ℝ G) (t, v) ((1 : ℝ), (0 : E)) ((0 : ℝ), w)) t :=
        (ContinuousLinearMap.apply ℝ 𝔸 ((0 : ℝ), w)).hasFDerivAt.comp_hasDerivAt t
          (hG2.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t v)))
      have hbw : HasDerivAt (fun s => b (c + s • v) w) (fderiv ℝ b x v w) t :=
        (ContinuousLinearMap.apply ℝ 𝔸 w).hasFDerivAt.comp_hasDerivAt t
          (((hb.differentiable (by simp)) x).hasFDerivAt.comp_hasDerivAt t (hline t))
      refine (hQ.sub ((hasDerivAt_id t).smul ((hGd v hv t ht).mul hbw))).congr_deriv ?_
      have hf := hflat x (hmem t ht) w v
      rw [hsym]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.inr_apply, add_apply, smul_apply, id_eq,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul,
        op_smul_eq_mul] at heq ⊢
      rw [heq, ← sub_eq_zero]
      have : t • (G (t, v) * (fderiv ℝ b x w v - fderiv ℝ b x v w +
          (b x w * b x v - b x v * b x w))) = 0 := by rw [hf, mul_zero, smul_zero]
      rw [← this]
      simp only [hx, Pi.mul_apply, mul_add, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc,
        mul_smul_comm, one_smul, mul_assoc]
      abel
    have hcont : ContinuousOn (fun t : ℝ => b (c + t • v) v) (Icc 0 1) :=
      ((hb.continuous.comp (by fun_prop)).clm_apply continuous_const).continuousOn
    have h := eq_zero_of_hasDerivAt_mul hcont hP ?_
    · simpa [sub_eq_zero] using h
    · have h0 : HasFDerivAt (fun u => G ((0 : ℝ), u)) (0 : E →L[ℝ] 𝔸) v := by
        simpa [hG0] using hasFDerivAt_const (1 : 𝔸) v
      have := congrArg (fun L : E →L[ℝ] 𝔸 => L w)
        (((hGdiff (0, v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right (0 : ℝ) v)).unique h0)
      simpa using this
  have hd : HasFDerivAt (fun y => G (1, y - c))
      ((fderiv ℝ G (1, v)).comp (ContinuousLinearMap.inr ℝ ℝ E)) (c + v) := by
    refine HasFDerivAt.comp (c + v) (g := G) ?_ ?_
    · simpa using (hGdiff (1, v)).hasFDerivAt
    · exact (hasFDerivAt_const (1 : ℝ) (c + v)).prodMk ((hasFDerivAt_id (c + v)).sub_const c)
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp [hkey w]

/-- **A flat one-form has a primitive on every smaller ball.** -/
theorem exists_primitive {a : E → E →L[ℝ] 𝔸} {c : E} {r R : ℝ} (hrR : r < R)
    (ha : ContDiffOn ℝ ∞ a (ball c R))
    (hflat : ∀ x ∈ ball c R, ∀ u v,
      fderiv ℝ a x u v - fderiv ℝ a x v u + (a x u * a x v - a x v * a x u) = 0) :
    ∃ g : E → 𝔸, ContDiff ℝ ∞ g ∧ g c = 1 ∧ ∀ y ∈ ball c r,
      HasFDerivAt g ((ContinuousLinearMap.mul ℝ 𝔸 (g y)).comp (a y)) y := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨fun _ => 1, contDiff_const, rfl, fun y hy => by simp [ball_eq_empty.2 hr] at hy⟩
  obtain ⟨b, hb, hba, -⟩ := exists_contDiff_eqOn_ball hr hrR ha
  have hev : ∀ y ∈ ball c r, b =ᶠ[𝓝 y] a := fun y hy => by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact hba (ball_subset_closedBall hz)
  obtain ⟨g, hg, hgc, hgd⟩ := exists_primitive_of_convex hb convex_univ (mem_univ c) hr
    fun x hx u v => by
      rw [(hev x hx.2).fderiv_eq, (hev x hx.2).eq_of_nhds]
      exact hflat x (ball_subset_ball hrR.le hx.2) u v
  refine ⟨g, hg, hgc, fun y hy => ?_⟩
  rw [← (hev y hy).eq_of_nhds]
  exact hgd y ⟨mem_univ y, hy⟩

end FlatPrimitive
