/-
The normal part of long holomorphic cylinders decays.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LongCylinderBounds
import Canon.Lemmas.EmbeddedContact.Ends.LongSlices
import Canon.Lemmas.EmbeddedContact.Ends.LoopOperator

/-!
# The normal part of long cylinders

The distance `w` from a closed orbit of a long holomorphic cylinder close to it solves the linear
equation `∂w/∂s + i ∂w/∂t + S w = 0` of the orbit up to an error that is small compared with `w`.
If the orbit is nondegenerate, then `w` decays exponentially in the distance from the ends.

## Main results

* `EmbeddedContact.Ends.exists_norm_normal_le`: the equation.
* `EmbeddedContact.Ends.exists_hasDepthDecay_normal`: **the decay**.
-/

open Complex Set Metric Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hK : IsTubeStructure K)
include hK

namespace IsTubeStructure

theorem fderiv_add_one (p : ℝ × ℂ) : fderiv ℝ K (p + (1, 0)) = fderiv ℝ K p := by
  rw [← fderiv_comp_add_right]
  congr 1
  funext p
  rw [← hK.periodic p.1 p.2]
  exact congrArg K (Prod.ext rfl (add_zero _))

/-- **The structure near the orbit**, to first order in the distance from it. -/
theorem exists_norm_sub_sub_le {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∀ (t θ : ℝ) (w : ℂ), |θ - t| ≤ ε →
    ‖w‖ ≤ ε → ‖K (θ, w) - K (θ, 0) - fderiv ℝ K (t, 0) (0, w)‖ ≤ η * ‖w‖ := by
  have h : UniformContinuousOn (fderiv ℝ K) (Icc (-1) 2 ×ˢ closedBall 0 1) :=
    (isCompact_Icc.prod (isCompact_closedBall 0 1)).uniformContinuousOn_of_continuous
      (hK.contDiff.continuous_fderiv (by simp)).continuousOn
  obtain ⟨δ, hδ, h⟩ := (Metric.uniformContinuousOn_iff (α := ℝ × ℂ)
    (β := ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ)).1 h η hη
  refine ⟨min (δ / 2) 1, by positivity, fun t θ w ht hw => ?_⟩
  have hp (x : ℂ) (n : ℤ) (θ : ℝ) : fderiv ℝ K (θ - n, x) = fderiv ℝ K (θ, x) := by
    have h1 : Function.Periodic (fun θ => fderiv ℝ K (θ, x)) 1 := fun θ => by
      simpa using hK.fderiv_add_one (θ, x)
    simpa using h1.sub_int_mul_eq n (x := θ)
  have h1 (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) (min (δ / 2) 1)) :
      ‖fderiv ℝ K (θ, x) - fderiv ℝ K (t, 0)‖ ≤ η := by
    rw [mem_closedBall_zero_iff] at hx
    have h2 := abs_le.1 (ht.trans (min_le_right _ _))
    have h3 := h (θ - ⌊t⌋, x) ⟨⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩,
      mem_closedBall_zero_iff.2 (hx.trans (min_le_right _ _))⟩ (t - ⌊t⌋, 0)
      ⟨⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩,
        mem_closedBall_self zero_le_one⟩ (by
      rw [Prod.dist_eq, dist_sub_right, dist_zero_right]
      exact max_lt ((ht.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
        ((hx.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)))
    rw [hp, hp] at h3
    exact (dist_eq_norm (fderiv ℝ K (θ, x)) _).symm.trans_le h3.le
  have hd (x : ℂ) : HasFDerivAt (fun x => K (θ, x)) ((fderiv ℝ K (θ, x)).comp (.inr ℝ ℝ ℂ)) x :=
    (hK.contDiff.differentiable (by simp) (θ, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right θ x)
  have h2 := (convex_closedBall (0 : ℂ) _).norm_image_sub_le_of_norm_hasFDerivWithin_le' (C := η)
    (φ := (fderiv ℝ K (t, 0)).comp (.inr ℝ ℝ ℂ)) (fun x _ => (hd x).hasFDerivWithinAt)
    (fun x hx => ?_) (mem_closedBall_self (by positivity)) (mem_closedBall_zero_iff.2 hw)
  · simpa using h2
  · rw [← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (le_trans ?_ (h1 x hx))
    exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..)

theorem exists_norm_fderiv_le : ∃ M, 0 ≤ M ∧ ∀ t : ℝ, ‖fderiv ℝ K (t, 0)‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_periodic (A := fun t => fderiv ℝ K (t, 0))
    ((hK.contDiff.continuous_fderiv (by simp)).comp (by fun_prop)) fun t => by
      simpa using hK.fderiv_add_one (t, 0)
  exact ⟨M, (norm_nonneg (fderiv ℝ K (0, 0))).trans (hM 0), hM⟩

/-- The structure near the orbit, to order zero. -/
theorem exists_norm_sub_le_mul : ∃ ε > 0, ∃ C, 0 ≤ C ∧ ∀ (θ : ℝ) (w : ℂ), ‖w‖ ≤ ε →
    ‖K (θ, w) - K (θ, 0)‖ ≤ C * ‖w‖ := by
  obtain ⟨M, hM0, hM⟩ := hK.exists_norm_fderiv_le
  obtain ⟨ε, hε, h⟩ := hK.exists_norm_sub_sub_le one_pos
  refine ⟨ε, hε, 1 + M, by positivity, fun θ w hw => ?_⟩
  have h1 : ‖fderiv ℝ K (θ, 0) (0, w)‖ ≤ M * ‖w‖ :=
    ((fderiv ℝ K (θ, 0)).le_of_opNorm_le (hM θ) (0, w)).trans_eq (by simp [Prod.norm_def])
  have h2 := norm_le_norm_sub_add (K (θ, w) - K (θ, 0)) (fderiv ℝ K (θ, 0) (0, w))
  linarith [h θ θ w (by simpa using hε.le) hw]

end IsTubeStructure

/-- **The equation of the normal part**, up to a small error. -/
theorem exists_norm_normal_le {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    ∃ ε > 0, ∀ (R : ℝ) (u : ℝ × ℝ → ℝ × ℝ × ℂ), IsLongCylinder K ε R u → ∀ z, c ≤ R - |z.1| →
      ‖(fderiv ℝ u z (1, 0)).2.2 + I * (fderiv ℝ u z (0, 1)).2.2 + normalTerm K z.2 (u z).2.2‖ ≤
        η * ‖(u z).2.2‖ := by
  obtain ⟨M, hM0, hM⟩ := hK.exists_norm_fderiv_le
  obtain ⟨ε₁, hε₁, h1⟩ := hK.exists_norm_sub_sub_le (η := η / 4) (by positivity)
  obtain ⟨ε₂, hε₂, h2⟩ := exists_norm_fderiv_angle_sub_le hK (η := min 1 (η / (2 * (M + 1))))
    (by positivity) hc
  refine ⟨min ε₁ ε₂, by positivity, fun R u hu z hz => ?_⟩
  have hz' : |z.1| < R := by linarith
  obtain ⟨h3, h4⟩ := (hu.mono (min_le_left _ _)).abs_sub_le z hz'
  replace h1 := h1 z.2 (u z).2.1 (u z).2.2 h3 h4
  replace h2 := h2 R u (hu.mono (min_le_right _ _)) z hz
  set q := fderiv ℝ u z (0, 1) with hq
  set w := (u z).2.2 with hw
  set A := fderiv ℝ K (z.2, 0) (0, w) with hA
  have hAw : ‖A‖ ≤ M * ‖w‖ := by
    refine ((fderiv ℝ K (z.2, 0)).le_of_opNorm_le (hM z.2) (0, w)).trans_eq ?_
    simp [Prod.norm_def]
  have hq2 : ‖q‖ ≤ 2 := by
    have h5 := norm_le_insert' q (0, 1, 0)
    have h6 : ‖((0, 1, 0) : ℝ × ℝ × ℂ)‖ = 1 := by simp [Prod.norm_def]
    linarith [h2.trans (min_le_left _ _)]
  have h5 : (fderiv ℝ u z (1, 0)).2.2 + I * q.2.2 + normalTerm K z.2 w =
      -((K ((u z).2.1, w) - K ((u z).2.1, 0) - A) q + A (q - (0, 1, 0))).2.2 := by
    rw [eq_neg_of_add_eq_zero_left (hu.holomorphic z hz')]
    have h6 : normalTerm K z.2 w = (A (0, 1, 0)).2.2 := rfl
    have h7 := congrArg (·.2.2) (hK.apply_zero (u z).2.1 q)
    dsimp only at h7
    rw [h6, ← h7, map_sub]
    simp only [sub_apply, Prod.snd_add, Prod.snd_sub, Prod.snd_neg]
    ring
  rw [h5, norm_neg]
  refine ((norm_snd_le _).trans (norm_snd_le _)).trans ((norm_add_le _ _).trans ?_)
  have h6 := (ContinuousLinearMap.le_of_opNorm_le_of_le _ h1 hq2)
  have h7 := A.le_of_opNorm_le_of_le hAw (h2.trans (min_le_right _ _))
  have h8 : M * (η / (2 * (M + 1))) ≤ η / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h8 (norm_nonneg w)]

/-- **The decay** of the normal part of long cylinders near a nondegenerate orbit. -/
theorem exists_hasDepthDecay_normal (hn : Function.Injective (loopOperator hK.isSymmetricLoop)) :
    ∃ ε > 0, ∃ δ > 0, ∀ {ι : Type} (R : ι → ℝ) (u : ι → ℝ × ℝ → ℝ × ℝ × ℂ),
      (∀ i, IsLongCylinder K ε (R i) (u i)) →
        HasDepthDecay (fun i z => R i - |z.1|) δ fun i z => (u i z).2.2 := by
  set T := loopOperator hK.isSymmetricLoop with hT
  obtain ⟨g, hg, hgap⟩ := (regularOperator_loopOperator hK.isSymmetricLoop).exists_pos_le_norm_sub
    (x := 0) ((Submodule.eq_bot_iff _).2 fun v hv => hn (by
      rw [SpectralFlow.mem_eigenspace_toPMap_iff.1 hv, zero_smul, map_zero]))
  simp only [zero_smul, sub_zero] at hgap
  obtain ⟨ε₁, hε₁, h1⟩ := exists_norm_normal_le hK (η := 1 / (4 * (1 + 1 / g))) (c := 1)
    (by positivity) one_pos
  obtain ⟨ε₂, hε₂, h2⟩ := exists_norm_iteratedFDeriv_long_le hK
  refine ⟨min ε₁ ε₂, by positivity, g / 32, by positivity, fun R u hu => ?_⟩
  have hJ (i) := isOpen_abs_lt (R i)
  have hu1 (i) {z : ℝ × ℝ} (hz : |z.1| < R i) : ContDiffAt ℝ ∞ (u i) z :=
    (hu i).contDiffOn.contDiffAt ((isOpen_heights (hJ i)).mem_nhds hz)
  have hp (i) : IsPeriodicOn {s | |s| < R i} fun z => (u i z).2.2 :=
    ⟨(hu i).contDiffOn.snd.snd, fun s t hs => by simp [(hu i).map_add_one s t hs]⟩
  have hw (i) {z : ℝ × ℝ} (hz : |z.1| < R i) : ‖(u i z).2.2‖ ≤ min ε₁ ε₂ :=
    ((hu i).abs_sub_le z hz).2
  have hs (i) {s : ℝ} (hs : |s| < R i) : ‖slice (fun z => (u i z).2.2) s‖ ≤ min ε₁ ε₂ :=
    norm_le_of_forall_le fun t => by
      rw [slice_apply (hp i) (hJ i) hs]
      exact hw i hs
  have hd (i) {z : ℝ × ℝ} (hz : |z.1| < R i) (v : ℝ × ℝ) :
      fderiv ℝ (fun z => (u i z).2.2) z v = (fderiv ℝ (u i) z v).2.2 :=
    DFunLike.congr_fun ((hu1 i hz).differentiableAt (by simp)).hasFDerivAt.snd.snd.fderiv v
  have he (i) (s : ℝ) (hs : 1 ≤ R i - |s|) :
      ‖slice (fun z => fderiv ℝ (fun z => (u i z).2.2) z (1, 0)) s -
        T (slice (fun z => (u i z).2.2) s)‖ ≤
          1 / (4 * (1 + 1 / g)) * ‖slice (fun z => (u i z).2.2) s‖ := by
    have hs' : |s| < R i := by linarith
    refine norm_le_mul_norm (by positivity) fun t => ?_
    rw [loopOperator_slice _ (hp i) (hJ i) hs', slice_apply (hp i) (hJ i) hs']
    refine le_of_eq_of_le (congrArg norm ?_) (h1 (R i) (u i) ((hu i).mono (min_le_left _ _))
      (s, t) hs)
    change (slice _ s : ℝ → ℂ) t - (slice _ s : ℝ → ℂ) t = _
    rw [slice_apply ((hp i).fderiv (hJ i) _) (hJ i) hs',
      slice_apply (isPeriodicOn_loopOperator hK.isSymmetricLoop (hp i) (hJ i)) (hJ i) hs',
      hd i hs', hd i hs']
    ring
  refine .of_norm_slice_le (δ := g / 8) hp (fun n c hc => ?_) (by positivity)
    (fun c hc => exists_norm_slice_le (isSymmetric_loopOperator hK.isSymmetricLoop) hgap
      (by positivity) (by linarith) (ε := 1 / (4 * (1 + 1 / g))) (by positivity)
      (by field_simp; rfl) one_pos hp (fun i => ?_) (fun c hc => ?_) ?_ ?_ hc)
      (by linarith)
  · cases n with
    | zero => exact ⟨min ε₁ ε₂, fun i z hz => by simpa using hw i (by linarith)⟩
    | succ n =>
      obtain ⟨C, hC⟩ := h2 n c hc
      let L := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))
      refine ⟨‖L‖ * C, fun i z hz => ?_⟩
      have h3 := hC (R i) (u i) ((hu i).mono (min_le_right _ _)) z hz
      rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
      exact (L.norm_iteratedFDeriv_comp_left (hu1 i (by linarith))
        (by exact_mod_cast le_top)).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg L))
  · exact (continuousOn_slice (isPeriodicOn_loopOperator hK.isSymmetricLoop (hp i) (hJ i))
      (hJ i)).congr fun s hs => loopOperator_slice _ (hp i) (hJ i) hs
  · exact ⟨_, fun i s hc' => hs i (by linarith)⟩
  · obtain ⟨C, hC⟩ := h2 0 1 one_pos
    refine ⟨C + 1 / (4 * (1 + 1 / g)) * min ε₁ ε₂, fun i s hs1 => ?_⟩
    have hs' : |s| < R i := by linarith
    refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add (norm_le_of_forall_le fun t => ?_)
      ((he i s hs1).trans (mul_le_mul_of_nonneg_left (hs i hs') (by positivity))))
    rw [slice_apply ((hp i).fderiv (hJ i) _) (hJ i) hs', hd i hs']
    have h3 := hC (R i) (u i) ((hu i).mono (min_le_right _ _)) (s, t) hs1
    rw [norm_iteratedFDeriv_one] at h3
    exact ((norm_snd_le _).trans (norm_snd_le _)).trans
      (((fderiv ℝ (u i) (s, t)).le_of_opNorm_le_of_le h3 (x := (1, 0)) (by simp)).trans_eq
        (mul_one C))
  · exact ⟨0, fun i s hs => by simpa using he i s hs⟩

end EmbeddedContact.Ends
