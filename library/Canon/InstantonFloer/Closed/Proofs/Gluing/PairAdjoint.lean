/-
The adjoint equation along a glued pair of trajectories, up to two test paths.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.BorderedGlue
import Canon.InstantonFloer.Closed.Proofs.Gluing.RegularAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectoryPieceInverse
import Canon.InstantonFloer.Closed.Proofs.Spectral.HessianContinuity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BorderedLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedEnd

/-!
# The adjoint equation along a glued pair

Where the linearised equation along a trajectory is bordered by functionals `Q`, bounded below and
solvable, its bounded homogeneous solutions are the combinations of one dual path for each
functional.  So test paths pairing nearly as `Q` take up the components of any forcing along them,
the adjoint equation then has a decaying solution, and by duality the integral of the norm of its
form is bounded by that of the forcing with a constant of the bordered equation alone.  Along a
trajectory near two trajectories of index one spliced at a long neck this holds for the two
windows of its velocity, with one constant.

## Main results

* `FarTopology.InstantonClosed.exists_adjointSolution_of_bordered`: from a bordered equation.
* `FarTopology.InstantonClosed.exists_adjointPair_bound`: along a glued pair.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed UniformSpace
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix near the identity takes every value, with twice its size. -/
theorem exists_eq_of_near_id {J : ι → ι → ℝ} {θ : ℝ}
    (hJ : ∀ i j, |J i j - (Pi.single j (1 : ℝ) : ι → ℝ) i| ≤ θ)
    (hθ : Fintype.card ι * θ ≤ 1 / 2) (a : ι → ℝ) :
    ∃ m : ι → ℝ, (∀ j, ∑ i, m i * J i j = a j) ∧ ‖m‖ ≤ 2 * ‖a‖ := by
  have hT : ∀ (m : ι → ℝ) j, Fintype.linearCombination ℝ J m j = ∑ i, m i * J i j := fun m j => by
    simp [Fintype.linearCombination_apply, Finset.sum_apply]
  set T := Fintype.linearCombination ℝ J
  have hdiff : ∀ m, ‖T m - m‖ ≤ ‖m‖ / 2 := fun m => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have hm : m j = ∑ i, m i * (Pi.single j (1 : ℝ) : ι → ℝ) i := by simp [Pi.single_apply]
    rw [Pi.sub_apply, hT, Real.norm_eq_abs]
    conv_lhs => rw [hm, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖m‖ * θ)
      fun i _ => ?_).trans ?_)
    · rw [← mul_sub, abs_mul]
      exact mul_le_mul (norm_le_pi_norm m i) (hJ i j) (abs_nonneg _) (norm_nonneg _)
    · rw [Finset.card_univ, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hθ (norm_nonneg m)]
  have hle : ∀ m, ‖m‖ ≤ 2 * ‖T m‖ := fun m => by
    have h := norm_sub_norm_le m (T m)
    rw [norm_sub_rev] at h
    linarith [hdiff m]
  obtain ⟨m, hm⟩ := (LinearMap.injective_iff_surjective (f := T)).1
    ((injective_iff_map_eq_zero _).2 fun m hm => norm_le_zero_iff.1 (by simpa [hm] using hle m)) a
  exact ⟨m, fun j => by rw [← hT, hm], hm ▸ hle m⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **The coefficients of the test paths.**  Test paths pairing within `θ` as `Q` take up the
components of a forcing along the dual paths of `Q`, with coefficients bounded by its integral. -/
theorem exists_orthogonal_testSum {Q : (ℝ →ᵇ H) →L[ℝ] ι → ℝ} {k : ι → ℝ →ᵇ H} {c : ℝ}
    (hkQ : ∀ i, Q (k i) = Pi.single i 1) (hkn : ∀ i, ‖k i‖ ≤ c) (hc : 0 ≤ c) {w : ι → ℝ → H}
    (hwc : ∀ i, Continuous (w i)) {p q : ℝ} (hws : ∀ i t, t ∉ Icc p q → w i t = 0) {θ : ℝ}
    (hθ : ∀ i v, |(∫ t, ⟪w i t, v t⟫) - Q v i| ≤ θ * ‖v‖) (hθ0 : 0 ≤ θ)
    (hsmall : Fintype.card ι * (θ * c) ≤ 1 / 2) {g : ℝ → H} (hg : Continuous g) {l r : ℝ}
    (hgs : ∀ t, t ∉ Icc l r → g t = 0) (hlr : l ≤ r) :
    ∃ m : ι → ℝ, ‖m‖ ≤ 2 * (c * ∫ t in l..r, ‖g t‖) ∧
      ∀ v : ℝ →ᵇ H, v = ∑ i, Q v i • k i → ∫ t, ⟪∑ i, m i • w i t - g t, v t⟫ = 0 := by
  have hint : ∀ {h : ℝ → H} {a b : ℝ}, Continuous h → (∀ t, t ∉ Icc a b → h t = 0) →
      ∀ v : ℝ →ᵇ H, Integrable fun t => ⟪h t, v t⟫ := fun {h a b} hh hs v =>
    (hh.inner v.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (K := Icc a b) isCompact_Icc fun t ht => by simp [hs t ht])
  have hgi : Integrable fun t => ‖g t‖ := hg.norm.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun t ht => by rw [hgs t ht, norm_zero])
  have ha : ‖fun j => ∫ t, ⟪g t, k j t⟫‖ ≤ c * ∫ t in l..r, ‖g t‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc (intervalIntegral.integral_nonneg hlr
      fun t _ => norm_nonneg _))).2 fun j => ?_
    refine (norm_integral_le_of_norm_le (hgi.const_mul c) (.of_forall fun t => ?_)).trans_eq ?_
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (((k j).norm_coe_le_norm t).trans (hkn j)) (norm_nonneg _)
    · rw [integral_const_mul, integral_eq_intervalIntegral_of_forall hlr fun t ht => by
        rw [hgs t ht, norm_zero]]
  obtain ⟨m, hm, hmn⟩ := exists_eq_of_near_id (J := fun i j => ∫ t, ⟪w i t, k j t⟫)
    (θ := θ * c) (fun i j => by
      have h := (hθ i (k j)).trans (mul_le_mul_of_nonneg_left (hkn j) hθ0)
      rwa [hkQ] at h) hsmall fun j => ∫ t, ⟪g t, k j t⟫
  refine ⟨m, hmn.trans (mul_le_mul_of_nonneg_left ha zero_le_two), fun v hv => ?_⟩
  have hj : ∀ j, ∫ t, ⟪∑ i, m i • w i t - g t, k j t⟫ = 0 := fun j => by
    simp only [inner_sub_left, sum_inner, real_inner_smul_left]
    rw [integral_sub (integrable_finsetSum _ fun i _ => (hint (hwc i) (hws i) _).const_mul _)
      (hint hg hgs _), integral_finsetSum _ fun i _ => (hint (hwc i) (hws i) _).const_mul _]
    simp only [integral_const_mul, hm, sub_self]
  have hG : ∀ j, Integrable fun t => ⟪∑ i, m i • w i t - g t, k j t⟫ := fun j => by
    simp only [inner_sub_left, sum_inner, real_inner_smul_left]
    exact (integrable_finsetSum _ fun i _ => (hint (hwc i) (hws i) _).const_mul _).sub
      (hint hg hgs _)
  rw [hv]
  simp only [BoundedContinuousFunction.coe_sum, Finset.sum_apply, inner_sum,
    BoundedContinuousFunction.coe_smul, real_inner_smul_right]
  rw [integral_finsetSum _ fun i _ => (hG i).const_mul _]
  simp [integral_const_mul, hj]

/-- **The dual paths span the homogeneous solutions** of a bordered equation. -/
theorem eq_sum_smul_of_bordered {S : Type*} [AddCommGroup S] [Module ℝ S] {i A : S →ₗ[ℝ] H}
    {B : ℝ → H →L[ℝ] H} {Q : (ℝ →ᵇ H) →L[ℝ] ι → ℝ} {c : ℝ}
    (hlow : ∀ f v : ℝ →ᵇ H, IsWeak i A B f v → ‖v‖ ≤ c * (‖f‖ + ‖Q v‖)) {k : ι → ℝ →ᵇ H}
    (hk : ∀ j, IsWeak i A B ⇑(0 : ℝ →ᵇ H) (k j)) (hkQ : ∀ j, Q (k j) = Pi.single j 1)
    {v : ℝ →ᵇ H} (hv : IsWeak i A B ⇑(0 : ℝ →ᵇ H) v) : v = ∑ j, Q v j • k j := by
  have hd : v - ∑ j, Q v j • k j ∈ solutions i A B := Submodule.sub_mem _ hv
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hk j))
  have hQ0 : Q (v - ∑ j, Q v j • k j) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    refine funext fun j => ?_
    simp [hkQ, Pi.single_apply]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa [hQ0] using hlow 0 _ hd))

omit [Fintype ι] [DecidableEq ι] in
/-- Where two paths are near on the support of a window, so are their windowed pairings. -/
theorem abs_integral_window_sub_le {χ : ℝ → ℝ} (hχ : Continuous χ) {r s ε : ℝ}
    (hχs : ∀ t, r < |t| → χ t = 0) (hε : 0 ≤ ε) {U V : ℝ → H} (hU : Continuous U)
    (hV : Continuous V) (hd : ∀ t, |t - s| ≤ r → ‖U t - V (t - s)‖ ≤ ε) (v : ℝ →ᵇ H) :
    |(∫ t, ⟪χ (t - s) • U t, v t⟫) - ∫ t, χ t * ⟪v (t + s), V t⟫| ≤
      ε * (∫ t, |χ t|) * ‖v‖ := by
  rw [show (fun t => χ t * ⟪v (t + s), V t⟫) = fun t => ⟪χ t • V t, v (t + s)⟫ from
    funext fun t => by rw [real_inner_smul_left, real_inner_comm]]
  have hcs : HasCompactSupport fun t => χ (t - s) :=
    HasCompactSupport.intro (isCompact_Icc (a := s - r) (b := s + r)) fun t ht =>
      hχs _ (lt_of_not_ge fun h => ht ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩)
  have hχc : Continuous fun t => χ (t - s) := hχ.comp (continuous_id.sub continuous_const)
  have hint : ∀ {k : ℝ → H}, Continuous k → Integrable fun t => ⟪χ (t - s) • k t, v t⟫ :=
    fun {k} hk => ((hχc.smul hk).inner v.continuous).integrable_of_hasCompactSupport
      (hcs.mono fun t ht => fun h0 => ht (by simp [h0]))
  rw [← integral_sub_right_eq_self (fun t => ⟪χ t • V t, v (t + s)⟫) s]
  simp only [sub_add_cancel]
  rw [← integral_sub (hint hU) (hint (k := fun t => V (t - s))
    (hV.comp (continuous_id.sub continuous_const))), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hχc.abs.integrable_of_hasCompactSupport
    hcs.norm).mul_const (ε * ‖v‖)) (.of_forall fun t => ?_)).trans_eq ?_
  · rw [← inner_sub_left, ← smul_sub]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    rcases eq_or_ne (χ (t - s)) 0 with h | h
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (mul_le_mul (hd t (not_lt.1 fun h' => h (hχs _ h')))
        (v.norm_coe_le_norm t) (norm_nonneg _) hε) (abs_nonneg _)
  · rw [integral_mul_const, integral_sub_right_eq_self fun t => |χ t|]
    ring

omit [DecidableEq ι] in
/-- The integral of the norm of a combination of test paths less a forcing. -/
theorem integral_norm_testSum_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ι → ℝ}
    {w : ι → ℝ → X} (hwc : ∀ i, Continuous (w i)) {W : ℝ}
    (hW : ∀ i, ∀ R, 0 ≤ R → ∫ t in -R..R, ‖w i t‖ ≤ W) {g : ℝ → X} (hg : Continuous g) {l r : ℝ}
    (hgs : ∀ t, t ∉ Icc l r → g t = 0) (hlr : l ≤ r) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in -R..R, ‖∑ i, m i • w i t - g t‖ ≤
      Fintype.card ι * (‖m‖ * W) + ∫ t in l..r, ‖g t‖ := by
  have hGc : Continuous fun t => ∑ i, m i • w i t - g t :=
    (continuous_finsetSum _ fun i _ => (hwc i).const_smul (m i)).sub hg
  have hsc : Continuous fun t => ∑ i, ‖m‖ * ‖w i t‖ :=
    continuous_finsetSum _ fun i _ => (hwc i).norm.const_mul _
  refine (intervalIntegral.integral_mono_on (g := fun t => ∑ i, ‖m‖ * ‖w i t‖ + ‖g t‖)
    (by linarith) (hGc.norm.intervalIntegrable _ _) ((hsc.add hg.norm).intervalIntegrable _ _)
    fun t _ => (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm m i) (norm_nonneg _))) le_rfl)).trans ?_
  rw [intervalIntegral.integral_add (hsc.intervalIntegrable _ _) (hg.norm.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum fun i _ =>
      ((hwc i).norm.const_mul _).intervalIntegrable _ _,
    ← integral_eq_intervalIntegral_of_forall hlr fun t ht => by rw [hgs t ht, norm_zero]]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_card_nsmul _ _ (‖m‖ * W) fun i _ => ?_).trans_eq
      (by rw [Finset.card_univ, nsmul_eq_mul])
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hW i R hR) (norm_nonneg _)
  · rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral (hg.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc fun t ht => by rw [hgs t ht, norm_zero]))
      (ae_of_all _ fun t => norm_nonneg _)

end Abstract

/-- A radius small against two constants. -/
theorem exists_small_radius {C ε₀ d : ℝ} (hC : 0 ≤ C) (hε₀ : 0 < ε₀) (hd : 0 ≤ d) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ C * ε ≤ ε₀ ∧ (2 : ℝ) * (ε * d) ≤ 1 / 2 := by
  refine ⟨min 1 (min (ε₀ / (C + 1)) (1 / (4 * (d + 1)))),
    lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hC).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  · refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) hd) zero_le_two) ?_
    rw [div_mul_eq_mul_div, one_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β γ : Form M} {Z : ℝ → Form M}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The forcing of test paths less a bump times a form, as a smooth path. -/
theorem exists_forcingPath {ι : Type} [Fintype ι] {w : ι → ℝ → formFields e}
    (hw : ∀ i, (fun t => toPair (w i t : PairFields e)) ∈ smoothPaths M) (m : ι → ℝ) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (f : formFields e) :
    ∃ g : smoothPaths M, ∀ t,
      smoothField e g t = ((∑ i, m i • w i t - ρ t • f : formFields e) : PairFields e) := by
  have hg₁ : (fun t => ρ t • toPair (f : PairFields e)) ∈ smoothPaths M := by
    obtain ⟨hf1, hfr, hf2⟩ := isSmoothPair_toPair (f : PairFields e)
    exact ⟨isSmoothPairPath_smul ⟨hf1.comp contMDiff_snd,
      fun a => (hf2 a).1.comp contMDiff_snd⟩ hρ,
      fun t x => ⟨by simp [hfr x], fun a => by simp [(hf2 a).2 x]⟩⟩
  refine ⟨∑ i, m i • ⟨_, hw i⟩ - ⟨_, hg₁⟩, fun t => toPair_injective ?_⟩
  rw [toPair_smoothField]
  simp [Finset.sum_apply]

/-- **The adjoint solutions of a bordered equation.**  If the linearised equation along a
trajectory bordered by `Q` is bounded below by `c` and solvable, test paths pairing within `θ` as
`Q` give for every forcing an adjoint solution, of integral at most a constant of `c` and the
integrals of the test paths times that of the forcing. -/
theorem exists_adjointSolution_of_bordered {ι : Type} [Fintype ι] [DecidableEq ι]
    (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ))
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hBu : ∀ t (q : PairFields e), B t q =
      ((extendedHessianEnd hα q - hessianEnd P π (hZ.1 t) q : PairFields e) :
        Completion (PairFields e)))
    (Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hlow : ∀ f v : ℝ →ᵇ Completion (PairFields e),
      IsWeak toCompletion (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd hα)) B f v →
        ‖v‖ ≤ c * (‖f‖ + ‖Q v‖))
    (hex : ∀ (f : ℝ →ᵇ Completion (PairFields e)) (y : ι → ℝ),
      ∃ v : ℝ →ᵇ Completion (PairFields e),
        IsWeak toCompletion (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd hα)) B f v ∧
          Q v = y)
    {w : ι → ℝ → formFields e}
    (hw : ∀ i, (fun t => toPair (w i t : PairFields e)) ∈ smoothPaths M)
    (hwc : ∀ i, Continuous (w i)) {R W θ : ℝ} (hwR : ∀ i t, R < |t| → w i t = 0)
    (hW : ∀ i, ∀ R', 0 ≤ R' → ∫ t in -R'..R', ‖w i t‖ ≤ W)
    (hθ : ∀ i (v : ℝ →ᵇ Completion (PairFields e)),
      |(∫ t, ⟪((w i t : PairFields e) : Completion (PairFields e)), v t⟫) - Q v i| ≤ θ * ‖v‖)
    (hθ0 : 0 ≤ θ) (hsmall : Fintype.card ι * (θ * c) ≤ 1 / 2)
    (ρ : ℝ → ℝ) (f : formFields e) {l r : ℝ} (hlr : l ≤ r) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : ∀ t, t ∉ Icc l r → ρ t = 0) :
    ∃ (u : PairPath M) (hu : IsBddPairPath e u) (m : ι → ℝ),
      Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      (∀ t, hu.timeDeriv.fieldPath t + hessianEnd P π (hZ.1 t) (hu.fieldPath t) =
        ((∑ i, m i • w i t - ρ t • f : formFields e) : PairFields e)) ∧
      ∀ R', 0 ≤ R' → ∫ t in -R'..R', ‖formProj (hu.fieldPath t)‖ ≤
        c * (2 * c * Fintype.card ι * W + 1) * ∫ t in l..r, ‖ρ t • f‖ := by
  have hBs := inner_linearizedTerm hα hZ.1 hBu
  choose k hk hkQ using fun i => hex 0 (Pi.single i 1)
  have hkn : ∀ i, ‖k i‖ ≤ c := fun i => (hlow 0 (k i) (hk i)).trans (mul_le_of_le_one_right hc (by
    rw [norm_zero, zero_add, hkQ]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    rcases eq_or_ne i j with rfl | h <;> simp [*]))
  have hρc : Continuous fun t => ρ t • f := hρ.continuous.smul continuous_const
  have hρf : ∀ t, t ∉ Icc l r → ρ t • f = 0 := fun t ht => by rw [hρs t ht, zero_smul]
  have hws : ∀ i t, t ∉ Icc (-|R|) |R| → w i t = 0 := fun i t ht => hwR i t
    (lt_of_le_of_lt (le_abs_self R) (lt_of_not_ge fun h => ht (abs_le.1 h)))
  let cf : formFields e →ₗ[ℝ] Completion (PairFields e) :=
    toCompletion ∘ₗ (formFields e).subtype
  have hcf : Continuous cf := (Completion.continuous_coe _).comp continuous_subtype_val
  obtain ⟨m, hmn, hGk⟩ := exists_orthogonal_testSum hkQ hkn hc (p := -|R|) (q := |R|)
    (w := fun i t => cf (w i t))
    (fun i => hcf.comp (hwc i)) (fun i t ht => by simp [cf, hws i t ht]) hθ hθ0 hsmall
    (g := fun t => cf (ρ t • f)) (hcf.comp hρc) (fun t ht => by simp [cf, hρf t ht]) hlr
  simp only [cf, LinearMap.comp_apply, Submodule.subtype_apply, toCompletion_apply,
    Completion.norm_coe, ← Submodule.coe_norm] at hmn
  obtain ⟨g, hfield⟩ := exists_forcingPath hw m hρ f
  let G : ℝ → formFields e := fun t => ∑ i, m i • w i t - ρ t • f
  have hGc : Continuous G :=
    (continuous_finsetSum _ fun i _ => (hwc i).const_smul (m i)).sub hρc
  have hgR : ∀ t, |R| + |l| + |r| < |t| → (g : PairPath M) t = 0 := fun t ht => by
    have h1 : ρ t • f = 0 := hρf t fun h => ht.not_ge (abs_le.2 ⟨by
      linarith [h.1, neg_abs_le l, abs_nonneg R, abs_nonneg r], by
      linarith [h.2, le_abs_self r, abs_nonneg R, abs_nonneg l]⟩)
    have h2 : ∀ i, w i t = 0 := fun i => hwR i t (lt_of_le_of_lt
      (by linarith [le_abs_self R, abs_nonneg l, abs_nonneg r]) ht)
    have h0 : G t = 0 := by simp [G, h1, h2]
    have h := toPair_smoothField (e := e) g t
    rw [hfield, show ∑ i, m i • w i t - ρ t • f = 0 from h0] at h
    simpa using h.symm
  obtain ⟨hdiff, -⟩ := exists_hessianEnd_sub_le_of_isFlowLine hα hZ hα hβ
  obtain ⟨B', hB', hD⟩ := exists_isZeroOrderPath_linearized P π hZ.1 hdiff
  obtain rfl : B' = B := DFunLike.ext _ _ fun t => ContinuousLinearMap.coeFn_injective
    (eq_of_forall_coe (B' t).continuous (B t).continuous fun q => by
      rw [hBu, hB'.apply_coe]; rfl)
  obtain ⟨u, hu, hus, heq⟩ :=
    exists_adjointSolution_orthogonal_sections hZ hα hβ hinjα hinjβ g.2 hgR fun v hv => by
      have hv0 := hB'.isWeak_boundedFields hα hD (u := v) (f := 0) hv
      rw [map_zero] at hv0
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
        (hGk _ (eq_sum_smul_of_bordered hlow hk hkQ hv0))
      show ⟪smoothField e g t, smoothField e ⟨v, _⟩ t⟫ =
        ⟪∑ i, m i • cf (w i t) - cf (ρ t • f),
          ((smoothField e ⟨v, _⟩ t : PairFields e) : Completion (PairFields e))⟫
      rw [hfield, show (∑ i, m i • cf (w i t) - cf (ρ t • f)) =
        cf (∑ i, m i • w i t - ρ t • f) by simp only [map_sub, map_sum, map_smul]]
      exact (Completion.inner_coe _ _).symm
  have hts := tendsto_norm_fieldPath_of_mem_sections hu hus
  refine ⟨u, hu, m, hts,
    tendsto_norm_fieldPath_of_mem_sections hu.timeDeriv (timeDeriv_mem_sections hus),
    fun t => (heq t).trans (hfield t), fun R' hR' => ?_⟩
  refine (integral_formProj_le_of_solvable hZ hα hBu hBs hc (fun f' => ?_) hu G
    ((2 * c * Fintype.card ι * W + 1) * ∫ t in l..r, ‖ρ t • f‖) hts hGc
    (fun t => (heq t).trans (hfield t)) (fun R₁ hR₁ => ?_) hR').trans_eq (mul_assoc _ _ _).symm
  · obtain ⟨v, hv, hv0⟩ := hex f' 0
    exact ⟨v, hv, (hlow f' v hv).trans_eq (by rw [hv0, norm_zero, add_zero])⟩
  refine (integral_norm_testSum_le hwc hW hρc hρf hlr hR₁).trans ?_
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  have hW0 : 0 ≤ W := le_trans (by simp) (hW i₀ 0 le_rfl)
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmn hW0)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

variable {L L' : ℝ → Form M}

omit [ConnectedSpace M] in
/-- The velocity as a path in the completion is continuous. -/
theorem continuous_coe_vectorFieldForm (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) : Continuous fun t =>
      ((vectorFieldForm P π (hZ.1 t) : PairFields e) : Completion (PairFields e)) :=
  (Completion.continuous_coe _).comp
    (continuous_subtype_val.comp (exists_norm_vectorFieldForm_le hZ hα hβ).1)

/-- The border of a regular trajectory of index one: the pairing with a window of its velocity,
looking only at the window. -/
theorem exists_velocityBorder {α₀ : Form M} (hα₀ : IsConnection α₀) (hZ : IsFlowLine P π α β Z)
    (hα : IsConnection α) (hβ : IsConnection β) (hreg : IsRegular P π Z)
    (hone : HasIndexOne P π Z) (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) {χ : ℝ → ℝ} (hχ : Continuous χ) {r : ℝ}
    (hχs : ∀ t, r < |t| → χ t = 0)
    (hJ : ∫ t, χ t * ‖vectorFieldForm P π (hZ.1 t)‖ ^ 2 ≠ 0) :
    ∃ (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ)
      (R : (ℝ →ᵇ Completion (PairFields e)) × ℝ →L[ℝ] (ℝ →ᵇ Completion (PairFields e))),
      (∀ t (u : PairFields e), B t u =
        ((extendedHessianEnd hα₀ u - hessianEnd P π (hZ.1 t) u : PairFields e) :
          Completion (PairFields e))) ∧
      (∀ v, Q v = ∫ t, χ t * ⟪v t, ((vectorFieldForm P π (hZ.1 t) : PairFields e) :
        Completion (PairFields e))⟫) ∧
      (∀ v w : ℝ →ᵇ Completion (PairFields e), (∀ s, |s| ≤ r → v s = w s) → Q v = Q w) ∧
      ∀ w (v : ℝ →ᵇ Completion (PairFields e)),
        (IsWeakPath toCompletion
            (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd hα₀)) B w.1 v ∧
          Q v = w.2) ↔ v = R w := by
  obtain ⟨B, hB, htop, k, hk, hkv, -, hker⟩ :=
    exists_flowLineKernel hZ hα hβ hα₀ hreg hone hinjα hinjβ
  obtain ⟨Q, hQ, hQr⟩ :=
    exists_windowPairing hχ hχs (continuous_coe_vectorFieldForm hZ hα hβ)
  have hkJ : Q k ≠ 0 := by
    refine fun h0 => hJ (((integral_congr_ae (ae_of_all _ fun t => ?_)).trans (hQ k).symm).trans h0)
    show _ = χ t * ⟪k t, _⟫
    rw [hkv, Completion.inner_coe]
    exact congrArg _ (real_inner_self_eq_norm_sq (vectorFieldForm P π (hZ.1 t) : PairFields e)).symm
  obtain ⟨R, hR⟩ := exists_borderedInverse_of_line
    (A := fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd hα₀))
    (fun _ => continuous_const)
    (fun f => show f ∈ rightHandSides _ _ B from htop ▸ Submodule.mem_top) hk hker Q hkJ
  exact ⟨B, Q, R, hB, hQ, hQr, hR⟩

omit [ConnectedSpace M] in
/-- A window of a velocity is a smooth path of forms, of integral at most its bound on the window
times that of the window. -/
theorem windowVelocity_bounds (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r s S : ℝ}
    (hχs : ∀ t, r < |t| → χ t = 0)
    (hS : ∀ t, |t - s| ≤ r → ‖vectorFieldForm P π (hZ.1 t)‖ ≤ S) :
    (fun t => toPair (χ (t - s) • vectorFieldForm P π (hZ.1 t) : PairFields e)) ∈ smoothPaths M ∧
    (Continuous fun t => χ (t - s) • vectorFieldForm P π (hZ.1 t)) ∧
    (∀ t, |r| + |s| < |t| → χ (t - s) • vectorFieldForm P π (hZ.1 t) = 0) ∧
    ∀ R, 0 ≤ R → ∫ t in -R..R, ‖χ (t - s) • vectorFieldForm P π (hZ.1 t)‖ ≤
      (∫ t, |χ t|) * |S| := by
  refine ⟨?_, (hχ.continuous.comp (continuous_id.sub continuous_const)).smul
    (exists_norm_vectorFieldForm_le hZ hα hβ).1, fun t ht => ?_, fun R hR => ?_⟩
  · obtain ⟨h1, h2, hre, -⟩ := velocity_mem_sections hZ
    simp only [map_smul, toPair_vectorFieldForm_flowLine hZ]
    exact ⟨isSmoothPairPath_smul ⟨h1, h2⟩ (hχ.comp (contDiff_id.sub contDiff_const)),
      fun t x => ⟨by simp [(hre t x).1], fun a => by simp [(hre t x).2 a]⟩⟩
  · exact (congrArg (· • vectorFieldForm P π (hZ.1 t)) (hχs _ (lt_of_le_of_lt (le_abs_self r)
      (lt_of_lt_of_le (lt_sub_iff_add_lt.2 ht) (abs_sub_abs_le_abs_sub t s))))).trans
      (zero_smul ℝ _)
  · have hi : Integrable fun t => |χ (t - s)| :=
      (hχ.continuous.abs.integrable_of_hasCompactSupport (HasCompactSupport.intro
        (isCompact_Icc (a := -r) (b := r)) fun t ht => abs_eq_zero.2
          (hχs t (lt_of_not_ge fun h => ht (abs_le.1 h))))).comp_sub_right s
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _)
      ((hi.mul_const |S|).integrableOn) (ae_of_all _ fun t => ?_)).trans
      ((setIntegral_le_integral (hi.mul_const |S|) (ae_of_all _ fun t => by
        positivity)).trans_eq ?_)
    · show ‖χ (t - s) • vectorFieldForm P π (hZ.1 t)‖ ≤ |χ (t - s)| * |S|
      rw [norm_smul, Real.norm_eq_abs]
      rcases eq_or_ne (χ (t - s)) 0 with h | h
      · rw [h, abs_zero, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left
          ((hS t (not_lt.1 fun h' => h (hχs _ h'))).trans (le_abs_self S)) (abs_nonneg _)
    · rw [integral_mul_const, integral_sub_right_eq_self fun t => |χ t|]

omit [ConnectedSpace M] in
/-- A window of a velocity pairs nearly as the border of a near velocity moved to the window. -/
theorem abs_windowVelocity_sub_le {L : ℝ → Form M} {α' β' : Form M} (hZ : IsFlowLine P π α β Z)
    (hα : IsConnection α) (hβ : IsConnection β) (hL : IsFlowLine P π α' β' L)
    (hα' : IsConnection α') (hβ' : IsConnection β') {χ : ℝ → ℝ} (hχ : Continuous χ) {r s ε : ℝ}
    (hχs : ∀ t, r < |t| → χ t = 0) (hε : 0 ≤ ε)
    (hd : ∀ t, |t - s| ≤ r →
      ‖vectorFieldForm P π (hZ.1 t) - vectorFieldForm P π (hL.1 (t - s))‖ ≤ ε)
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ}
    (hQ : ∀ v, Q v = ∫ t, χ t * ⟪v t, ((vectorFieldForm P π (hL.1 t) : PairFields e) :
      Completion (PairFields e))⟫) (v : ℝ →ᵇ Completion (PairFields e)) :
    |(∫ t, ⟪(((χ (t - s) • vectorFieldForm P π (hZ.1 t) : formFields e) : PairFields e) :
      Completion (PairFields e)), v t⟫) - Q (shiftPath s v)| ≤ ε * (∫ t, |χ t|) * ‖v‖ := by
  rw [hQ]
  simp only [Submodule.coe_smul, Completion.coe_smul, shiftPath_apply]
  refine abs_integral_window_sub_le hχ hχs hε (continuous_coe_vectorFieldForm hZ hα hβ)
    (continuous_coe_vectorFieldForm hL hα' hβ') (fun t ht => ?_) v
  rw [← Completion.coe_sub, Completion.norm_coe, ← Submodule.coe_sub, ← Submodule.coe_norm]
  exact hd t ht

/-- **The adjoint solutions along a glued pair**, with one constant: for long necks, along every
trajectory near two regular trajectories of index one on their sides, whose velocity is near
theirs on the windows, the windows of its velocity serve as the two test paths. -/
theorem exists_adjointPair_bound (hL : IsFlowLine P π α β L) (hL' : IsFlowLine P π β γ L')
    (hα : IsConnection α) (hβ : IsConnection β) (hγ : IsConnection γ)
    (hreg : IsRegular P π L) (hone : HasIndexOne P π L)
    (hreg' : IsRegular P π L') (hone' : HasIndexOne P π L')
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ))
    (hinjγ : Function.Injective (hessianEnd P π hγ))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r : ℝ} (hχs : ∀ t, r < |t| → χ t = 0)
    (hJ : ∫ t, χ t * ‖vectorFieldForm P π (hL.1 t)‖ ^ 2 ≠ 0)
    (hJ' : ∫ t, χ t * ‖vectorFieldForm P π (hL'.1 t)‖ ^ 2 ≠ 0) :
    ∃ c L₀ ε : ℝ, 0 ≤ c ∧ 0 < ε ∧ ∀ T, L₀ ≤ T → ∀ (γ' : Form M) (Z : ℝ → Form M)
      (hγ' : IsConnection γ') (hZ : IsFlowLine P π α γ' Z),
      Function.Injective (hessianEnd P π hγ') →
      (∀ t, t ≤ T + L₀ → ∀ a x, ‖Z t a x - L t a x‖ ≤ ε) →
      (∀ t, T - L₀ ≤ t → ∀ a x, ‖Z t a x - L' (t - 2 * T) a x‖ ≤ ε) →
      (∀ t, |t| ≤ r → ‖vectorFieldForm P π (hZ.1 t) - vectorFieldForm P π (hL.1 t)‖ ≤ ε) →
      (∀ t, |t - 2 * T| ≤ r →
        ‖vectorFieldForm P π (hZ.1 t) - vectorFieldForm P π (hL'.1 (t - 2 * T))‖ ≤ ε) →
      ∀ (ρ : ℝ → ℝ) (f : formFields e) (l r' : ℝ), l ≤ r' → ContDiff ℝ ∞ ρ →
        (∀ t, t ∉ Icc l r' → ρ t = 0) →
        ∃ (u : PairPath M) (hu : IsBddPairPath e u) (m : Fin 2 → ℝ),
          Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
          Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
          (∀ t, hu.timeDeriv.fieldPath t + hessianEnd P π (hZ.1 t) (hu.fieldPath t) =
            ((∑ i, m i • χ (t - ![0, 2 * T] i) • vectorFieldForm P π (hZ.1 t) - ρ t • f :
              formFields e) : PairFields e)) ∧
          ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤
            c * ∫ t in l..r', ‖ρ t • f‖ := by
  obtain ⟨B₀, q₀, R₀, hB₀, hq₀, hq₀r, hR₀⟩ :=
    exists_velocityBorder hα hL hα hβ hreg hone hinjα hinjβ hχ.continuous hχs hJ
  obtain ⟨B₁, q₁, R₁, hB₁, hq₁, hq₁r, hR₁⟩ :=
    exists_velocityBorder hα hL' hβ hγ hreg' hone' hinjβ hinjγ hχ.continuous hχs hJ'
  obtain ⟨hV₀, S₀, hS₀, hS₀b⟩ := exists_norm_vectorFieldForm_le hL hα hβ
  obtain ⟨hV₁, S₁, hS₁, hS₁b⟩ := exists_norm_vectorFieldForm_le hL' hβ hγ
  obtain ⟨c, L₀, ε₀, hc, -, hε₀, hglue⟩ :=
    exists_shiftedBorder (fun _ _ => rfl) hR₀ hq₀r hR₁ hq₁r
  obtain ⟨CH, hCH, hnear⟩ := exists_norm_hessianEnd_sub_le P π
  have hX : 0 ≤ ∫ t, |χ t| := integral_nonneg fun t => abs_nonneg _
  obtain ⟨ε, hε, hle1, hεH, hεX⟩ := exists_small_radius hCH hε₀ (mul_nonneg hX hc)
  rw [← mul_assoc ε] at hεX
  refine ⟨c * (2 * c * 2 * ((∫ t, |χ t|) * |S₀ + S₁ + 1|) + 1), L₀, ε, by positivity, hε,
    fun T hT γ' Z hγ' hZ hinj hn₀ hn₁ hv₀ hv₁ ρ f l r' hlr hρ hρs => ?_⟩
  obtain ⟨hdiff, -⟩ := exists_hessianEnd_sub_le_of_isFlowLine hα hZ hα hγ'
  obtain ⟨B, hB, -⟩ := exists_isZeroOrderPath_linearized P π hZ.1 hdiff
  have hBu : ∀ t (q : PairFields e), B t q =
      ((extendedHessianEnd hα q - hessianEnd P π (hZ.1 t) q : PairFields e) :
        Completion (PairFields e)) := hB.apply_coe
  obtain ⟨hlow, hex⟩ := hglue T hT B
    (fun s hs => (norm_linearizedTerm_sub_le hα hZ.1 hBu (hL.1 s) (hB₀ s) s (by positivity)
      (hnear (hL.1 s) (hZ.1 s) ε hε (hn₀ s hs))).trans hεH)
    (fun s hs => (norm_linearizedTerm_sub_le hα hZ.1 hBu (hL'.1 (s - 2 * T)) (hB₁ _) s
      (by positivity) (hnear (hL'.1 _) (hZ.1 s) ε hε (hn₁ s hs))).trans hεH)
  let Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] Fin 2 → ℝ :=
    ContinuousLinearMap.pi ![q₀, q₁.comp (shiftPath (2 * T))]
  have hQn : ∀ v, ‖(q₀ v, q₁ (shiftPath (2 * T) v))‖ ≤ ‖Q v‖ := fun v =>
    max_le (norm_le_pi_norm (Q v) 0) (norm_le_pi_norm (Q v) 1)
  have hS : ∀ i t, |t - ![0, 2 * T] i| ≤ r →
      ‖vectorFieldForm P π (hZ.1 t)‖ ≤ S₀ + S₁ + 1 := fun i t ht => by
    fin_cases i
    · have h := norm_le_norm_add_norm_sub' (vectorFieldForm P π (hZ.1 t))
        (vectorFieldForm P π (hL.1 t))
      linarith [hv₀ t (by simpa using ht), hS₀b t]
    · have h := norm_le_norm_add_norm_sub' (vectorFieldForm P π (hZ.1 t))
        (vectorFieldForm P π (hL'.1 (t - 2 * T)))
      linarith [hv₁ t (by simpa using ht), hS₁b (t - 2 * T)]
  have hb := fun i => windowVelocity_bounds hZ hα hγ' hχ hχs (hS i)
  have hex' : ∀ (f' : ℝ →ᵇ Completion (PairFields e)) (y : Fin 2 → ℝ),
      ∃ v : ℝ →ᵇ Completion (PairFields e),
        IsWeak toCompletion (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd hα)) B f' v ∧
          Q v = y :=
    fun f' y => by
      obtain ⟨v, hv, hy⟩ := hex f' (y 0, y 1)
      exact ⟨v, hv, funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst hy, congrArg Prod.snd hy⟩)⟩
  have hθ : ∀ i (v : ℝ →ᵇ Completion (PairFields e)),
      |(∫ t, ⟪(((χ (t - ![0, 2 * T] i) • vectorFieldForm P π (hZ.1 t) : formFields e) :
        PairFields e) : Completion (PairFields e)), v t⟫) - Q v i| ≤
          ε * (∫ t, |χ t|) * ‖v‖ := fun i v => by
    fin_cases i
    · have h0 : shiftPath 0 v = v := BoundedContinuousFunction.ext fun t => by simp
      have h := abs_windowVelocity_sub_le hZ hα hγ' hL hα hβ hχ.continuous hχs hε.le (s := 0)
        (fun t ht => by simpa using hv₀ t (by simpa using ht)) hq₀ v
      rw [h0] at h
      exact h
    · exact abs_windowVelocity_sub_le hZ hα hγ' hL' hβ hγ hχ.continuous hχs hε.le hv₁ hq₁ v
  obtain ⟨u, hu, m, h₁, h₂, h₃, h₄⟩ := exists_adjointSolution_of_bordered hZ hα hγ' hinjα hinj
    hBu Q hc
    (fun f' v hv => (hlow f' v hv).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hQn v) _) hc))
    hex' (w := fun i t => χ (t - ![0, 2 * T] i) • vectorFieldForm P π (hZ.1 t))
    (fun i => (hb i).1) (fun i => (hb i).2.1)
    (fun i t (ht : |r| + |2 * T| < |t|) => (hb i).2.2.1 t (lt_of_le_of_lt (by
      fin_cases i <;> simp) ht)) (fun i => (hb i).2.2.2) hθ (by positivity)
    (by simpa using hεX) ρ f hlr hρ hρs
  exact ⟨u, hu, m, h₁, h₂, h₃, fun R' hR' => (h₄ R' hR').trans_eq
    (by rw [Fintype.card_fin, Nat.cast_ofNat])⟩

end FarTopology.InstantonClosed

end
