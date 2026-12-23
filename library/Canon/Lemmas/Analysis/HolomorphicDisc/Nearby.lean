/-
Holomorphic discs for nearly standard structures.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.Contraction
import Canon.Lemmas.Analysis.HolomorphicDisc.Estimates
import Canon.Lemmas.Analysis.HolomorphicDisc.Solution
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Holomorphic discs for nearly standard structures

For an almost complex structure that is near the standard one, with its first derivative, there are
holomorphic discs of a fixed size with a given point and a given tangent vector, and they are nearly
affine.

## Main results

* `HolomorphicDisc.exists_nearly_affine`: this statement.
-/

open MeasureTheory Set Metric ContinuousLinearMap Complex
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction

noncomputable section

namespace HolomorphicDisc

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

universe u

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]

/-- The arguments of the coefficients are bounded by the parameters and the potential. -/
theorem norm_argument_lt {x : Param W × Lp W 4 (volume : Measure ℂ)} {r : ℝ} (h1 : ‖x.1‖ < r)
    (h2 : ‖potential x.2‖ < r) : ‖argument W x‖ < r := by
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le ((norm_nonneg x.1).trans
    (le_max_left _ _))).2 fun z => ?_) (max_lt h1 h2)
  rw [argument_apply, Prod.norm_mk]
  exact max_le_max le_rfl (BoundedContinuousFunction.norm_coe_le_norm _ z)

/-- The solutions of the equation for nearly standard structures are a smooth family. -/
theorem exists_solutions (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] {δ : ℝ} (hδ : 0 < δ) : ∃ ε : ℝ≥0, 0 < ε ∧
    ∀ J : W → W →L[ℝ] W, ContDiff ℝ ∞ J →
      (∀ w, ‖ContinuousLinearMap.id ℝ W + lsmul ℝ ℂ I ∘L J w‖ ≤ ε) → LipschitzWith ε J →
      ∃ φ : ℂ × W × W → Lp W 4 (volume : Measure ℂ), ContDiffOn ℝ ∞ φ (ball 0 1) ∧
        (∀ x ∈ ball (0 : ℂ × W × W) 1, ‖potential (φ x) 0‖ ≤ δ ∧
          ‖fderiv ℝ (fun x => potential (φ x) 0) x‖ ≤ δ ∧ 
          ‖argument W ((1 / 2, x), φ x)‖ < 1 ∧
          discMap J ((1 / 2, x), φ x) = φ x) ∧
        ∀ t y, (t, y) ∈ ball (0 : ℂ × W × W) 1 → φ (t, y) = translate t (φ (0, y)) := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  by_contra hG
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_discMap W
  obtain ⟨P, hP0, hP⟩ : ∃ P : ℝ≥0, 0 < P ∧
      ∀ f : Lp W 4 (volume : Measure ℂ), ‖potential f‖ ≤ P * ‖f‖ :=
    ⟨‖(potential : Lp W 4 (volume : Measure ℂ) →L[ℝ] ℂ →ᵇ W)‖₊ + 1, by positivity, fun f =>
      (potential.le_opNorm f).trans (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg f))⟩
  have hP0' : (0 : ℝ) < P := hP0
  set r : ℝ := min 1 (1 / P) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  obtain ⟨ε, hε, h1, h2, h3⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ (C * ε : ℝ) ≤ 1 / 2 ∧
      C * ε ≤ r / 2 ∧ P * (C * ε) ≤ δ := by
    have hm : 0 < min (1 / 2) (min (r / 2) (δ / P)) :=
      lt_min (by norm_num) (lt_min (half_pos hr0) (div_pos hδ hP0'))
    have h4 : C * (min (1 / 2) (min (r / 2) (δ / P)) / (C + 1)) ≤
        min (1 / 2) (min (r / 2) (δ / P)) := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hm.le
    refine ⟨Real.toNNReal (min (1 / 2) (min (r / 2) (δ / P)) / (C + 1)),
      Real.toNNReal_pos.2 (by positivity), ?_⟩
    rw [Real.coe_toNNReal _ (by positivity)]
    refine ⟨h4.trans (min_le_left _ _), h4.trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    rw [← le_div_iff₀' hP0']
    exact h4.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine hG ⟨ε, hε, fun J hJ hJ1 hJ2 => ?_⟩
  obtain ⟨hn, hL⟩ := hC J ε hJ hJ1 hJ2
  have hpot : ∀ f : Lp W 4 (volume : Measure ℂ), ‖f‖ < r → ‖potential f‖ < 1 := fun f hf =>
    (hP f).trans_lt (by
      have h := hf.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ hP0', mul_comm] at h)
  have harg : ∀ q ∈ ball (0 : ℂ × W × W) 1 ×ˢ ball (0 : Lp W 4 (volume : Measure ℂ)) r,
      ‖(((1 / 2 : ℝ), q.1), q.2)‖ ≤ 1 ∧ ‖argument W ((1 / 2, q.1), q.2)‖ < 1 := fun q hq => by
    have hq1 := mem_ball_zero_iff.1 hq.1
    have hq2 := mem_ball_zero_iff.1 hq.2
    have h4 : ‖((1 / 2 : ℝ), q.1)‖ < 1 := by
      rw [Prod.norm_mk]
      exact max_lt (by norm_num) hq1
    refine ⟨?_, norm_argument_lt h4 (hpot _ hq2)⟩
    rw [Prod.norm_mk]
    exact max_le h4.le (hq2.le.trans (min_le_left _ _))
  have hΦ : ContDiffOn ℝ ∞ (fun q : (ℂ × W × W) × Lp W 4 (volume : Measure ℂ) =>
      discMap J ((1 / 2, q.1), q.2)) (ball 0 1 ×ˢ ball 0 r) := fun q hq => by
    have h4 := contDiffAt_discMap (J := fun q => J q.2) one_pos le_rfl
      (hJ.comp contDiff_snd).contDiffOn (q := ((0 : ℝ), ((1 / 2, q.1), q.2))) (harg q hq).2
    have h5 : ContDiff ℝ ∞ fun q : (ℂ × W × W) × Lp W 4 (volume : Measure ℂ) =>
      ((0 : ℝ), (((1 / 2 : ℝ), q.1), q.2)) := by fun_prop
    exact (ContDiffAt.comp (f := fun q : (ℂ × W × W) × Lp W 4 (volume : Measure ℂ) =>
      ((0 : ℝ), (((1 / 2 : ℝ), q.1), q.2))) q h4 h5.contDiffAt).contDiffWithinAt
  have hΦL : LipschitzOnWith (C * ε) (fun q : (ℂ × W × W) × Lp W 4 (volume : Measure ℂ) =>
      discMap J ((1 / 2, q.1), q.2)) (ball 0 1 ×ˢ ball 0 r) :=
    LipschitzOnWith.of_dist_le_mul fun q hq q' hq' => by
      have h4 := hL.dist_le_mul _ (harg q hq) _ (harg q' hq')
      rwa [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, ← Prod.dist_eq] at h4
  obtain ⟨φ, hφ, hφL, hφe⟩ := exists_contraction_fixedPoint isOpen_ball hr0 (by exact_mod_cast h1)
    hΦ (fun q hq => (hn _ (harg q hq).1 (harg q hq).2).trans h2) hΦL
  have hmem : ∀ x ∈ ball (0 : ℂ × W × W) 1,
      (x, φ x) ∈ ball (0 : ℂ × W × W) 1 ×ˢ ball (0 : Lp W 4 (volume : Measure ℂ)) r := fun x hx =>
    ⟨hx, mem_ball_zero_iff.2 ((hφe x hx).1.trans_lt (half_lt_self hr0))⟩
  refine ⟨φ, hφ, fun x hx => ⟨?_, ?_, (harg _ (hmem x hx)).2, (hφe x hx).2.1⟩, fun t y hx => ?_⟩
  · have h4 := hn _ (harg _ (hmem x hx)).1 (harg _ (hmem x hx)).2
    rw [(hφe x hx).2.1] at h4
    exact (BoundedContinuousFunction.norm_coe_le_norm _ 0).trans ((hP _).trans
      ((mul_le_mul_of_nonneg_left h4 P.2).trans h3))
  · have h4 : LipschitzOnWith (P * (C * ε)) (fun x => potential (φ x) 0) (ball 0 1) :=
      LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => by
        have h5 := hφL.dist_le_mul x hx x' hx'
        rw [dist_eq_norm] at h5 ⊢
        rw [← BoundedContinuousFunction.sub_apply, ← map_sub, NNReal.coe_mul, mul_assoc]
        exact (BoundedContinuousFunction.norm_coe_le_norm _ 0).trans ((hP _).trans
          (mul_le_mul_of_nonneg_left h5 P.2))
    refine (norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hx) h4).trans ?_
    exact_mod_cast h3
  · have hx' := mem_ball_zero_iff.1 hx
    rw [Prod.norm_mk, max_lt_iff] at hx'
    have hx0 : ((0 : ℂ), y) ∈ ball (0 : ℂ × W × W) 1 := by
      rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero]
      exact max_lt one_pos hx'.2
    have hn' : translate t (φ (0, y)) ∈ ball (0 : Lp W 4 (volume : Measure ℂ)) r := by
      rw [mem_ball_zero_iff, LinearIsometry.norm_map]
      exact mem_ball_zero_iff.1 (hmem _ hx0).2
    exact ((hφe _ hx).2.2 _ (mem_ball_zero_iff.1 hn') (discMap_translate
      (isSmoothFibreFamily_coefficient_one hJ) hx'.1.le (harg _ (hmem _ hx0)).2
      (harg (_, _) ⟨hx, hn'⟩).2 (hφe _ hx0).2.1)).symm

/-- **Nearly affine holomorphic discs** with a given point and a given tangent vector, of a fixed
size, for nearly standard structures. -/
theorem exists_nearly_affine (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ J : W → W →L[ℝ] W, ContDiff ℝ ∞ J →
      (∀ w, ‖ContinuousLinearMap.id ℝ W + lsmul ℝ ℂ I ∘L J w‖ ≤ ε) → LipschitzWith ε J →
      ∀ p v : W, ‖p‖ ≤ 1 / 4 → ‖v‖ ≤ 1 / 4 → ∃ U : ℂ → W, ContDiffOn ℝ ∞ U (ball 0 1) ∧
        U 0 = p ∧ fderiv ℝ U 0 1 = v ∧ ∀ t ∈ ball (0 : ℂ) (1 / 2),
          (∀ h, ‖fderiv ℝ U t h - h • v‖ ≤ η * ‖h‖) ∧
            fderiv ℝ U t I = J (U t) (fderiv ℝ U t 1) := by
  have hδ : 0 < min (η / 2) (1 / 4) := lt_min (half_pos hη) (by norm_num)
  set δ := min (η / 2) (1 / 4)
  have hδη : δ ≤ η / 2 := min_le_left _ _
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨ε, hε, h⟩ := exists_solutions W hδ
  refine ⟨ε / 2, by positivity, fun J hJ hJ1 hJ2 p v hp hv => ?_⟩
  have hJ2' : LipschitzWith ε fun w => J ((2 : ℝ) • w) := by
    refine LipschitzWith.of_dist_le_mul fun w w' => (hJ2.dist_le_mul _ _).trans_eq ?_
    rw [dist_smul₀, Real.norm_ofNat]
    push_cast
    ring
  obtain ⟨φ, hφ, hφe, hφt⟩ := h (fun w => J ((2 : ℝ) • w)) (hJ.comp (contDiff_const_smul 2))
    (fun w => (hJ1 _).trans (by push_cast; linarith [ε.2])) hJ2'
  set Ψ : ℂ × W × W → W := fun x => potential (φ x) 0 with hΨ
  let E : Lp W 4 (volume : Measure ℂ) →L[ℝ] W :=
    BoundedContinuousFunction.evalCLM ℝ (0 : ℂ) ∘L potential
  have hΨs : ContDiffOn ℝ ∞ Ψ (ball 0 1) := E.contDiff.comp_contDiffOn hφ
  have hmem : ∀ {t : ℂ} {y : W × W}, ‖t‖ < 1 → ‖y‖ < 1 → (t, y) ∈ ball (0 : ℂ × W × W) 1 :=
    fun ht hy => by
      rw [mem_ball_zero_iff, Prod.norm_mk]
      exact max_lt ht hy
  let U : W × W → ℂ → W := fun y t => y.1 + t • y.2 + potential (φ (t, y)) 0
  have hd : ∀ y : W × W, ‖y‖ < 1 → ∀ t : ℂ, ‖t‖ < 1 → ∀ a,
      fderiv ℝ (U y) t a = a • y.2 + fderiv ℝ Ψ (t, y) (a, 0) := fun y hy t ht a => by
    have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ (t, y)) (t, y) :=
      ((hΨs.contDiffAt (isOpen_ball.mem_nhds (hmem ht hy))).differentiableAt
        (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (U y) ((lsmul ℝ ℂ).flip y.2 + fderiv ℝ Ψ (t, y) ∘L inl ℝ ℂ (W × W)) t :=
      (((lsmul ℝ ℂ).flip y.2).hasFDerivAt.const_add y.1).add
        (HasFDerivAt.comp (f := fun t : ℂ => (t, y)) t h1
          ((hasFDerivAt_id t).prodMk (hasFDerivAt_const _ _)))
    rw [h2.fderiv]
    rfl
  have hball : ∀ y ∈ closedBall (p, v) δ, ‖y‖ < 1 := fun y hy => by
    have h1 : ‖(p, v)‖ ≤ 1 / 4 := by
      rw [Prod.norm_mk]
      exact max_le hp hv
    linarith [norm_le_norm_add_norm_sub' y (p, v), mem_closedBall_iff_norm.1 hy]
  have hΨt : ∀ y : W × W, ‖y‖ < 1 → ∀ t : ℂ, ‖t‖ < 1 → ∀ a, ‖fderiv ℝ Ψ (t, y) (a, 0)‖ ≤ δ * ‖a‖ :=
    fun y hy t ht a => by
      refine ((fderiv ℝ Ψ (t, y)).le_opNorm _).trans ?_
      rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg a)]
      exact mul_le_mul_of_nonneg_right (hφe _ (hmem ht hy)).2.1 (norm_nonneg a)
  have h01 : ‖(0 : ℂ)‖ < 1 := by simp
  -- the point and the tangent vector
  have hNc : ContinuousOn (fun y => (U y 0, fderiv ℝ (U y) 0 1)) (closedBall (p, v) δ) := by
    have hc : ContinuousOn (fun y : W × W => ((0 : ℂ), y)) (closedBall (p, v) δ) := by fun_prop
    have hm : MapsTo (fun y : W × W => ((0 : ℂ), y)) (closedBall (p, v) δ) (ball 0 1) :=
      fun y hy => hmem h01 (hball y hy)
    refine ContinuousOn.prodMk ?_ (ContinuousOn.congr (f := fun y => (1 : ℂ) • y.2 +
      fderiv ℝ Ψ (0, y) (1, 0)) ?_ fun y hy => hd y (hball y hy) 0 h01 1)
    · exact ContinuousOn.add (by fun_prop) (hΨs.continuousOn.comp hc hm)
    · exact ContinuousOn.add (by fun_prop)
        (((hΨs.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).comp hc hm).clm_apply
          continuousOn_const)
  obtain ⟨y, hy, hN⟩ := exists_eq_of_norm_sub_le hδ hNc fun y hy => by
    have hy1 := hball y hy
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    refine max_le ?_ ?_
    · have h1 : U y 0 - y.1 = Ψ (0, y) := by simp [U, hΨ]
      rw [h1]
      exact (hφe _ (hmem h01 hy1)).1
    · rw [hd y hy1 0 h01, one_smul, add_sub_cancel_left]
      exact (hΨt y hy1 0 h01 1).trans_eq (by simp)
  have hy1 := hball y hy
  have hc : ContDiff ℝ ∞ fun t : ℂ => (t, y) := by fun_prop
  refine ⟨U y, ContDiffOn.add (ContDiff.contDiffOn (by fun_prop)) (hΨs.comp hc.contDiffOn
    fun t ht => hmem (mem_ball_zero_iff.1 ht) hy1), congrArg Prod.fst hN, congrArg Prod.snd hN,
    fun t ht => ⟨fun a => ?_, ?_⟩⟩
  · have ht1 : ‖t‖ < 1 := (mem_ball_zero_iff.1 ht).trans (by norm_num)
    have h1 : fderiv ℝ (U y) t a - a • v = a • (y.2 - v) + fderiv ℝ Ψ (t, y) (a, 0) := by
      rw [hd y hy1 t ht1, smul_sub]
      abel
    have h2 : ‖y.2 - v‖ ≤ δ := (norm_snd_le (y - (p, v))).trans (mem_closedBall_iff_norm.1 hy)
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    nlinarith [hΨt y hy1 t ht1 a, norm_nonneg a, mul_le_mul_of_nonneg_left h2 (norm_nonneg a)]
  · obtain ⟨-, -, h1, h2⟩ := hφe (0, y) (hmem h01 hy1)
    have ht' : ∀ t ∈ ball (0 : ℂ) (1 / 2), (t, y) ∈ ball (0 : ℂ × W × W) 1 := fun t ht =>
      hmem ((mem_ball_zero_iff.1 ht).trans (by norm_num)) hy1
    have hJ' : ContDiff ℝ ∞ fun w => J ((2 : ℝ) • w) := hJ.comp (contDiff_const_smul 2)
    have hUc : ContinuousOn (fun t => (1 / 2 : ℝ) • U y t) (ball 0 (1 / 2)) :=
      (ContinuousOn.add (Continuous.continuousOn (by fun_prop))
        (hΨs.continuousOn.comp hc.continuous.continuousOn ht')).const_smul _
    have h3 := fderiv_I_of_translate (φ := fun t => φ (t, y)) (p := y.1) (v := y.2)
      (isSmoothFibreFamily_coefficient_one hJ') le_rfl (hφ.comp hc.contDiffOn ht') h1 h2
      (fun t ht => hφt t y (ht' t ht)) (hJ'.continuous.comp_continuousOn hUc) ht
    rwa [smul_smul, mul_one_div_cancel two_ne_zero, one_smul] at h3

end HolomorphicDisc
