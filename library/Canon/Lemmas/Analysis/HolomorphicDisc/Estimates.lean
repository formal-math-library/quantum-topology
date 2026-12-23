/-
The equation of small discs for structures near the standard one.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.Family

/-!
# The equation of small discs for nearly standard structures

If the structure `J` is near the standard one, with its first derivative, then the right side of
the equation of small discs is small and has a small Lipschitz constant, uniformly in `J`.

## Main results

* `HolomorphicDisc.exists_lipschitzOnWith_discMap`: this statement.
-/

open MeasureTheory ContinuousLinearMap Complex FloerAnalysis
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction

noncomputable section

namespace HolomorphicDisc

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

universe u

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] {J : W → W →L[ℝ] W} {ε : ℝ≥0}

/-- The coefficients are small. -/
theorem norm_coefficient_le (h : ∀ w, ‖ContinuousLinearMap.id ℝ W + lsmul ℝ ℂ I ∘L J w‖ ≤ ε) (ζ : ℂ)
    (y : Param W × W) : ‖coefficient J ζ y‖ ≤ ε := by
  rw [coefficient, norm_smul, Real.norm_of_nonneg bump.nonneg]
  exact (mul_le_of_le_one_left (norm_nonneg _) bump.le_one).trans (h _)

/-- The coefficients have a small Lipschitz constant. -/
theorem exists_norm_coefficient_sub_le : ∃ C : ℝ≥0,
    ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
      (J : W → W →L[ℝ] W) (ε : ℝ≥0),
      (∀ w, ‖ContinuousLinearMap.id ℝ W + lsmul ℝ ℂ I ∘L J w‖ ≤ ε) → LipschitzWith ε J →
      ∀ ζ : ℂ, ‖ζ‖ ≤ 3 → ∀ y y' : Param W × W, ‖y‖ ≤ 1 → ‖y'‖ ≤ 1 →
        ‖coefficient J ζ y - coefficient J ζ y'‖ ≤ C * ε * ‖y - y'‖ := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := 1)
    bump.hasCompactSupport bump.contDiff one_ne_zero
  refine ⟨K + 13, fun W _ _ _ _ J ε h hJ ζ hζ => ?_⟩
  rintro ⟨⟨ρ, t, p, v⟩, w⟩ ⟨⟨ρ', t', p', v'⟩, w'⟩ hy hy'
  set m := ρ • (p + (ζ + t) • v + w) with hm
  set m' := ρ' • (p' + (ζ + t') • v' + w') with hm'
  set d := ‖(((ρ, t, p, v), w) : Param W × W) - ((ρ', t', p', v'), w')‖ with hd
  have hd' : ‖ρ - ρ'‖ ≤ d ∧ ‖t - t'‖ ≤ d ∧ ‖p - p'‖ ≤ d ∧ ‖v - v'‖ ≤ d ∧ ‖w - w'‖ ≤ d := by
    have h1 : d ≤ d := le_rfl
    nth_rw 1 [hd] at h1
    simp only [Prod.mk_sub_mk, Prod.norm_mk, max_le_iff] at h1
    exact ⟨h1.1.1, h1.1.2.1, h1.1.2.2.1, h1.1.2.2.2, h1.2⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd'
  simp only [Prod.norm_mk, max_le_iff] at hy hy'
  have h6 : ‖m - m'‖ ≤ 13 * d := by
    have e1 : m - m' = (ρ - ρ') • (p + (ζ + t) • v + w) +
        ρ' • ((p - p') + ((ζ + t) • (v - v') + (t - t') • v') + (w - w')) := by
      simp only [hm, hm']
      module
    have h7 : ‖ζ + t‖ ≤ 4 := (norm_add_le _ _).trans (by linarith [hy.1.2.1])
    have hd0 : 0 ≤ d := norm_nonneg _
    have e2 : ‖p + (ζ + t) • v + w‖ ≤ 6 := by
      refine norm_add₃_le.trans ?_
      rw [norm_smul]
      nlinarith [hy.1.2.2.1, hy.1.2.2.2, hy.2, norm_nonneg v, norm_nonneg (ζ + t)]
    have e3 : ‖(p - p') + ((ζ + t) • (v - v') + (t - t') • v') + (w - w')‖ ≤ 7 * d := by
      have e4 : ‖(ζ + t) • (v - v')‖ ≤ 4 * d := by
        rw [norm_smul]
        exact mul_le_mul h7 h4 (norm_nonneg _) (by norm_num)
      have e5 : ‖(t - t') • v'‖ ≤ d := by
        rw [norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hy'.1.2.2.2).trans h2
      refine norm_add₃_le.trans ?_
      linarith [norm_add_le ((ζ + t) • (v - v')) ((t - t') • v')]
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have e6 := mul_le_mul h1 e2 (norm_nonneg _) hd0
    have e7 := mul_le_mul hy'.1.1 e3 (norm_nonneg _) zero_le_one
    linarith
  have h7 : ‖bump (ζ + t) - bump (ζ + t')‖ ≤ K * d := by
    have h8 := hK.norm_sub_le (ζ + t) (ζ + t')
    rw [add_sub_add_left_eq_sub] at h8
    exact h8.trans (mul_le_mul_of_nonneg_left h2 K.2)
  have h8 : ‖J m - J m'‖ ≤ ε * (13 * d) :=
    (hJ.norm_sub_le m m').trans (mul_le_mul_of_nonneg_left h6 ε.2)
  have e : coefficient J ζ ((ρ, t, p, v), w) - coefficient J ζ ((ρ', t', p', v'), w') =
      (bump (ζ + t) - bump (ζ + t')) • (ContinuousLinearMap.id ℝ W + lsmul ℝ ℂ I ∘L J m) +
        bump (ζ + t') • (lsmul ℝ ℂ I ∘L (J m - J m')) := by
    simp only [coefficient, ← hm, ← hm', comp_sub]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg bump.nonneg]
  have h9 := mul_le_mul h7 (h m) (norm_nonneg _) (by positivity)
  have h10 : bump (ζ + t') * ‖lsmul ℝ ℂ I ∘L (J m - J m')‖ ≤ ε * (13 * d) := by
    refine (mul_le_of_le_one_left (norm_nonneg _) bump.le_one).trans
      ((opNorm_comp_le _ _).trans (le_trans ?_ h8))
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    exact (opNorm_lsmul_apply_le I).trans_eq norm_I
  push_cast
  linarith

/-- The coefficients of a smooth structure are a smooth family. -/
theorem isSmoothFibreFamily_coefficient_one [FiniteDimensional ℝ W] (hJ : ContDiff ℝ ∞ J) :
    IsSmoothFibreFamily (fun z => coefficient J (retract z)) 1 :=
  isSmoothFibreFamily_coefficient_left (J := fun q => J q.2) le_rfl
    (hJ.comp contDiff_snd).contDiffOn 0

set_option maxSynthPendingDepth 3 in
/-- **The right side of the equation** is small and has a small Lipschitz constant if the structure
is near the standard one. -/
theorem exists_lipschitzOnWith_discMap (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] : ∃ C : ℝ≥0,
    ∀ (J : W → W →L[ℝ] W) (ε : ℝ≥0), ContDiff ℝ ∞ J →
      (∀ w, ‖ContinuousLinearMap.id ℝ W + lsmul ℝ ℂ I ∘L J w‖ ≤ ε) → LipschitzWith ε J →
      (∀ x, ‖x‖ ≤ 1 → ‖argument W x‖ < 1 → ‖discMap J x‖ ≤ C * ε) ∧
        LipschitzOnWith (C * ε) (discMap J) {x | ‖x‖ ≤ 1 ∧ ‖argument W x‖ < 1} := by
  obtain ⟨K, hK⟩ := exists_norm_coefficient_sub_le.{u}
  set L := velocity W
  set F := fibreMul (α := ℂ) (V := W) (U := W) volume 4
  refine ⟨‖F‖₊ * (K * ‖argument W‖₊ + 1) * ‖L‖₊, fun J ε hJ h hL => ?_⟩
  have hg := isSmoothFibreFamily_coefficient_one hJ
  let A : Param W × Lp W 4 (volume : Measure ℂ) → ℂ →ᵇ W →L[ℝ] W := fun x =>
    fibreMap (fun z => coefficient J (retract z)) (argument W x)
  have hA : ∀ x, ‖argument W x‖ < 1 → ‖A x‖ ≤ ε := fun x hx => by
    refine (BoundedContinuousFunction.norm_le ε.2).2 fun z => ?_
    rw [hg.fibreMap_apply hx]
    exact norm_coefficient_le h _ _
  have hA' : ∀ x x', ‖argument W x‖ < 1 → ‖argument W x'‖ < 1 →
      ‖A x - A x'‖ ≤ K * ε * (‖argument W‖ * ‖x - x'‖) := fun x x' hx hx' => by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => ?_
    rw [BoundedContinuousFunction.sub_apply, hg.fibreMap_apply hx, hg.fibreMap_apply hx']
    refine (hK W J ε h hL _ (norm_retract_le z) _ _
      ((BoundedContinuousFunction.norm_coe_le_norm _ z).trans hx.le)
      ((BoundedContinuousFunction.norm_coe_le_norm _ z).trans hx'.le)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine le_trans ?_ ((argument W).le_opNorm (x - x'))
    rw [map_sub]
    exact BoundedContinuousFunction.norm_coe_le_norm (argument W x - argument W x') z
  have hd : ∀ x, discMap J x = F (A x) (L x) := fun x => rfl
  have hLn : ∀ x, ‖x‖ ≤ 1 → ‖L x‖ ≤ ‖L‖ := fun x hx =>
    (L.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg L) hx)
  refine ⟨fun x hx hx' => ?_, LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_⟩
  · rw [hd]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hA x hx') (norm_nonneg F)) (hLn x hx)
      (norm_nonneg _) (by positivity)
    refine (F.le_opNorm₂ _ _).trans (h1.trans ?_)
    push_cast
    have h2 : 0 ≤ K * ‖argument W‖ * (‖F‖ * ε * ‖L‖) := by positivity
    linarith
  · rw [dist_eq_norm, dist_eq_norm, hd, hd]
    have e : F (A x) (L x) - F (A x') (L x') = F (A x - A x') (L x) + F (A x') (L (x - x')) := by
      simp only [map_sub, sub_apply]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (F.le_opNorm₂ _ _) (F.le_opNorm₂ _ _)).trans ?_)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hA' x x' hx.2 hx'.2) (norm_nonneg F))
      (hLn x hx.1) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hA x' hx'.2) (norm_nonneg F))
      (L.le_opNorm (x - x')) (norm_nonneg _) (by positivity)
    refine (add_le_add h1 h2).trans_eq ?_
    push_cast
    ring

end HolomorphicDisc
