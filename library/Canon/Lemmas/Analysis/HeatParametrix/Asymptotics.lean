/-
Asymptotics of the cut off heat parametrix as time tends to zero.
-/
import Canon.Lemmas.Analysis.HeatParametrix.Residual
import Canon.Lemmas.Analysis.HeatParametrix.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Asymptotics of the heat parametrix

The cut off parametrix is differentiable in time, bounded by `s ^ (-d)`, converges to the delta
function, and the integral of a quadratic expression in it that annihilates total filtration
degree at most three has, in the scaling `s ^ (d - 4)`, the limit given by the leading symbols.
For the supertrace of a Dirac operator in dimension four this limit is the index density.
-/

open Finset MeasureTheory Filter AddMonoidAlgebra
open scoped ContDiff Topology

noncomputable section

namespace HeatParametrix

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The parametrix as a function of time is differentiable with derivative `Jet.timeDeriv`. -/
theorem Jet.hasDerivAt_approx (J : Jet A d) (N : ℕ) (χ : (Fin d → ℝ) → ℝ) {t : ℝ} (ht : 0 < t)
    (z : Fin d → ℝ) :
    HasDerivAt (fun r => J.approx N χ (Real.sqrt r) z) (χ z • J.timeDeriv N (Real.sqrt t) z) t := by
  refine (((J.hasDerivAt_kernel N (Real.sqrt_pos.2 ht).ne' z).scomp t
    (Real.hasDerivAt_sqrt ht.ne')).fun_const_smul (χ z)).congr_deriv ?_
  rw [smul_smul (1 / (2 * Real.sqrt t))]
  congr 1
  rw [one_div, inv_mul_cancel₀ (mul_pos two_pos (Real.sqrt_pos.2 ht)).ne', one_smul]

/-- The parametrix is continuous in scale and space jointly, away from scale zero. -/
theorem Jet.continuousAt_approx (J : Jet A d) (N : ℕ) {χ : (Fin d → ℝ) → ℝ} (hχ : Continuous χ)
    {s : ℝ} (hs : s ≠ 0) (z : Fin d → ℝ) :
    ContinuousAt (fun q : ℝ × (Fin d → ℝ) => J.approx N χ q.1 q.2) (s, z) :=
  (hχ.continuousAt.comp continuousAt_snd).smul
    ((tendsto_finsetSum _ fun (j : ℕ) _ => continuousAt_term ((j : ℤ) - d) (J.coef j) hs z).const_smul _)

/-- The time derivative is continuous in scale and space jointly, away from scale zero. -/
theorem Jet.continuousAt_timeDeriv (J : Jet A d) (N : ℕ) {s : ℝ} (hs : s ≠ 0) (z : Fin d → ℝ) :
    ContinuousAt (fun q : ℝ × (Fin d → ℝ) => J.timeDeriv N q.1 q.2) (s, z) :=
  (tendsto_finsetSum _ fun (j : ℕ) _ =>
    continuousAt_term ((j : ℤ) - d - 2) _ hs z).const_smul _

/-- The parametrix is smooth in space. -/
theorem Jet.contDiff_approx (J : Jet A d) (N : ℕ) {χ : (Fin d → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (s : ℝ) : ContDiff ℝ ∞ (J.approx N χ s) :=
  hχ.smul (J.contDiff_kernel N s)

/-- The parametrix vanishes off the support of the cutoff. -/
theorem Jet.approx_eq_zero (J : Jet A d) (N : ℕ) {χ : (Fin d → ℝ) → ℝ} (s : ℝ) {z : Fin d → ℝ}
    (hz : χ z = 0) : J.approx N χ s z = 0 := by
  simp [Jet.approx, hz]

/-- The parametrix is bounded by a multiple of `s ^ (-d)`. -/
theorem Jet.exists_norm_approx_le (J : Jet A d) (N : ℕ) {χ : (Fin d → ℝ) → ℝ} {M : ℝ}
    (hM : ∀ z, |χ z| ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ z, ‖J.approx N χ s z‖ ≤ K * s ^ (-(d : ℤ)) := by
  choose K hK hb using fun j : ℕ =>
    exists_norm_term_le (m := (j : ℤ) - d) (m₀ := -(d : ℤ)) (J.coef j) 0 (by omega)
  refine ⟨|M| * |(Real.sqrt (4 * Real.pi))⁻¹ ^ d| * ∑ j ∈ range (N + 1), K j,
    mul_nonneg (by positivity) (sum_nonneg fun j _ => hK j), fun s h0 h1 z => ?_⟩
  rw [Jet.approx, Jet.kernel, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    ← mul_assoc, mul_assoc (_ * _), sum_mul]
  refine mul_le_mul (mul_le_mul_of_nonneg_right ((hM z).trans (le_abs_self M)) (abs_nonneg _))
    ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)) (norm_nonneg _) (by positivity)
  simpa using hb j s h0 h1 z

/-- The integral of a bilinear expression in a term, in the scaled variable. -/
theorem integral_bilinear_term {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : A →L[ℝ] F →L[ℝ] V) (m : ℤ) (p : Poly A d) (g : (Fin d → ℝ) → F) {s : ℝ} (hs : 0 < s) :
    ∫ z, L (term m p s z) (g z) = s ^ (m + d) • ∫ w, L (gaussEval p w) (g (s • w)) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun w => L (gaussEval p w) (g (s • w))) hs.le
  simp only [smul_inv_smul₀ hs.ne', Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  simp only [term, map_smul, smul_apply]
  rw [integral_smul, h, smul_smul, zpow_add₀ hs.ne', zpow_natCast]

/-- **The initial condition.**  The parametrix converges to the delta function at the origin. -/
theorem Jet.tendsto_integral_approx {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace V] (J : Jet A d) (N : ℕ) {χ : (Fin d → ℝ) → ℝ} (hχ : Continuous χ) {M : ℝ}
    (hχM : ∀ z, |χ z| ≤ M) (hχ0 : χ 0 = 1) (L : A →L[ℝ] F →L[ℝ] V) {g : (Fin d → ℝ) → F}
    (hg : StronglyMeasurable g) {M' : ℝ} (hgM : ∀ z, ‖g z‖ ≤ M') (hg0 : ContinuousAt g 0) :
    Tendsto (fun s => ∫ z, L (J.approx N χ s z) (g z)) (𝓝[>] 0) (𝓝 (L 1 (g 0))) := by
  set C := (Real.sqrt (4 * Real.pi))⁻¹ ^ d
  set h := fun z => χ z • g z
  have hh : StronglyMeasurable h := hχ.stronglyMeasurable.smul hg
  have hhM : ∀ z, ‖h z‖ ≤ |M| * |M'| := fun z => by
    simp only [h, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((hχM z).trans (le_abs_self M)) ((hgM z).trans (le_abs_self M'))
      (norm_nonneg _) (abs_nonneg M)
  have hh0 : ContinuousAt h 0 := hχ.continuousAt.smul hg0
  have hint : ∀ (m : ℤ) (p : Poly A d) (s : ℝ), 0 < s →
      Integrable fun z => L (term m p s z) (h z) := fun m p s hs => by
    refine Integrable.mono' ((((integrable_gaussEval p).comp_smul (inv_ne_zero hs.ne')).smul
      (s ^ m)).norm.const_mul (‖L‖ * (|M| * |M'|))) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact L.aestronglyMeasurable_comp₂ (contDiff_term m p s 0).continuous.aestronglyMeasurable
        hh.aestronglyMeasurable
    · refine ((L _).le_opNorm _).trans ((mul_le_mul (L.le_opNorm _) (hhM z) (norm_nonneg _)
        (by positivity)).trans_eq ?_)
      simp only [term, Pi.smul_apply]
      ring
  have hsum : ∀ s : ℝ, 0 < s → ∫ z, L (J.approx N χ s z) (g z)
      = C • ∑ j ∈ range (N + 1), s ^ j • ∫ w, L (gaussEval (J.coef j) w) (h (s • w)) := by
    intro s hs
    have e : ∀ z, L (J.approx N χ s z) (g z)
        = C • ∑ j ∈ range (N + 1), L (term ((j : ℤ) - d) (J.coef j) s z) (h z) := fun z => by
      simp only [Jet.approx, Jet.kernel, C, h, map_smul, map_sum, smul_apply, _root_.sum_apply,
        smul_sum, smul_comm (χ z)]
    simp only [e]
    rw [integral_smul, integral_finsetSum _ fun j _ => hint _ _ _ hs]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [integral_bilinear_term L _ _ h hs, sub_add_cancel, zpow_natCast]
  refine (Tendsto.congr' (eventually_nhdsWithin_of_forall fun s hs => (hsum s hs).symm) ?_)
  have hlim : Tendsto (fun s : ℝ => C • ∑ j ∈ range (N + 1),
      s ^ j • ∫ w, L (gaussEval (J.coef j) w) (h (s • w))) (𝓝[>] 0)
      (𝓝 (C • ∑ j ∈ range (N + 1), (0 : ℝ) ^ j • ∫ w, L (gaussEval (J.coef j) w) (h 0))) :=
    (tendsto_finsetSum _ fun (j : ℕ) _ =>
      ((continuous_pow j).tendsto 0 |>.mono_left nhdsWithin_le_nhds).smul
        (tendsto_integral_bilinear_smul L (integrable_gaussEval _) hh hhM hh0)).const_smul C
  refine hlim.trans (le_of_eq (congrArg 𝓝 ?_))
  rw [sum_eq_single 0 (fun j _ hj => by simp [zero_pow hj]) (by simp), pow_zero, one_smul]
  have e : ∀ w, L (gaussEval (J.coef 0) w) (h 0) = gauss w • L 1 (g 0) := fun w => by
    simp [Jet.coef, gaussEval, h, hχ0]
  simp only [e]
  rw [integral_smul_const, integral_gauss, smul_smul, ← mul_pow,
    inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne', one_pow, one_smul]

/-- A bilinear expression in two coefficients times Gaussians is integrable. -/
theorem Jet.integrable_bilinear_coef (J : Jet A d) (L : A →L[ℝ] A →L[ℝ] V) (i j : ℕ) :
    Integrable fun w => L (gaussEval (J.coef i) w) (gaussEval (J.coef j) w) := by
  obtain ⟨K, -, hKb⟩ := exists_norm_gaussEval_le (J.coef i)
  refine Integrable.mono' ((integrable_gaussEval (J.coef j)).norm.const_mul (‖L‖ * K))
    (L.aestronglyMeasurable_comp₂ (contDiff_gaussEval _ 0).continuous.aestronglyMeasurable
      (contDiff_gaussEval _ 0).continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun w => ?_)
  exact ((L _).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hKb w) (norm_nonneg L))) (norm_nonneg _))

/-- The integral of a quadratic expression in the parametrix, term by term in the scaled
variable, when the expression annihilates total filtration degree at most three. -/
theorem Jet.IsFiltered.integral_approx_approx_eq [CompleteSpace V] {J : Jet A d}
    {F : ℕ → Submodule ℝ A} (hF : J.IsFiltered F) (N : ℕ) {χ : (Fin d → ℝ) → ℝ}
    (hχ : Continuous χ) {M : ℝ} (hχM : ∀ z, |χ z| ≤ M) {ρ : (Fin d → ℝ) → ℝ}
    (hρ : StronglyMeasurable ρ) {M' : ℝ} (hρM : ∀ z, |ρ z| ≤ M') (L : A →L[ℝ] A →L[ℝ] V)
    (hL : ∀ i j : ℕ, i + j ≤ 3 → ∀ x ∈ F i, ∀ y ∈ F j, L x y = 0) {s : ℝ} (hs : 0 < s) :
    s ^ ((d : ℤ) - 4) • ∫ z, ρ z • L (J.approx N χ s z) (J.approx N χ s z)
      = ((Real.sqrt (4 * Real.pi))⁻¹ ^ d) ^ 2 • ∑ p ∈ range (N + 1) ×ˢ range (N + 1),
          s ^ (p.1 + p.2 - 4) • ∫ w, (ρ (s • w) * χ (s • w) ^ 2) •
            L (gaussEval (J.coef p.1) w) (gaussEval (J.coef p.2) w) := by
  classical
  set C := (Real.sqrt (4 * Real.pi))⁻¹ ^ d
  set h := fun z => ρ z * χ z ^ 2
  have hh : StronglyMeasurable h := hρ.mul (hχ.pow 2).stronglyMeasurable
  have hhM : ∀ z, ‖h z‖ ≤ |M'| * |M| ^ 2 := fun z => by
    simp only [h, Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul ((hρM z).trans (le_abs_self M'))
      (pow_le_pow_left₀ (abs_nonneg _) ((hχM z).trans (le_abs_self M)) 2) (by positivity)
      (abs_nonneg M')
  set P := range (N + 1) ×ˢ range (N + 1)
  set f := fun (p : ℕ × ℕ) w => L (gaussEval (J.coef p.1) w) (gaussEval (J.coef p.2) w)
  have hf : ∀ p, Integrable (f p) := fun p => J.integrable_bilinear_coef L p.1 p.2
  have hfz : ∀ p : ℕ × ℕ, p.1 + p.2 ≤ 3 → f p = 0 := fun p hp => funext fun w =>
    hL _ _ hp _ (Submodule.smul_mem _ _ (evalAt_mem w (hF.coef_mem p.1)))
      _ (Submodule.smul_mem _ _ (evalAt_mem w (hF.coef_mem p.2)))
  have e : ∀ z, ρ z • L (J.approx N χ s z) (J.approx N χ s z)
      = C ^ 2 • ∑ p ∈ P, (s ^ ((p.1 : ℤ) - d) * s ^ ((p.2 : ℤ) - d)) •
          (h z • f p (s⁻¹ • z)) := fun z => by
    simp only [Jet.approx, Jet.kernel, term, map_smul, map_sum, smul_apply, _root_.sum_apply,
      smul_sum, P, sum_product, f, smul_smul, h, C]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    congr 1
    ring
  simp only [e]
  rw [integral_smul, smul_comm, integral_finsetSum]
  · congr 1
    rw [smul_sum]
    refine sum_congr rfl fun p _ => ?_
    have hc := Measure.integral_comp_inv_smul_of_nonneg volume
      (fun w => h (s • w) • f p w) hs.le
    simp only [smul_inv_smul₀ hs.ne', Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at hc
    rw [integral_smul, hc, smul_smul, smul_smul, ← zpow_natCast s d, ← zpow_natCast s (_ - 4),
      ← zpow_add₀ hs.ne', ← zpow_add₀ hs.ne', ← zpow_add₀ hs.ne']
    by_cases hp : p.1 + p.2 ≤ 3
    · have e0 : ∀ w, f p w = 0 := congrFun (hfz p hp)
      simp only [f] at e0
      simp [hfz p hp, e0]
    · congr 1
      congr 1
      push_cast [Nat.cast_sub (show 4 ≤ p.1 + p.2 by omega)]
      ring
  · intro p _
    refine Integrable.smul _ ?_
    refine Integrable.mono' (((hf p).comp_smul (inv_ne_zero hs.ne')).norm.const_mul
      (|M'| * |M| ^ 2)) (hh.aestronglyMeasurable.smul
        ((hf p).comp_smul (inv_ne_zero hs.ne')).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hhM z) (norm_nonneg _)

/-- **The quadratic bound.**  If the bilinear map `L` annihilates total degree at most three,
its integral in the parametrix is `O (s ^ (4 - d))`, uniformly in `L` and in the bounded density. -/
theorem Jet.IsFiltered.exists_norm_integral_approx_approx_le {J : Jet A d}
    {F : ℕ → Submodule ℝ A} (hF : J.IsFiltered F) (N : ℕ) {χ : (Fin d → ℝ) → ℝ}
    (hχ : Continuous χ) {M : ℝ} (hχM : ∀ z, |χ z| ≤ M) (M' : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : A →L[ℝ] A →L[ℝ] ℝ),
      (∀ i j : ℕ, i + j ≤ 3 → ∀ x ∈ F i, ∀ y ∈ F j, L x y = 0) →
      ∀ ρ : (Fin d → ℝ) → ℝ, StronglyMeasurable ρ → (∀ z, |ρ z| ≤ M') → ∀ s : ℝ, 0 < s → s ≤ 1 →
        |s ^ ((d : ℤ) - 4) * ∫ z, ρ z * L (J.approx N χ s z) (J.approx N χ s z)| ≤ K * ‖L‖ := by
  set C := (Real.sqrt (4 * Real.pi))⁻¹ ^ d
  choose K hK0 hK using fun j => exists_norm_gaussEval_le (J.coef j)
  set I := fun p : ℕ × ℕ => ∫ w : Fin d → ℝ, (|M'| * |M| ^ 2) * (K p.1 * ‖gaussEval (J.coef p.2) w‖)
  have hI : ∀ p, 0 ≤ I p := fun p => integral_nonneg fun w =>
    mul_nonneg (by positivity) (mul_nonneg (hK0 _) (norm_nonneg _))
  refine ⟨C ^ 2 * ∑ p ∈ range (N + 1) ×ˢ range (N + 1), I p,
    mul_nonneg (sq_nonneg _) (sum_nonneg fun p _ => hI p), fun L hL ρ hρ hρM s h0 h1 => ?_⟩
  rw [← smul_eq_mul, show (fun z => ρ z * L (J.approx N χ s z) (J.approx N χ s z))
    = fun z => ρ z • L (J.approx N χ s z) (J.approx N χ s z) from rfl,
    hF.integral_approx_approx_eq N hχ hχM hρ hρM L hL h0, smul_eq_mul, abs_mul,
    abs_of_nonneg (sq_nonneg _), mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_))
    (sq_nonneg _)
  rw [smul_eq_mul, abs_mul, abs_pow, abs_of_pos h0]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0.le h1)).trans ?_
  rw [← Real.norm_eq_abs, mul_comm (I p), ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((((integrable_gaussEval _).norm.const_mul _).const_mul _).const_mul _)
    (Eventually.of_forall fun w => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
  calc |ρ (s • w)| * |χ (s • w)| ^ 2 * ‖L (gaussEval (J.coef p.1) w) (gaussEval (J.coef p.2) w)‖
      ≤ (|M'| * |M| ^ 2) * (‖L‖ * K p.1 * ‖gaussEval (J.coef p.2) w‖) :=
        mul_le_mul (mul_le_mul ((hρM _).trans (le_abs_self M'))
          (pow_le_pow_left₀ (abs_nonneg _) ((hχM _).trans (le_abs_self M)) 2) (by positivity)
          (abs_nonneg M'))
          ((L _).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right ((L.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hK _ w) (norm_nonneg L))) (norm_nonneg _)))
          (norm_nonneg _) (by positivity)
    _ = ‖L‖ * (|M'| * |M| ^ 2 * (K p.1 * ‖gaussEval (J.coef p.2) w‖)) := by ring

/-- **The quadratic asymptotics.**  If the bilinear map `L` annihilates total degree at most
three, the integral of `L` of the parametrix with itself against a density equal to one at the
origin has in the scaling `s ^ (d - 4)` the limit given by the symbols `E` and `Q`. -/
theorem Jet.HasSymbols.tendsto_integral_approx_approx [CompleteSpace V] {J : Jet A d}
    {F : ℕ → Submodule ℝ A} {E : A} {B Q : Fin d → Fin d → A} (hS : J.HasSymbols F E B Q)
    {N : ℕ} (hN : 4 ≤ N) {χ : (Fin d → ℝ) → ℝ} (hχ : Continuous χ) {M : ℝ}
    (hχM : ∀ z, |χ z| ≤ M) (hχ0 : χ 0 = 1) {ρ : (Fin d → ℝ) → ℝ} (hρ : StronglyMeasurable ρ)
    {M' : ℝ} (hρM : ∀ z, |ρ z| ≤ M') (hρ0 : ContinuousAt ρ 0) (hρ1 : ρ 0 = 1)
    (L : A →L[ℝ] A →L[ℝ] V)
    (hL : ∀ i j : ℕ, i + j ≤ 3 → ∀ x ∈ F i, ∀ y ∈ F j, L x y = 0) :
    Tendsto (fun s => s ^ ((d : ℤ) - 4) • ∫ z, ρ z • L (J.approx N χ s z) (J.approx N χ s z))
      (𝓝[>] 0) (𝓝 ((Real.sqrt (8 * Real.pi))⁻¹ ^ d •
        (L 1 ((2⁻¹ : ℝ) • (E * E) - (2 / 3 : ℝ) • ∑ i, Q i i)
          + L ((2⁻¹ : ℝ) • (E * E) - (2 / 3 : ℝ) • ∑ i, Q i i) 1 + L E E))) := by
  classical
  have hF := hS.toIsFiltered
  set C := (Real.sqrt (4 * Real.pi))⁻¹ ^ d
  set h := fun z => ρ z * χ z ^ 2
  have hh : StronglyMeasurable h := hρ.mul (hχ.pow 2).stronglyMeasurable
  have hhM : ∀ z, ‖h z‖ ≤ |M'| * |M| ^ 2 := fun z => by
    simp only [h, Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul ((hρM z).trans (le_abs_self M'))
      (pow_le_pow_left₀ (abs_nonneg _) ((hχM z).trans (le_abs_self M)) 2) (by positivity)
      (abs_nonneg M')
  have hh0 : ContinuousAt h 0 := hρ0.mul (hχ.continuousAt.pow 2)
  set P := range (N + 1) ×ˢ range (N + 1)
  set f := fun (p : ℕ × ℕ) w => L (gaussEval (J.coef p.1) w) (gaussEval (J.coef p.2) w)
  have hf : ∀ p, Integrable (f p) := fun p => J.integrable_bilinear_coef L p.1 p.2
  have hfz : ∀ p : ℕ × ℕ, p.1 + p.2 ≤ 3 → f p = 0 := fun p hp => funext fun w =>
    hL _ _ hp _ (Submodule.smul_mem _ _ (evalAt_mem w (hF.coef_mem p.1)))
      _ (Submodule.smul_mem _ _ (evalAt_mem w (hF.coef_mem p.2)))
  set smulR : V →L[ℝ] ℝ →L[ℝ] V := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hsum : ∀ s : ℝ, 0 < s →
      s ^ ((d : ℤ) - 4) • ∫ z, ρ z • L (J.approx N χ s z) (J.approx N χ s z)
      = C ^ 2 • ∑ p ∈ P, s ^ (p.1 + p.2 - 4) • ∫ w, h (s • w) • f p w :=
    fun s hs => hF.integral_approx_approx_eq N hχ hχM hρ hρM L hL hs
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun s hs => (hsum s hs).symm) ?_
  have hterm : ∀ p : ℕ × ℕ, Tendsto (fun s : ℝ => s ^ (p.1 + p.2 - 4) • ∫ w, h (s • w) • f p w)
      (𝓝[>] 0) (𝓝 (if p.1 + p.2 = 4 then ∫ w, f p w else 0)) := by
    intro p
    have hp := tendsto_integral_bilinear_smul smulR (hf p) hh hhM hh0
    simp only [smulR, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] at hp
    have hpow := ((continuous_pow (p.1 + p.2 - 4)).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine (hpow.smul hp).trans (le_of_eq (congrArg 𝓝 ?_))
    split
    · rename_i h4
      simp [h4, h, hρ1, hχ0]
    · rename_i h4
      by_cases hp3 : p.1 + p.2 ≤ 3
      · simp [hfz p hp3]
      · rw [zero_pow (by omega), zero_smul]
  refine ((tendsto_finsetSum P fun p _ => hterm p).const_smul (C ^ 2)).trans
    (le_of_eq (congrArg 𝓝 ?_))
  set X := (2⁻¹ : ℝ) • (E * E) - (3⁻¹ : ℝ) • ∑ i, Q i i
  set Y := fun w : Fin d → ℝ => X - ∑ i, ∑ j, (w i * w j) • (3⁻¹ : ℝ) • Q i j
  have hev4 : ∀ w, evalAt w (J.coef 4) - Y w ∈ F 3 := fun w => by
    have := evalAt_mem w hS.coef_four
    simpa [Y, X, map_sum, monoVal_add, monoVal_single, monoVal_zero] using this
  have hev2 : ∀ w, evalAt w (J.coef 2) + E ∈ F 1 := fun w => by
    simpa [monoVal_zero] using evalAt_mem w hS.coef_two
  have hev0 : ∀ w : Fin d → ℝ, evalAt w (J.coef 0) = 1 := fun w => by simp [Jet.coef]
  have hev1 : ∀ w, evalAt w (J.coef 1) ∈ F 0 := fun w => evalAt_mem w hF.coef_one_mem
  have hev : ∀ n w, evalAt w (J.coef n) ∈ F n := fun n w => evalAt_mem w (hF.coef_mem n)
  -- the sum of the pairs of total order four, in the leading symbols
  have htop : ∀ w, ∑ p ∈ P, (if p.1 + p.2 = 4 then f p w else 0)
      = gauss w ^ 2 • (L 1 (Y w) + L (Y w) 1 + L E E) := by
    intro w
    have hz1 : L (evalAt w (J.coef 1)) (evalAt w (J.coef 3)) = 0 :=
      hL 0 3 le_rfl _ (hev1 w) _ (hev 3 w)
    have hz3 : L (evalAt w (J.coef 3)) (evalAt w (J.coef 1)) = 0 :=
      hL 3 0 le_rfl _ (hev 3 w) _ (hev1 w)
    have h04 : L 1 (evalAt w (J.coef 4)) = L 1 (Y w) := by
      rw [← sub_eq_zero, ← map_sub]
      exact hL 0 3 le_rfl _ hF.one_mem _ (hev4 w)
    have h40 : L (evalAt w (J.coef 4)) 1 = L (Y w) 1 := by
      rw [← sub_eq_zero, ← sub_apply, ← map_sub]
      exact hL 3 0 le_rfl _ (hev4 w) _ hF.one_mem
    have h22 : L (evalAt w (J.coef 2)) (evalAt w (J.coef 2)) = L E E := by
      have h1 := hL 1 2 le_rfl _ (hev2 w) _ (hev 2 w)
      have h2 := hL 2 1 le_rfl _ hS.E_mem _ (hev2 w)
      rw [map_add, add_apply, add_eq_zero_iff_eq_neg] at h1
      rw [map_add, add_eq_zero_iff_eq_neg] at h2
      rw [h1, h2, neg_neg]
    rw [← sum_filter, show P.filter (fun p => p.1 + p.2 = 4)
      = ({(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} : Finset (ℕ × ℕ)) from by
        ext ⟨a, b⟩
        simp only [mem_filter, P, mem_product, mem_range, mem_insert, mem_singleton, Prod.mk.injEq]
        omega]
    simp only [f, gaussEval, map_smul, smul_apply, smul_smul, ← sq, mem_insert, mem_singleton,
      Prod.mk.injEq, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, zero_ne_one,
      OfNat.ofNat_ne_one, Nat.reduceEqDiff, and_self, or_self, not_false_eq_true,
      sum_insert, sum_singleton, hev0, hz1, hz3, h04, h40, h22, smul_zero, smul_add]
    abel
  have hint : ∀ i j : Fin d, Integrable fun w : Fin d → ℝ => w i * w j * gauss w ^ 2 := by
    intro i j
    refine Integrable.mono' (integrable_pow_mul_gauss 2)
      (((continuous_apply i).mul (continuous_apply j)).mul
        ((contDiff_gauss 0).continuous.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (gauss w))]
    refine mul_le_mul ?_ ?_ (sq_nonneg _) (by positivity)
    · rw [sq]
      exact mul_le_mul (by linarith [norm_le_pi_norm w i, Real.norm_eq_abs (w i)])
        (by linarith [norm_le_pi_norm w j, Real.norm_eq_abs (w j)]) (abs_nonneg _) (by positivity)
    · rw [sq]
      exact mul_le_of_le_one_right (gauss_pos w).le (gauss_le_one w)
  have hg2 : Integrable fun w : Fin d → ℝ => gauss w ^ 2 := by
    simp only [funext gauss_sq_eq_prod]
    exact Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq (by norm_num)
  have hpieces : ∀ w, gauss w ^ 2 • (L 1 (Y w) + L (Y w) 1 + L E E)
      = gauss w ^ 2 • (L 1 X + L X 1 + L E E) - ∑ i, ∑ j, (w i * w j * gauss w ^ 2) •
          (L 1 ((3⁻¹ : ℝ) • Q i j) + L ((3⁻¹ : ℝ) • Q i j) 1) := by
    intro w
    simp only [Y, map_sub, map_sum, map_smul, sub_apply, _root_.sum_apply, smul_apply, smul_add,
      smul_sub, smul_sum, smul_smul, sum_add_distrib, mul_comm _ (gauss w ^ 2), mul_assoc]
    abel
  calc C ^ 2 • ∑ p ∈ P, (if p.1 + p.2 = 4 then ∫ w, f p w else 0)
      = C ^ 2 • ∫ w, ∑ p ∈ P, (if p.1 + p.2 = 4 then f p w else 0) := by
        congr 1
        rw [integral_finsetSum]
        · exact sum_congr rfl fun p _ => by split <;> simp
        · exact fun p _ => by split <;> simp [hf]
    _ = C ^ 2 • (Real.sqrt (2 * Real.pi) ^ d • (L 1 X + L X 1 + L E E)
          - ∑ i, Real.sqrt (2 * Real.pi) ^ d •
              (L 1 ((3⁻¹ : ℝ) • Q i i) + L ((3⁻¹ : ℝ) • Q i i) 1)) := by
        congr 1
        simp only [htop, hpieces]
        rw [integral_sub (hg2.smul_const _)
          (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
            (hint i j).smul_const _),
          integral_smul_const, integral_gauss_sq, integral_finsetSum _ fun i _ =>
            integrable_finsetSum _ fun j _ => (hint i j).smul_const _]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => (hint i j).smul_const _]
        simp only [integral_smul_const, integral_mul_mul_gauss_sq, ite_smul, zero_smul,
          sum_ite_eq, mem_univ, if_true]
    _ = _ := by
        have hC : C ^ 2 * Real.sqrt (2 * Real.pi) ^ d = (Real.sqrt (8 * Real.pi))⁻¹ ^ d := by
          rw [← pow_mul, mul_comm d 2, pow_mul, ← mul_pow]
          congr 1
          rw [inv_pow, Real.sq_sqrt (by positivity),
            show 8 * Real.pi = (4 * Real.pi) ^ 2 / (2 * Real.pi) by field_simp; ring,
            Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity), inv_div]
          ring
        rw [← smul_sum, ← smul_sub, smul_smul, hC]
        congr 1
        simp only [X, map_sub, map_smul, map_sum, sub_apply, smul_apply, _root_.sum_apply,
          sum_add_distrib, ← smul_sum]
        match_scalars <;> norm_num

end HeatParametrix
