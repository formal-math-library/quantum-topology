/-
An elementary step near its tangency: cores touching the fixed curves once, graphs on both sides.
-/
import Canon.Lemmas.FloerApplications.Signs.Tangency.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The normal form of a tangency

About the level `t₀` of the pencil of a short step the bands `G (u, t₀ r sin u + (1 - r) y)` have
the circles of that level as cores and the neighbouring ones as graphs of the multiples of one
wave.  At a non-degenerate tangency the fixed curves are, in a small square of these bands, the
graph of a function with a non-degenerate extremum, and the sign of the multiple says on which
side two crossings are born.

## Main results

* `FarFloer.Signs.isBandFamily_levelBand`: the bands about a level.
* `FarFloer.Signs.IsTangencyAt`: cores with one tangency, in normal form.
* `FarFloer.Signs.exists_isTangencyAt`: elementary steps have it at their tangency.
-/

noncomputable section

open Set Function Filter Topology Manifold FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n m : Type*}

/-- The band about the level `t₀` of the pencil of `r sin` in the band `G`. -/
def levelBand (G : ℝ × ℝ → S) (r t₀ : ℝ) (p : ℝ × ℝ) : S :=
  G (p.1, t₀ * (r * Real.sin p.1) + (1 - r) * p.2)

/-- The wave which is the pencil in the band about a level. -/
def levelWave (r u : ℝ) : ℝ :=
  r / (1 - r) * Real.sin u

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The graphs of the pencil in the band about a level. -/
theorem levelBand_levelWave (G : ℝ × ℝ → S) {r : ℝ} (hr : r < 1) (t₀ t u : ℝ) :
    levelBand G r t₀ (u, (t - t₀) * levelWave r u) = G (u, t * (r * Real.sin u)) := by
  have : (1 : ℝ) - r ≠ 0 := by linarith
  unfold levelBand levelWave
  congr 1
  refine Prod.ext rfl ?_
  field_simp
  ring

/-- A point of the band about a level lies in the band. -/
theorem abs_levelBand_lt {r t₀ : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (ht : t₀ ∈ Icc (0 : ℝ) 1) {u y : ℝ}
    (hy : |y| < 1) : |t₀ * (r * Real.sin u) + (1 - r) * y| < 1 := by
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg hr, abs_mul,
    abs_of_pos (sub_pos.2 hr1)]
  have h1 : t₀ * (r * |Real.sin u|) ≤ 1 * (r * 1) := mul_le_mul ht.2
    (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one u) hr) (by positivity) zero_le_one
  have h2 : (1 - r) * |y| < (1 - r) * 1 := mul_lt_mul_of_pos_left hy (sub_pos.2 hr1)
  linarith

/-- **The band about a level is a band.** -/
theorem isBand_levelBand [RiemannSurface S] {G : ℝ × ℝ → S} (hG : IsBand G) {r t₀ : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (ht : t₀ ∈ Icc (0 : ℝ) 1) : IsBand (levelBand G r t₀) := by
  let A : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, t₀ * (r * Real.sin p.1) + (1 - r) * p.2)
  have hA : ContDiff ℝ ∞ A := contDiff_fst.prodMk
    ((contDiff_const.mul (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst))).add
      (contDiff_const.mul contDiff_snd))
  have hAd : ∀ p, Bijective (fderiv ℝ A p) := by
    intro p
    have h : HasFDerivAt A ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((t₀ * (r * Real.cos p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 - r) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      refine (hasFDerivAt_fst).prodMk ?_
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => t₀ * (r * Real.sin q.1))
          ((t₀ * (r * Real.cos p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        (((Real.hasDerivAt_sin p.1).const_mul r).const_mul t₀).comp_hasFDerivAt p hasFDerivAt_fst
      exact h1.add ((hasFDerivAt_snd).const_mul (1 - r))
    rw [h.fderiv]
    have hr' : (1 : ℝ) - r ≠ 0 := by linarith
    refine ⟨fun v w hvw => ?_, fun w => ⟨(w.1, (w.2 - t₀ * (r * Real.cos p.1) * w.1) / (1 - r)),
      ?_⟩⟩
    · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', add_apply,
        smul_apply, smul_eq_mul, Prod.mk.injEq] at hvw
      obtain ⟨h1, h2⟩ := hvw
      rw [h1] at h2
      exact Prod.ext h1 (mul_left_cancel₀ hr' (by linarith))
    · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', add_apply,
        smul_apply, smul_eq_mul]
      refine Prod.ext rfl ?_
      field_simp
      ring
  refine ⟨hG.contMDiff.comp hA.contMDiff, fun u y => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩
  · show G (u + 2 * π, t₀ * (r * Real.sin (u + 2 * π)) + (1 - r) * y) = _
    rw [Real.sin_add_two_pi, hG.periodic]
    rfl
  · refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S ?_
      (hG.isLocalDiffeomorphAt (A p) (abs_levelBand_lt hr hr1 ht hp))
    exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hA.contMDiff y)
      (by rw [mfderiv_eq_fderiv]; exact hAd p)
  · obtain ⟨h2, k, hk⟩ := hG.injective (A p) (A q) (abs_levelBand_lt hr hr1 ht hp)
      (abs_levelBand_lt hr hr1 ht hq) h
    simp only [A] at h2 hk
    rw [show p.1 = q.1 + k * (2 * π) by linarith, Real.sin_add_int_mul_two_pi] at h2
    exact ⟨mul_left_cancel₀ (show (1 : ℝ) - r ≠ 0 by linarith) (by linarith), k, hk⟩

/-- **The bands about a level** are disjoint bands off the same set. -/
theorem isBandFamily_levelBand [RiemannSurface S] {K : Set S} {G : n → ℝ × ℝ → S}
    (hG : IsBandFamily K G) {r t₀ : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (ht : t₀ ∈ Icc (0 : ℝ) 1) :
    IsBandFamily K fun i => levelBand (G i) r t₀ where
  isBand i := isBand_levelBand (hG.isBand i) hr hr1 ht
  eq_of_apply_eq i j _ _ hp hq h :=
    hG.eq_of_apply_eq i j _ _ (abs_levelBand_lt hr hr1 ht hp) (abs_levelBand_lt hr hr1 ht hq) h
  notMem i _ hp := hG.notMem i _ (abs_levelBand_lt hr hr1 ht hp)

/-- The cores of the bands `G` are transverse to the curves `α` except at `G i₀ (u₀, 0)`, where,
in a square of radius `ρ`, the curves are the graph of `q`, with a non-degenerate extremum on the
side of the wave `h`; so the graphs of small positive multiples of `h` have two new crossings
there and those of negative ones none.  The zeros of `h` on the cores are off the curves. -/
structure IsTangencyAt (G : n → ℝ × ℝ → S) (h : n → ℝ → ℝ) (α : m → ℝ → S) (i₀ : n) (u₀ : ℝ)
    (q : ℝ → ℝ) (ρ : ℝ) : Prop where
  /-- Each wave has two simple zeros in a period. -/
  twoCrossing : ∀ i, ∃ a b, IsTwoCrossing (h i) a b
  /-- The zeros of the waves on the cores are off the curves. -/
  ne_of_eq_zero : ∀ i j σ u, h i u = 0 → α j σ ≠ G i (u, 0)
  /-- The other common points with the cores are transverse. -/
  transverse : ∀ i j σ u, α j σ = G i (u, 0) → G i (u, 0) ≠ G i₀ (u₀, 0) →
    signedArea (curveVelocity (α j) σ) (curveVelocity (fun v => G i (v, 0)) u) ≠ 0
  /-- The radius is positive. -/
  radius_pos : 0 < ρ
  /-- The square is narrower than a turn and lies in the strip. -/
  radius_lt : ρ < 1
  /-- The function is twice continuously differentiable on the square. -/
  contDiffOn : ContDiffOn ℝ 2 q (Icc (u₀ - ρ) (u₀ + ρ))
  /-- The curve passes through the tangency. -/
  apply_eq_zero : q u₀ = 0
  /-- It is tangent to the core there. -/
  deriv_eq_zero : deriv q u₀ = 0
  /-- The extremum is non-degenerate, on the side of the wave. -/
  birth : 0 < deriv (deriv q) u₀ * h i₀ u₀
  /-- In the square the curves are the graph of `q`. -/
  square : ∀ u y, |u - u₀| ≤ ρ → |y| ≤ ρ → ((∃ j σ, α j σ = G i₀ (u, y)) ↔ y = q u)

/-- The second derivative of a product at a double zero of the first factor. -/
theorem deriv_deriv_mul_of_eq_zero {y k : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x)
    (hk : ContDiffAt ℝ 2 k x) (h₀ : y x = 0) (h₁ : deriv y x = 0) :
    deriv (deriv fun s => y s * k s) x = deriv (deriv y) x * k x := by
  have hev : deriv (fun s => y s * k s) =ᶠ[𝓝 x] fun s => deriv y s * k s + y s * deriv k s := by
    filter_upwards [hy.eventually (by simp), hk.eventually (by simp)] with s hys hks
    exact deriv_fun_mul (hys.differentiableAt (by simp)) (hks.differentiableAt (by simp))
  have hd : ∀ {f : ℝ → ℝ}, ContDiffAt ℝ 2 f x → DifferentiableAt ℝ (deriv f) x := fun {f} hf => by
    obtain ⟨U, hU, hfU⟩ := hf.contDiffOn le_rfl (by simp)
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
    exact ((hfU.mono hVU).deriv_of_isOpen hVo (m := 1) le_rfl).differentiableOn one_ne_zero
      |>.differentiableAt (hVo.mem_nhds hxV)
  rw [hev.deriv_eq, deriv_fun_add ((hd hy).fun_mul (hk.differentiableAt (by simp)))
    ((hy.differentiableAt (by simp)).fun_mul (hd hk)),
    deriv_fun_mul (hd hy) (hk.differentiableAt (by simp)),
    deriv_fun_mul (hy.differentiableAt (by simp)) (hd hk), h₀, h₁]
  ring

/-- The second derivative of a composition at a critical point of the outer function. -/
theorem deriv_deriv_comp_of_eq_zero {y g : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y (g x))
    (hg : ContDiffAt ℝ 2 g x) (h₁ : deriv y (g x) = 0) :
    deriv (deriv (y ∘ g)) x = deriv (deriv y) (g x) * deriv g x ^ 2 := by
  have hev : deriv (y ∘ g) =ᶠ[𝓝 x] fun s => deriv y (g s) * deriv g s := by
    filter_upwards [hg.continuousAt.eventually (hy.eventually (by simp)),
      hg.eventually (by simp)] with s hys hgs
    exact deriv_comp s (hys.differentiableAt (by simp)) (hgs.differentiableAt (by simp))
  have hd : ∀ {f : ℝ → ℝ} {z : ℝ}, ContDiffAt ℝ 2 f z → DifferentiableAt ℝ (deriv f) z :=
    fun {f z} hf => by
      obtain ⟨U, hU, hfU⟩ := hf.contDiffOn le_rfl (by simp)
      obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
      exact ((hfU.mono hVU).deriv_of_isOpen hVo (m := 1) le_rfl).differentiableOn one_ne_zero
        |>.differentiableAt (hVo.mem_nhds hxV)
  have hdg := hg.differentiableAt (n := 2) (by simp)
  rw [hev.deriv_eq, deriv_fun_mul ((hd hy).fun_comp' x hdg) (hd hg),
    show deriv (fun s => deriv y (g s)) x = deriv (deriv y) (g x) * deriv g x from
      deriv_comp x (hd hy) hdg, h₁]
  ring

/-- A non-zero multiple of the sine has two simple zeros in a period. -/
theorem exists_isTwoCrossing_const_mul_sin {c : ℝ} (hc : c ≠ 0) :
    ∃ a b, IsTwoCrossing (fun u => c * Real.sin u) a b := by
  rcases lt_or_gt_of_ne hc with h | h
  · refine ⟨π, 2 * π, contDiff_const.mul Real.contDiff_sin, fun u => by simp,
      by linarith [Real.pi_pos], by linarith [Real.pi_pos], by simp, by simp, ?_, ?_,
      fun u hu => mul_pos_of_neg_of_neg h ?_, fun u hu => mul_neg_of_neg_of_pos h ?_⟩
    · rw [((Real.hasDerivAt_sin π).const_mul c).deriv]
      simp [h.ne]
    · rw [((Real.hasDerivAt_sin (2 * π)).const_mul c).deriv]
      simp [h.ne]
    · rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hu.2]) (by linarith [hu.1])
    · rw [← Real.sin_sub_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2])
  · refine ⟨0, π, contDiff_const.mul Real.contDiff_sin, fun u => by simp,
      Real.pi_pos, by linarith [Real.pi_pos], by simp, by simp, ?_, ?_,
      fun u hu => mul_pos h (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2),
      fun u hu => mul_neg_of_pos_of_neg h ?_⟩
    · rw [((Real.hasDerivAt_sin 0).const_mul c).deriv]
      simp [h.ne']
    · rw [((Real.hasDerivAt_sin π).const_mul c).deriv]
      simp [h.ne']
    · rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hu.2]) (by linarith [hu.1])

variable [RiemannSurface S] [Finite m]

/-- **The tangency of an elementary step in normal form.**  In the bands about the level of a
non-degenerate tangency, the only one of that level, the cores have the normal form for the
pencil or for its negative. -/
theorem exists_isTangencyAt {K L : Set S} {G : n → ℝ × ℝ → S} (hG : IsBandFamily K G)
    {α : m → ℝ → S} (hα : IsCircleSystem L α) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {t₀ : ℝ}
    (ht : t₀ ∈ Icc (0 : ℝ) 1) (hz : ∀ i j σ u, Real.sin u = 0 → α j σ ≠ G i (u, 0))
    {i₀ : n} {j₀ : m} {σ₀ u₀ : ℝ} (he : α j₀ σ₀ = G i₀ (u₀, t₀ * (r * Real.sin u₀)))
    (htan : signedArea (curveVelocity (α j₀) σ₀)
      (curveVelocity (fun v => G i₀ (v, t₀ * (r * Real.sin v))) u₀) = 0)
    (hone : ∀ i j σ u, α j σ = G i (u, t₀ * (r * Real.sin u)) →
      signedArea (curveVelocity (α j) σ)
        (curveVelocity (fun v => G i (v, t₀ * (r * Real.sin v))) u) = 0 →
      G i (u, t₀ * (r * Real.sin u)) = G i₀ (u₀, t₀ * (r * Real.sin u₀)))
    (hnd : deriv (deriv fun s => levelThrough (G i₀) r (α j₀ s)) σ₀ ≠ 0) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∃ q ρ, IsTangencyAt (fun i => levelBand (G i) r t₀)
      (fun _ u => e * levelWave r u) α i₀ u₀ q ρ := by
  have hr' : (1 : ℝ) - r ≠ 0 := by linarith
  set G₀ : n → ℝ × ℝ → S := fun i => levelBand (G i) r t₀
  have hG₀ : IsBandFamily K G₀ := isBandFamily_levelBand hG hr.le hr1 ht
  have hcore : ∀ i v, G₀ i (v, 0) = G i (v, t₀ * (r * Real.sin v)) := fun i v => by
    simp [G₀, levelBand]
  have hsin : Real.sin u₀ ≠ 0 := fun h => hz i₀ j₀ σ₀ u₀ h (by rw [he, h]; simp)
  have he₀ : α j₀ σ₀ = G₀ i₀ (u₀, 0) := he.trans (hcore i₀ u₀).symm
  -- the curve in the coordinates of the band
  obtain ⟨Φ, hΦ₀, hΦG⟩ := (hG₀.isBand i₀).isLocalDiffeomorphAt (u₀, 0) (by simp)
  set Q : ℝ → ℝ × ℝ := fun s => Φ.invFun (α j₀ s)
  have hσU : α j₀ σ₀ ∈ Φ.target := by rw [he₀, hΦG hΦ₀]; exact Φ.map_source hΦ₀
  have hQ₀ : Q σ₀ = (u₀, 0) := by
    simp only [Q]
    rw [he₀, hΦG hΦ₀]
    exact Φ.left_inv hΦ₀
  have hQd : ContDiffAt ℝ ∞ Q σ₀ := contMDiffAt_iff_contDiffAt.1
    (((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hσU))).comp σ₀
      (hα.contMDiff j₀ σ₀))
  have hQev : ∀ᶠ s in 𝓝 σ₀, G₀ i₀ (Q s) = α j₀ s ∧ Q s ∈ Φ.source := by
    filter_upwards [(hα.contMDiff j₀).continuous.continuousAt.preimage_mem_nhds
      (Φ.open_target.mem_nhds hσU)] with s hs
    exact ⟨(hΦG (Φ.map_target hs)).trans (Φ.right_inv hs), Φ.map_target hs⟩
  set U : ℝ → ℝ := fun s => (Q s).1
  set Yf : ℝ → ℝ := fun s => (Q s).2
  have hU : ContDiffAt ℝ ∞ U σ₀ := contDiffAt_fst.comp σ₀ hQd
  have hY : ContDiffAt ℝ ∞ Yf σ₀ := contDiffAt_snd.comp σ₀ hQd
  have hU₀ : U σ₀ = u₀ := congrArg Prod.fst hQ₀
  have hY₀ : Yf σ₀ = 0 := congrArg Prod.snd hQ₀
  have hdQ : HasDerivAt Q (deriv U σ₀, deriv Yf σ₀) σ₀ :=
    (hU.differentiableAt (by simp)).hasDerivAt.prodMk (hY.differentiableAt (by simp)).hasDerivAt
  -- tangency
  have hγ : α j₀ =ᶠ[𝓝 σ₀] G₀ i₀ ∘ Q := hQev.mono fun s hs => hs.1.symm
  have hY₁ : deriv Yf σ₀ = 0 := by
    by_contra hne
    refine (hG₀.isBand i₀).signedArea_curveVelocity_ne_zero hdQ
      ((hasDerivAt_id u₀).prodMk (hasDerivAt_const u₀ (0 : ℝ))) hγ
      (δ := fun v => G i₀ (v, t₀ * (r * Real.sin v)))
      (Eventually.of_forall fun v => (hcore i₀ v).symm) hQ₀ (by simp [hQ₀]) ?_ htan
    simpa using hne
  have hU₁ : deriv U σ₀ ≠ 0 := by
    intro hzero
    refine hα.velocity_ne_zero j₀ σ₀ ?_
    rw [(hG₀.isBand i₀).curveVelocity_eq hdQ hγ, hzero, hY₁, Prod.mk_zero_zero, map_zero]
  -- the level along the curve
  have hwU : ∀ᶠ s in 𝓝 σ₀, Real.sin (U s) ≠ 0 :=
    ((Real.continuous_sin.continuousAt.comp hU.continuousAt).eventually_ne (by simpa [hU₀]))
  have hL : (fun s => levelThrough (G i₀) r (α j₀ s)) =ᶠ[𝓝 σ₀]
      fun s => t₀ + Yf s * ((1 - r) / (r * Real.sin (U s))) := by
    have hb : ∀ᶠ s in 𝓝 σ₀, |Yf s| < 1 :=
      (continuous_abs.continuousAt.comp hY.continuousAt).eventually_lt continuousAt_const
        (by simp [hY₀])
    filter_upwards [hQev, hwU, hb] with s hs hw hb
    rw [← hs.1]
    show levelThrough (G i₀) r (G i₀ (U s, t₀ * (r * Real.sin (U s)) + (1 - r) * Yf s)) = _
    rw [levelThrough_apply (hG.isBand i₀) (abs_levelBand_lt hr.le hr1 ht hb)]
    simp only
    field_simp
  set k : ℝ → ℝ := fun s => (1 - r) / (r * Real.sin (U s))
  have hk : ContDiffAt ℝ 2 k σ₀ := (contDiffAt_const.div
    (contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.comp σ₀
      (hU.of_le (WithTop.coe_le_coe.2 le_top))))
    (mul_ne_zero hr.ne' (by rw [hU₀]; exact hsin)))
  have hL₂ : deriv (deriv fun s => levelThrough (G i₀) r (α j₀ s)) σ₀ =
      deriv (deriv Yf) σ₀ * k σ₀ := by
    rw [hL.deriv.deriv_eq,
      ← deriv_deriv_mul_of_eq_zero (hY.of_le (WithTop.coe_le_coe.2 le_top)) hk hY₀ hY₁]
    exact congrArg (fun f => deriv f σ₀) (deriv_const_add' t₀)
  have hY₂ : deriv (deriv Yf) σ₀ ≠ 0 := fun h => hnd (by rw [hL₂, h, zero_mul])
  -- the curve as a graph
  have hUd : HasFDerivAt U ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hU₁) :
      ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) σ₀ := by
    refine (hU.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  set σinv : ℝ → ℝ := hU.localInverse hUd (by simp)
  set E := hU.toOpenPartialHomeomorph U hUd (by simp) with hE
  have hEσ : σ₀ ∈ E.source := hU.mem_toOpenPartialHomeomorph_source hUd (by simp)
  have hEu : u₀ ∈ E.target := hU₀ ▸ hU.image_mem_toOpenPartialHomeomorph_target hUd (by simp)
  have hEinv : ∀ u, σinv u = E.symm u := fun u => rfl
  have hσinv₀ : σinv u₀ = σ₀ := by rw [← hU₀]; exact hU.localInverse_apply_image hUd (by simp)
  have hσinv : ContDiffAt ℝ ∞ σinv u₀ := hU₀ ▸ hU.to_localInverse hUd (by simp)
  have hσ₁ : deriv σinv u₀ = (deriv U σ₀)⁻¹ := by
    refine (HasDerivAt.of_local_left_inverse hσinv.continuousAt
      (by rw [hσinv₀]; exact (hU.differentiableAt (by simp)).hasDerivAt) hU₁ ?_).deriv
    filter_upwards [E.open_target.mem_nhds hEu] with u hu
    rw [hEinv]
    exact E.right_inv hu
  set q : ℝ → ℝ := Yf ∘ σinv
  have hq : ContDiffAt ℝ ∞ q u₀ := ContDiffAt.comp u₀ (by rw [hσinv₀]; exact hY) hσinv
  have hq₁ : deriv q u₀ = 0 := by
    rw [deriv_comp u₀ (by rw [hσinv₀]; exact hY.differentiableAt (by simp))
      (hσinv.differentiableAt (by simp)), hσinv₀, hY₁, zero_mul]
  have hq₂ : deriv (deriv q) u₀ = deriv (deriv Yf) σ₀ * (deriv U σ₀)⁻¹ ^ 2 := by
    rw [deriv_deriv_comp_of_eq_zero (by rw [hσinv₀]; exact hY.of_le (WithTop.coe_le_coe.2 le_top))
      (hσinv.of_le (WithTop.coe_le_coe.2 le_top)) (by rw [hσinv₀]; exact hY₁), hσinv₀, hσ₁]
  have hw₀ : levelWave r u₀ ≠ 0 :=
    mul_ne_zero (div_ne_zero hr.ne' hr') hsin
  obtain ⟨e, he₁, hpos⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      0 < deriv (deriv q) u₀ * (e * levelWave r u₀) := by
    have hne : deriv (deriv q) u₀ * levelWave r u₀ ≠ 0 := by
      rw [hq₂]
      exact mul_ne_zero (mul_ne_zero hY₂ (pow_ne_zero 2 (inv_ne_zero hU₁))) hw₀
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  -- the square
  have hnear : ∀ᶠ s in 𝓝 σ₀, s ∈ E.source ∧ G₀ i₀ (Q s) = α j₀ s ∧ |U s - u₀| < 1 ∧ |Yf s| < 1 := by
    refine (E.open_source.eventually_mem hEσ).and ((hQev.mono fun s hs => hs.1).and
      (((continuous_abs.continuousAt.comp (hU.continuousAt.sub continuousAt_const)).eventually_lt
        continuousAt_const (by simp [hU₀])).and
      ((continuous_abs.continuousAt.comp hY.continuousAt).eventually_lt continuousAt_const
        (by simp [hY₀]))))
  obtain ⟨δ', hδ', hnear'⟩ := Metric.eventually_nhds_iff.1 hnear
  set δ := min δ' 1 / 2
  have hδ : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := by
    simp only [δ]
    linarith [min_le_right δ' 1]
  have hmem : ∀ s, |s - σ₀| ≤ δ → s ∈ E.source ∧ G₀ i₀ (Q s) = α j₀ s ∧ |U s - u₀| < 1 ∧
      |Yf s| < 1 := fun s hs => hnear' (by
    rw [Real.dist_eq]
    refine hs.trans_lt ?_
    simp only [δ]
    linarith [min_le_left δ' 1])
  classical
  set R : Set S := (⋃ j, α j '' (if j = j₀ then Icc (σ₀ + δ) (σ₀ - δ + 2 * π)
    else Icc 0 (2 * π))) with hR
  have hRc : IsClosed R := isClosed_iUnion_of_finite fun j =>
    ((by split_ifs <;> exact isCompact_Icc : IsCompact (if j = j₀ then Icc (σ₀ + δ)
      (σ₀ - δ + 2 * π) else Icc 0 (2 * π))).image (hα.contMDiff j).continuous).isClosed
  have hR₀ : G₀ i₀ (u₀, 0) ∉ R := by
    rintro hmem'
    obtain ⟨j, s, hs, hse⟩ := mem_iUnion.1 hmem'
    rw [← he₀] at hse
    have hj : j = j₀ := by
      by_contra hne
      exact disjoint_left.1 (hα.disjoint hne) ⟨s, rfl⟩ ⟨σ₀, hse.symm⟩
    subst hj
    rw [if_pos rfl] at hs
    obtain ⟨l, hl⟩ := hα.injective j s σ₀ hse
    rcases le_or_gt l 0 with h0 | h0
    · have : (l : ℝ) * (2 * π) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h0) (by positivity)
      linarith [hs.1]
    · have : 1 * (2 * π) ≤ (l : ℝ) * (2 * π) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h0) (by positivity)
      linarith [hs.2]
  have hcover : ∀ j s, α j s ∈ R ∨ (j = j₀ ∧ ∃ s', |s' - σ₀| ≤ δ ∧ α j s = α j₀ s') := by
    intro j s
    by_cases hj : j = j₀
    · subst hj
      have hm := toIcoMod_mem_Ico Real.two_pi_pos (σ₀ - δ) s
      have hp : α j s = α j (toIcoMod Real.two_pi_pos (σ₀ - δ) s) := by
        rw [toIcoMod, zsmul_eq_mul, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]
        exact ((hα.periodic j).int_mul _ s).symm
      rcases le_total (toIcoMod Real.two_pi_pos (σ₀ - δ) s) (σ₀ + δ) with h | h
      · exact Or.inr ⟨rfl, _, abs_sub_le_iff.2 ⟨by linarith, by linarith [hm.1]⟩, hp⟩
      · exact Or.inl (mem_iUnion.2 ⟨j, _, by rw [if_pos rfl]; exact ⟨h, hm.2.le⟩, hp.symm⟩)
    · have hm := toIcoMod_mem_Ico Real.two_pi_pos 0 s
      have hp : α j s = α j (toIcoMod Real.two_pi_pos 0 s) := by
        rw [toIcoMod, zsmul_eq_mul, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]
        exact ((hα.periodic j).int_mul _ s).symm
      exact Or.inl (mem_iUnion.2 ⟨j, _, by
        rw [if_neg hj]; exact ⟨hm.1, by linarith [hm.2]⟩, hp.symm⟩)
  have hsquare : ∀ᶠ p in 𝓝 (u₀, (0 : ℝ)), G₀ i₀ p ∉ R ∧ |p.1 - u₀| < 1 ∧ |p.2| < 1 ∧
      p.1 ∈ E.target ∧ |σinv p.1 - σ₀| ≤ δ ∧ ContDiffAt ℝ 2 q p.1 := by
    have hfst := continuous_fst.continuousAt (x := (u₀, (0 : ℝ)))
    refine ((hG₀.isBand i₀).contMDiff.continuous.continuousAt.eventually
      (hRc.isOpen_compl.eventually_mem hR₀)).and ((?_ : ∀ᶠ p in 𝓝 (u₀, (0 : ℝ)),
      |p.1 - u₀| < 1).and (((continuous_abs.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const (by simp)).and ((hfst.eventually (E.open_target.eventually_mem hEu)).and
      ((hfst.eventually (p := fun u => |σinv u - σ₀| ≤ δ) ?_).and (hfst.eventually
        ((hq.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).eventually (by simp)))))))
    · exact (continuous_abs.comp (continuous_fst.sub continuous_const)).continuousAt.eventually_lt
        continuousAt_const (by simp)
    · refine (((continuous_abs.continuousAt.comp
        (hσinv.continuousAt.sub continuousAt_const)).eventually_lt continuousAt_const ?_).mono
          fun u hu => le_of_lt hu)
      simp [hσinv₀, hδ]
  obtain ⟨ε, hε, hsq⟩ := Metric.eventually_nhds_iff.1 hsquare
  set ρ := min ε 1 / 2
  have hρ : 0 < ρ := by positivity
  have hin : ∀ u y, |u - u₀| ≤ ρ → |y| ≤ ρ → dist (u, y) (u₀, (0 : ℝ)) < ε := fun u y hu hy => by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    refine (max_le hu hy).trans_lt ?_
    simp only [ρ]
    linarith [min_le_left ε 1]
  refine ⟨e, he₁, q, ρ, ?_, ?_, ?_, hρ, ?_, ?_, ?_, hq₁, ?_, ?_⟩
  · intro i
    have he0 : e * (r / (1 - r)) ≠ 0 :=
      mul_ne_zero (by rcases he₁ with rfl | rfl <;> norm_num) (div_ne_zero hr.ne' hr')
    have hfun : (fun u => e * levelWave r u) = fun u => e * (r / (1 - r)) * Real.sin u := by
      funext u
      simp [levelWave, mul_assoc]
    rw [hfun]
    exact exists_isTwoCrossing_const_mul_sin he0
  · intro i j σ u hu hσ
    have hsin0 : Real.sin u = 0 := by
      rcases mul_eq_zero.1 hu with h | h
      · rcases he₁ with rfl | rfl <;> norm_num at h
      · exact (mul_eq_zero.1 h).resolve_left (div_ne_zero hr.ne' hr')
    refine hz i j σ u hsin0 (hσ.trans ?_)
    show G₀ i (u, 0) = _
    rw [hcore, hsin0]
    simp
  · intro i j σ u hσ hne htr
    refine hne ?_
    show G₀ i (u, 0) = G₀ i₀ (u₀, 0)
    rw [hcore, hcore]
    refine hone i j σ u (hσ.trans (hcore i u)) ?_
    rw [← htr]
    congr 2
    exact funext fun v => (hcore i v).symm
  · simp only [ρ]
    linarith [min_le_right ε 1]
  · intro u hu
    refine ((hsq (hin u 0 (abs_sub_le_iff.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      (by simp [hρ.le]))).2.2.2.2.2).contDiffWithinAt
  · simp [q, hσinv₀, hY₀]
  · exact hpos
  · intro u y hu hy
    obtain ⟨hnR, hu1, hy1, huT, hσu, -⟩ := hsq (hin u y hu hy)
    obtain ⟨-, hG1, -, hY1⟩ := hmem _ hσu
    have hUσ : U (σinv u) = u := by rw [hEinv]; exact E.right_inv huT
    constructor
    · rintro ⟨j, s, hs⟩
      rcases hcover j s with h | ⟨rfl, s', hs', hse⟩
      · exact absurd (hs ▸ h) hnR
      obtain ⟨hsE, hGs, hUs, hYs⟩ := hmem s' hs'
      have hp : ((u, y) : ℝ × ℝ) = Q s' := (hG₀.isBand i₀).eq_of_abs_lt (p := (u, y)) hy1 hYs
        (hs.symm.trans (hse.trans hGs.symm)) (by
          show |u - U s'| < 2 * π
          have h3 := abs_sub_le u u₀ (U s')
          rw [abs_sub_comm u₀] at h3
          linarith [Real.two_le_pi])
      have hsu : σinv u = s' := by
        rw [show u = U s' from congrArg Prod.fst hp, hEinv]
        exact E.left_inv hsE
      show y = Yf (σinv u)
      rw [hsu]
      exact congrArg Prod.snd hp
    · intro hyq
      refine ⟨j₀, σinv u, ?_⟩
      rw [← hG1]
      show G₀ i₀ (U (σinv u), Yf (σinv u)) = G₀ i₀ (u, y)
      rw [hUσ, hyq]
      rfl

end FarFloer.Signs

end
