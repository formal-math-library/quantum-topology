/-
The levels of a rescaled sine along a curve in a band.
-/
import Canon.Lemmas.FloerApplications.Signs.Tangency.Basic

/-!
# Levels of a rescaled sine

The sine is rescaled by the inverse of `1 + f`, with `f` a quadratic polynomial of the sine and
the cosine.  Along a curve in a band the level of a point is the height over the rescaled sine;
it is affine in the coefficients of `f`.  Its derivative vanishes where the curve touches the
graph of that multiple of the rescaled sine.

## Main results

* `FarFloer.Signs.waveLevel`: the level, and `waveLevel_eq_sum`, its dependence on the
  coefficients.
* `FarFloer.Signs.signedArea_graph_eq_zero_iff`: tangency in band coordinates.
* `FarFloer.Signs.exists_isWaveLift`: tangencies are critical points of the level.
-/

noncomputable section

open Set Function Filter FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Topology Real

namespace FarFloer.Signs

/-- The monomials of degree at most two in the cosine and the sine. -/
def waveCoeff (k : Fin 6) (u : ℝ) : ℝ :=
  ![1, Real.cos u, Real.sin u, Real.cos u ^ 2, Real.cos u * Real.sin u, Real.sin u ^ 2] k

/-- The polynomial with the coefficients `a`. -/
def waveFactor (a : Fin 6 → ℝ) (u : ℝ) : ℝ :=
  ∑ k, a k * waveCoeff k u

/-- The rescaled sine. -/
def scaledWave (r : ℝ) (a : Fin 6 → ℝ) (u : ℝ) : ℝ :=
  r * Real.sin u / (1 + waveFactor a u)

/-- The monomials are smooth. -/
theorem contDiff_waveCoeff {n : WithTop ℕ∞} (k : Fin 6) : ContDiff ℝ n (waveCoeff k) := by
  have hc : ContDiff ℝ n Real.cos := Real.contDiff_cos
  have hs : ContDiff ℝ n Real.sin := Real.contDiff_sin
  fin_cases k
  exacts [contDiff_const, hc, hs, hc.pow 2, hc.mul hs, hs.pow 2]

/-- The monomials have period `2π`. -/
theorem waveCoeff_periodic (k : Fin 6) : Periodic (waveCoeff k) (2 * π) := fun u => by
  simp [waveCoeff]

/-- The polynomial has period `2π`. -/
theorem waveFactor_periodic (a : Fin 6 → ℝ) : Periodic (waveFactor a) (2 * π) := fun u => by
  simp only [waveFactor, waveCoeff_periodic _ u]

/-- The rescaled sine has period `2π`. -/
theorem scaledWave_periodic (r : ℝ) (a : Fin 6 → ℝ) : Periodic (scaledWave r a) (2 * π) :=
  fun u => by simp only [scaledWave, waveFactor_periodic a u, Real.sin_add_two_pi]

/-- Without coefficients the polynomial vanishes. -/
theorem waveFactor_zero (u : ℝ) : waveFactor 0 u = 0 := by simp [waveFactor]

/-- The polynomial is smooth in its coefficients and the angle together. -/
theorem contDiff_waveFactor {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : (Fin 6 → ℝ) × ℝ => waveFactor p.1 p.2 := by
  simp only [waveFactor]
  refine ContDiff.sum fun k _ => ?_
  exact ((contDiff_apply ℝ ℝ k).comp contDiff_fst).mul ((contDiff_waveCoeff k).comp contDiff_snd)

/-- Where the polynomial exceeds `-1` the rescaled sine is smooth. -/
theorem contDiff_scaledWave {n : WithTop ℕ∞} (r : ℝ) {a : Fin 6 → ℝ}
    (ha : ∀ u, 0 < 1 + waveFactor a u) : ContDiff ℝ n (scaledWave r a) :=
  (contDiff_const.mul Real.contDiff_sin).div
    (contDiff_const.add (contDiff_waveFactor.comp (contDiff_const.prodMk contDiff_id)))
    fun u => (ha u).ne'

/-- For coefficients with non-negative polynomial the rescaled sine is at most `r`. -/
theorem abs_scaledWave_le {r : ℝ} (hr : 0 ≤ r) {a : Fin 6 → ℝ} (ha : ∀ u, 0 ≤ waveFactor a u)
    (u : ℝ) : |scaledWave r a u| ≤ r := by
  rw [scaledWave, abs_div, abs_mul, abs_of_nonneg hr,
    abs_of_pos (show 0 < 1 + waveFactor a u by linarith [ha u])]
  refine (div_le_self (by positivity) (by linarith [ha u])).trans ?_
  exact mul_le_of_le_one_right hr (Real.abs_sin_le_one u)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}

/-- The multiple of the rescaled sine through a point of the band. -/
def waveLevel (G : ℝ × ℝ → S) (r : ℝ) (a : Fin 6 → ℝ) (x : S) : ℝ :=
  (invFunOn G {q | |q.2| < 1} x).2 / scaledWave r a (invFunOn G {q | |q.2| < 1} x).1

/-- The change of the level with the coefficient `k`. -/
def levelTerm (G : ℝ × ℝ → S) (r : ℝ) (k : Fin 6) (x : S) : ℝ :=
  levelThrough G r x * waveCoeff k (invFunOn G {q | |q.2| < 1} x).1

/-- The level of a point of the band. -/
theorem waveLevel_apply (hG : IsBand G) (r : ℝ) (a : Fin 6 → ℝ) {q : ℝ × ℝ} (hq : |q.2| < 1) :
    waveLevel G r a (G q) = q.2 / scaledWave r a q.1 := by
  have hex : ∃ p ∈ {p : ℝ × ℝ | |p.2| < 1}, G p = G q := ⟨q, hq, rfl⟩
  obtain ⟨h₂, k, hk⟩ := hG.injective _ q (invFunOn_mem hex) hq (invFunOn_eq hex)
  rw [waveLevel, h₂, show (invFunOn G {q | |q.2| < 1} (G q)).1 = q.1 + k * (2 * π) by linarith,
    (scaledWave_periodic r a).int_mul k q.1]

/-- The term of a coefficient at a point of the band. -/
theorem levelTerm_apply (hG : IsBand G) (r : ℝ) (k : Fin 6) {q : ℝ × ℝ} (hq : |q.2| < 1) :
    levelTerm G r k (G q) = q.2 / (r * Real.sin q.1) * waveCoeff k q.1 := by
  have hex : ∃ p ∈ {p : ℝ × ℝ | |p.2| < 1}, G p = G q := ⟨q, hq, rfl⟩
  obtain ⟨-, l, hl⟩ := hG.injective _ q (invFunOn_mem hex) hq (invFunOn_eq hex)
  rw [levelTerm, levelThrough_apply hG hq,
    show (invFunOn G {q | |q.2| < 1} (G q)).1 = q.1 + l * (2 * π) by linarith,
    (waveCoeff_periodic k).int_mul l q.1]

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- **The level is affine in the coefficients.** -/
theorem waveLevel_eq_sum (G : ℝ × ℝ → S) (r : ℝ) (a : Fin 6 → ℝ) (x : S) :
    waveLevel G r a x = levelThrough G r x + ∑ k, a k * levelTerm G r k x := by
  simp only [waveLevel, scaledWave, levelTerm, levelThrough, div_div_eq_mul_div, waveFactor]
  rw [mul_one_add, Finset.mul_sum, add_div, Finset.sum_div]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)

/-- **Tangency with a graph in the coordinates of the band.** -/
theorem signedArea_graph_eq_zero_iff (hG : IsBand G) {α : ℝ → S} {Q : ℝ → ℝ × ℝ} {σ θ : ℝ}
    {g : ℝ → ℝ} {d : ℝ} {v : ℝ × ℝ} (hev : α =ᶠ[𝓝 σ] G ∘ Q) (hQ : HasDerivAt Q v σ)
    (hQσ : Q σ = (θ, g θ)) (hg : HasDerivAt g d θ) (hb : |g θ| < 1) :
    signedArea (curveVelocity α σ) (curveVelocity (fun u => G (u, g u)) θ) = 0 ↔
      v.2 = d * v.1 := by
  rw [hG.curveVelocity_eq hQ hev,
    hG.curveVelocity_eq (γ := fun u => G (u, g u)) (q := fun u => (u, g u))
    ((hasDerivAt_id θ).prodMk hg) EventuallyEq.rfl, hQσ, signedArea_map,
    mul_eq_zero, or_iff_left (signedArea_unit_ne_zero (hG.bandDeriv_injective hb))]
  constructor <;> intro h <;> linarith

/-- A lift of the curve `α` near `σ` to the band, at a point off the core and off the zeros of the
sine, where it is not vertical. -/
structure IsWaveLift (G : ℝ × ℝ → S) (α : ℝ → S) (σ : ℝ) (Q : ℝ → ℝ × ℝ) : Prop where
  /-- The lift is smooth. -/
  contDiffAt : ContDiffAt ℝ 3 Q σ
  /-- It lifts the curve. -/
  eventuallyEq : α =ᶠ[𝓝 σ] G ∘ Q
  /-- It lies in the strip. -/
  abs_lt : |(Q σ).2| < 1
  /-- Off the zeros of the sine. -/
  sin_ne_zero : Real.sin (Q σ).1 ≠ 0
  /-- Off the core. -/
  snd_ne_zero : (Q σ).2 ≠ 0
  /-- Not vertical. -/
  deriv_fst_ne_zero : (deriv Q σ).1 ≠ 0

variable {α : ℝ → S} {σ : ℝ} {Q : ℝ → ℝ × ℝ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A lift stays one nearby. -/
theorem IsWaveLift.eventually (h : IsWaveLift G α σ Q) :
    ∀ᶠ s in 𝓝 σ, IsWaveLift G α s Q := by
  have hc := h.contDiffAt.continuousAt
  have hd : ContinuousAt (deriv Q) σ :=
    (h.contDiffAt.derivWithin (m := 0) (by norm_num)).continuousAt
  filter_upwards [h.contDiffAt.eventually (by simp),
    h.eventuallyEq.eventually_nhds,
    (continuous_abs.continuousAt.comp (continuous_snd.continuousAt.comp hc)).eventually_lt
      continuousAt_const h.abs_lt,
    (Real.continuous_sin.continuousAt.comp (continuous_fst.continuousAt.comp hc)).eventually_ne
      h.sin_ne_zero,
    (continuous_snd.continuousAt.comp hc).eventually_ne h.snd_ne_zero,
    (continuous_fst.continuousAt.comp hd).eventually_ne h.deriv_fst_ne_zero]
    with s h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- Along a lift the level is the height over the rescaled sine. -/
theorem IsWaveLift.waveLevel_eventuallyEq (hG : IsBand G) (h : IsWaveLift G α σ Q) (r : ℝ)
    (a : Fin 6 → ℝ) :
    (fun s => waveLevel G r a (α s)) =ᶠ[𝓝 σ] fun s => (Q s).2 / scaledWave r a (Q s).1 := by
  filter_upwards [h.eventually] with s hs
  rw [hs.eventuallyEq.self_of_nhds, comp_apply, waveLevel_apply hG r a hs.abs_lt]

/-- **The derivative of the level** at a point of the graph of the `t`-fold rescaled sine. -/
theorem IsWaveLift.hasDerivAt_waveLevel (hG : IsBand G) (h : IsWaveLift G α σ Q) {r : ℝ}
    (hr : r ≠ 0) {a : Fin 6 → ℝ} (ha : ∀ u, 0 < 1 + waveFactor a u) {t : ℝ}
    (ht : (Q σ).2 = t * scaledWave r a (Q σ).1) :
    HasDerivAt (fun s => waveLevel G r a (α s))
      (((deriv Q σ).2 - t * deriv (scaledWave r a) (Q σ).1 * (deriv Q σ).1) /
        scaledWave r a (Q σ).1) σ := by
  have hD : scaledWave r a (Q σ).1 ≠ 0 :=
    div_ne_zero (mul_ne_zero hr h.sin_ne_zero) (ha _).ne'
  have hQ := (h.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have h₁ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ hQ
  have h₂ := ((contDiff_scaledWave (n := 1) r ha).differentiable one_ne_zero
    (Q σ).1).hasDerivAt.comp_of_eq σ
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ hQ) rfl
  refine ((h₁.div h₂ hD).congr_of_eventuallyEq
    (h.waveLevel_eventuallyEq hG r a)).congr_deriv ?_
  simp only [comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ht]
  field_simp

/-- **Tangencies are critical points of the level**, at points off the core and off the zeros of
the sine, where the curve is not vertical. -/
theorem exists_isWaveLift (hG : IsBand G) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {a : Fin 6 → ℝ}
    (ha : ∀ u, 0 ≤ waveFactor a u) (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ α)
    (hreg : ∀ s, curveVelocity α s ≠ 0)
    (hcore : ∀ s θ, α s = G (θ, 0) →
      signedArea (curveVelocity α s) (curveVelocity (fun u => G (u, 0)) θ) ≠ 0)
    (hzero : ∀ s θ, Real.sin θ = 0 → α s ≠ G (θ, 0)) {θ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hmeet : α σ = G (θ, t * scaledWave r a θ))
    (harea : signedArea (curveVelocity α σ)
      (curveVelocity (fun u => G (u, t * scaledWave r a u)) θ) = 0) :
    ∃ Q, IsWaveLift G α σ Q ∧ Q σ = (θ, t * scaledWave r a θ) ∧
      waveLevel G r a (α σ) = t ∧ deriv (fun s => waveLevel G r a (α s)) σ = 0 := by
  have ha' : ∀ u, 0 < 1 + waveFactor a u := fun u => by linarith [ha u]
  have hb : |t * scaledWave r a θ| < 1 := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt
      ((abs_scaledWave_le hr.le ha θ).trans_lt hr1)
  have hsin : Real.sin θ ≠ 0 := fun h => hzero σ θ h (by simpa [scaledWave, h] using hmeet)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hcore σ θ (by simpa using hmeet) (by simpa using harea)
  obtain ⟨Q, hQ, hQσ, hev, -⟩ := hG.exists_lift (g := fun _ => 0) (fun _ => rfl) hα
    (q := (θ, t * scaledWave r a θ)) hb hmeet.symm
  have hQd := (hQ.differentiableAt (by simp)).hasDerivAt
  have hgd := ((contDiff_scaledWave (n := 1) r ha').differentiable one_ne_zero
    θ).hasDerivAt.const_mul t
  have hv := (signedArea_graph_eq_zero_iff hG hev hQd hQσ hgd hb).1 harea
  have hD : scaledWave r a θ ≠ 0 := div_ne_zero (mul_ne_zero hr.ne' hsin) (ha' θ).ne'
  have h : IsWaveLift G α σ Q := by
    refine ⟨hQ.of_le (WithTop.coe_le_coe.2 le_top), hev, by rw [hQσ]; exact hb,
      by rw [hQσ]; exact hsin,
      by rw [hQσ]; exact mul_ne_zero ht0 hD, fun h0 => hreg σ ?_⟩
    rw [hG.curveVelocity_eq hQd hev,
      show deriv Q σ = 0 from Prod.ext h0 (by rw [hv, h0, mul_zero]; rfl), map_zero]
  refine ⟨Q, h, hQσ, ?_, ?_⟩
  · rw [hmeet, waveLevel_apply hG r a hb]
    exact mul_div_cancel_right₀ t hD
  · rw [(h.hasDerivAt_waveLevel hG hr.ne' ha' (t := t) (by rw [hQσ])).deriv, hQσ, hv]
    simp

end FarFloer.Signs

end
