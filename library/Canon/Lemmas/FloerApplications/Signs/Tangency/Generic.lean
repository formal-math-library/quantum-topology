/-
For dense coefficients the levels along the curves are Morse with distinct critical values.
-/
import Canon.Lemmas.FloerApplications.Signs.Tangency.GenericParameters
import Canon.Lemmas.FloerApplications.Signs.Tangency.Wave
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Generic rescalings of the sine

Each band has coefficients of its own.  For a dense set of coefficients the levels along the
curves have only non-degenerate critical points off the core and the zeros of the sine, and two
critical points with one level lie in one band over one angle.  A degenerate point is given by
two affine equations in one variable, two points with one level by three in two variables, and
polynomials of degree two separate two angles to first order.

## Main results

* `FarFloer.Signs.IsGenericWave`: the two conditions.
* `FarFloer.Signs.dense_setOf_isGenericWave`: dense coefficients satisfy them.
-/

noncomputable section

open Set Function Filter FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Topology Real

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n m : Type*}

/-- Non-degenerate critical points, and one band and angle for those of one level. -/
structure IsGenericWave (G : n → ℝ × ℝ → S) (r : ℝ) (α : m → ℝ → S) (a : n → Fin 6 → ℝ) :
    Prop where
  /-- The critical points are non-degenerate. -/
  nondegenerate : ∀ i j σ Q, IsWaveLift (G i) (α j) σ Q →
    deriv (fun s => waveLevel (G i) r (a i) (α j s)) σ = 0 →
    deriv (deriv fun s => waveLevel (G i) r (a i) (α j s)) σ ≠ 0
  /-- Critical points of one level lie in one band over one angle. -/
  separated : ∀ i₁ j₁ σ₁ Q₁ i₂ j₂ σ₂ Q₂, IsWaveLift (G i₁) (α j₁) σ₁ Q₁ →
    IsWaveLift (G i₂) (α j₂) σ₂ Q₂ →
    deriv (fun s => waveLevel (G i₁) r (a i₁) (α j₁ s)) σ₁ = 0 →
    deriv (fun s => waveLevel (G i₂) r (a i₂) (α j₂ s)) σ₂ = 0 →
    waveLevel (G i₁) r (a i₁) (α j₁ σ₁) = waveLevel (G i₂) r (a i₂) (α j₂ σ₂) →
    i₁ = i₂ ∧ Real.cos ((Q₁ σ₁).1 - (Q₂ σ₂).1) = 1

/-- The sum of the coefficients of the band `i` with the weights `T`. -/
def coeffSum (i : n) (T : Fin 6 → ℝ) : (n → Fin 6 → ℝ) →L[ℝ] ℝ :=
  ∑ k, T k • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => Fin 6 → ℝ) i)

/-- The value of `coeffSum`. -/
theorem coeffSum_apply (i : n) (T : Fin 6 → ℝ) (a : n → Fin 6 → ℝ) :
    coeffSum i T a = ∑ k, a i k * T k := by
  simp [coeffSum, mul_comm]

variable {G : ℝ × ℝ → S} {α : ℝ → S} {r σ : ℝ} {Q : ℝ → ℝ × ℝ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The points with a lift form an open set. -/
theorem isOpen_setOf_isWaveLift (G : ℝ × ℝ → S) (α : ℝ → S) :
    IsOpen {s | ∃ Q, IsWaveLift G α s Q} :=
  isOpen_iff_eventually.2 fun _ ⟨Q, hQ⟩ => hQ.eventually.mono fun _ h => ⟨Q, h⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The height over the sine is smooth along a lift. -/
theorem IsWaveLift.contDiffAt_quotient (h : IsWaveLift G α σ Q) (hr : r ≠ 0) :
    ContDiffAt ℝ 3 (fun s => (Q s).2 / (r * Real.sin (Q s).1)) σ :=
  (contDiffAt_snd.comp σ h.contDiffAt).div
    (contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.comp σ
      (contDiffAt_fst.comp σ h.contDiffAt))) (mul_ne_zero hr h.sin_ne_zero)

/-- The level of the sine is smooth at a lift. -/
theorem IsWaveLift.contDiffAt_levelThrough (hG : IsBand G) (h : IsWaveLift G α σ Q) (hr : r ≠ 0) :
    ContDiffAt ℝ 3 (fun s => levelThrough G r (α s)) σ :=
  (h.contDiffAt_quotient hr).congr_of_eventuallyEq <| h.eventually.mono fun s hs => by
    dsimp only
    rw [hs.eventuallyEq.self_of_nhds, comp_apply, levelThrough_apply hG hs.abs_lt]

/-- The terms of the coefficients are smooth at a lift. -/
theorem IsWaveLift.contDiffAt_levelTerm (hG : IsBand G) (h : IsWaveLift G α σ Q) (hr : r ≠ 0)
    (k : Fin 6) : ContDiffAt ℝ 3 (fun s => levelTerm G r k (α s)) σ :=
  ((h.contDiffAt_quotient hr).mul ((contDiff_waveCoeff k).contDiffAt.comp σ
    (contDiffAt_fst.comp σ h.contDiffAt))).congr_of_eventuallyEq <| h.eventually.mono fun s hs => by
    dsimp only
    rw [hs.eventuallyEq.self_of_nhds, comp_apply, levelTerm_apply hG r k hs.abs_lt]
    rfl

/-- A combination of the terms is the height over the sine times the polynomial. -/
theorem IsWaveLift.sum_levelTerm (hG : IsBand G) (h : IsWaveLift G α σ Q) (r : ℝ)
    (c : Fin 6 → ℝ) :
    ∑ k, c k * levelTerm G r k (α σ) =
      (Q σ).2 / (r * Real.sin (Q σ).1) * waveFactor c (Q σ).1 := by
  rw [h.eventuallyEq.self_of_nhds, comp_apply, waveFactor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [levelTerm_apply hG r k h.abs_lt]
  ring

/-- The first derivative of a combination of the terms. -/
theorem IsWaveLift.sum_deriv_levelTerm (hG : IsBand G) (h : IsWaveLift G α σ Q) (hr : r ≠ 0)
    (c : Fin 6 → ℝ) {f : ℝ → ℝ} {d : ℝ} (hf : waveFactor c = f)
    (hd : HasDerivAt f d (Q σ).1) :
    ∑ k, c k * deriv (fun s => levelTerm G r k (α s)) σ =
      deriv (fun s => (Q s).2 / (r * Real.sin (Q s).1)) σ * f (Q σ).1 +
        (Q σ).2 / (r * Real.sin (Q σ).1) * (d * (deriv Q σ).1) := by
  subst hf
  have h₁ : HasDerivAt (fun s => ∑ k, c k * levelTerm G r k (α s))
      (∑ k, c k * deriv (fun s => levelTerm G r k (α s)) σ) σ :=
    HasDerivAt.fun_sum fun k _ =>
      (((h.contDiffAt_levelTerm hG hr k).differentiableAt (by norm_num)).hasDerivAt).const_mul _
  have h₂ := ((h.contDiffAt_quotient hr).differentiableAt (by norm_num)).hasDerivAt.mul
    (hd.comp_of_eq σ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ
      (h.contDiffAt.differentiableAt (by norm_num)).hasDerivAt) rfl)
  exact h₁.unique (h₂.congr_of_eventuallyEq
    (h.eventually.mono fun s hs => hs.sum_levelTerm hG r c))

/-- The second derivative of a combination whose polynomial vanishes to first order. -/
theorem IsWaveLift.sum_deriv_deriv_levelTerm (hG : IsBand G) (h : IsWaveLift G α σ Q)
    (hr : r ≠ 0) (c : Fin 6 → ℝ) {f f' : ℝ → ℝ} {d : ℝ} (hf : waveFactor c = f)
    (hd : ∀ u, HasDerivAt f (f' u) u) (hd' : HasDerivAt f' d (Q σ).1) (h0 : f (Q σ).1 = 0)
    (h0' : f' (Q σ).1 = 0) :
    ∑ k, c k * deriv (deriv fun s => levelTerm G r k (α s)) σ =
      (Q σ).2 / (r * Real.sin (Q σ).1) * (d * (deriv Q σ).1 * (deriv Q σ).1) := by
  set p : ℝ → ℝ := fun s => (Q s).2 / (r * Real.sin (Q s).1) with hp
  have hp2 : HasDerivAt (deriv p) (deriv (deriv p) σ) σ :=
    (((h.contDiffAt_quotient hr).derivWithin (m := 2) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt
  have hQ := (h.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have hQ2 : HasDerivAt (fun s => (deriv Q s).1) (deriv (deriv Q) σ).1 σ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ
      ((h.contDiffAt.derivWithin (m := 2) (by norm_num)).differentiableAt
        (by norm_num)).hasDerivAt
  have hu := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ hQ
  have h₂ := (hp2.mul ((hd (Q σ).1).comp_of_eq σ hu rfl)).add
    (((h.contDiffAt_quotient hr).differentiableAt (by norm_num)).hasDerivAt.mul
      ((hd'.comp_of_eq σ hu rfl).mul hQ2))
  have h₁ : HasDerivAt (fun s => ∑ k, c k * deriv (fun s => levelTerm G r k (α s)) s)
      (∑ k, c k * deriv (deriv fun s => levelTerm G r k (α s)) σ) σ :=
    HasDerivAt.fun_sum fun k _ =>
      ((((h.contDiffAt_levelTerm hG hr k).derivWithin (m := 2) (by norm_num)).differentiableAt
        (by norm_num)).hasDerivAt).const_mul _
  refine (h₁.unique (h₂.congr_of_eventuallyEq (h.eventually.mono fun s hs =>
    hs.sum_deriv_levelTerm hG hr c hf (hd _)))).trans ?_
  simp [h0, h0']

/-- **The first two derivatives of the terms are free.** -/
theorem IsWaveLift.surjective_derivs [DecidableEq n] (hG : IsBand G) (h : IsWaveLift G α σ Q)
    (hr : r ≠ 0) (i : n) :
    Surjective ((coeffSum i fun k => deriv (fun s => levelTerm G r k (α s)) σ).prod
      (coeffSum i fun k => deriv (deriv fun s => levelTerm G r k (α s)) σ)) := by
  set u₀ := (Q σ).1
  set p := (Q σ).2 / (r * Real.sin (Q σ).1) with hp
  have hp0 : p ≠ 0 := div_ne_zero h.snd_ne_zero (mul_ne_zero hr h.sin_ne_zero)
  set L := (coeffSum i fun k => deriv (fun s => levelTerm G r k (α s)) σ).prod
    (coeffSum i fun k => deriv (deriv fun s => levelTerm G r k (α s)) σ)
  have happ : ∀ c, L (Pi.single i c) =
      (∑ k, c k * deriv (fun s => levelTerm G r k (α s)) σ,
        ∑ k, c k * deriv (deriv fun s => levelTerm G r k (α s)) σ) := fun c => by
    simp [L, coeffSum_apply]
  set A : Fin 6 → ℝ := ![0, -Real.sin u₀, Real.cos u₀, 0, 0, 0]
  set B : Fin 6 → ℝ := ![1, -Real.cos u₀, -Real.sin u₀, 0, 0, 0]
  have hA : waveFactor A = fun u => Real.sin (u - u₀) := funext fun u => by
    simp [waveFactor, Fin.sum_univ_six, waveCoeff, A, Real.sin_sub]
    ring
  have hB : waveFactor B = fun u => 1 - Real.cos (u - u₀) := funext fun u => by
    simp [waveFactor, Fin.sum_univ_six, waveCoeff, B, Real.cos_sub]
    ring
  have hdA : HasDerivAt (fun u => Real.sin (u - u₀)) 1 u₀ := by
    simpa using ((hasDerivAt_id u₀).sub_const u₀).sin
  have hdB : ∀ u, HasDerivAt (fun u => 1 - Real.cos (u - u₀)) (Real.sin (u - u₀)) u := fun u => by
    simpa using (((hasDerivAt_id u).sub_const u₀).cos.const_sub 1)
  have eA : (L (Pi.single i A)).1 = p * (deriv Q σ).1 := by
    rw [happ]
    simpa [u₀, hp] using h.sum_deriv_levelTerm hG hr A hA hdA
  have eB₁ : (L (Pi.single i B)).1 = 0 := by
    rw [happ]
    simpa [u₀] using h.sum_deriv_levelTerm hG hr B hB (hdB _)
  have eB₂ : (L (Pi.single i B)).2 = p * ((deriv Q σ).1 * (deriv Q σ).1) := by
    rw [happ]
    simpa [u₀, hp] using
      h.sum_deriv_deriv_levelTerm hG hr B hB hdB hdA (by simp [u₀]) (by simp [u₀])
  have h₁ := mul_ne_zero hp0 h.deriv_fst_ne_zero
  have h₂ := mul_ne_zero hp0 (mul_ne_zero h.deriv_fst_ne_zero h.deriv_fst_ne_zero)
  rintro ⟨x, y⟩
  set c := x / (p * (deriv Q σ).1) with hc
  refine ⟨c • (Pi.single i A : n → Fin 6 → ℝ) +
    ((y - c * (L (Pi.single i A)).2) / (p * ((deriv Q σ).1 * (deriv Q σ).1))) •
      (Pi.single i B : n → Fin 6 → ℝ), ?_⟩
  rw [map_add, map_smul, map_smul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, eA, eB₁, mul_zero, add_zero, hc]
    rw [div_mul_cancel₀ _ h₁]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, eB₂]
    rw [div_mul_cancel₀ _ h₂]
    ring

/-- **Two angles are separated.**  The first derivatives of the terms at two points and the
difference of their values are free unless the points lie in one band over one angle. -/
theorem surjective_separated [DecidableEq n] {G : n → ℝ × ℝ → S} {i₁ i₂ : n} {α₁ α₂ : ℝ → S}
    {σ₁ σ₂ : ℝ} {Q₁ Q₂ : ℝ → ℝ × ℝ} (hG₁ : IsBand (G i₁)) (hG₂ : IsBand (G i₂))
    (h₁ : IsWaveLift (G i₁) α₁ σ₁ Q₁) (h₂ : IsWaveLift (G i₂) α₂ σ₂ Q₂) (hr : r ≠ 0)
    (hne : i₁ ≠ i₂ ∨ Real.cos ((Q₁ σ₁).1 - (Q₂ σ₂).1) ≠ 1) :
    Surjective ((coeffSum i₁ fun k => deriv (fun s => levelTerm (G i₁) r k (α₁ s)) σ₁).prod
      ((coeffSum i₂ fun k => deriv (fun s => levelTerm (G i₂) r k (α₂ s)) σ₂).prod
        ((coeffSum i₁ fun k => levelTerm (G i₁) r k (α₁ σ₁)) -
          coeffSum i₂ fun k => levelTerm (G i₂) r k (α₂ σ₂)))) := by
  set u₁ := (Q₁ σ₁).1
  set u₂ := (Q₂ σ₂).1
  set p₁ := (Q₁ σ₁).2 / (r * Real.sin (Q₁ σ₁).1)
  set p₂ := (Q₂ σ₂).2 / (r * Real.sin (Q₂ σ₂).1)
  set L := (coeffSum i₁ fun k => deriv (fun s => levelTerm (G i₁) r k (α₁ s)) σ₁).prod
    ((coeffSum i₂ fun k => deriv (fun s => levelTerm (G i₂) r k (α₂ s)) σ₂).prod
      ((coeffSum i₁ fun k => levelTerm (G i₁) r k (α₁ σ₁)) -
        coeffSum i₂ fun k => levelTerm (G i₂) r k (α₂ σ₂)))
  have hp₁ : p₁ ≠ 0 := div_ne_zero h₁.snd_ne_zero (mul_ne_zero hr h₁.sin_ne_zero)
  have hp₂ : p₂ ≠ 0 := div_ne_zero h₂.snd_ne_zero (mul_ne_zero hr h₂.sin_ne_zero)
  have happ : ∀ a, L a = (∑ k, a i₁ k * deriv (fun s => levelTerm (G i₁) r k (α₁ s)) σ₁,
      ∑ k, a i₂ k * deriv (fun s => levelTerm (G i₂) r k (α₂ s)) σ₂,
      (∑ k, a i₁ k * levelTerm (G i₁) r k (α₁ σ₁)) -
        ∑ k, a i₂ k * levelTerm (G i₂) r k (α₂ σ₂)) := fun a => by
    simp [L, coeffSum_apply]
  suffices h : ∃ A₁ A₂ A₃ : n → Fin 6 → ℝ, ∃ e₁ e₂ e₃ w w' : ℝ, e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ e₃ ≠ 0 ∧
      L A₁ = (e₁, 0, 0) ∧ L A₂ = (0, e₂, 0) ∧ L A₃ = (w, w', e₃) by
    obtain ⟨A₁, A₂, A₃, e₁, e₂, e₃, w, w', he₁, he₂, he₃, a₁, a₂, a₃⟩ := h
    rintro ⟨x, y, z⟩
    refine ⟨((x - z / e₃ * w) / e₁) • A₁ + ((y - z / e₃ * w') / e₂) • A₂ + (z / e₃) • A₃, ?_⟩
    simp only [map_add, map_smul, a₁, a₂, a₃, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      mul_zero, add_zero, zero_add, div_mul_cancel₀ _ he₁, div_mul_cancel₀ _ he₂,
      div_mul_cancel₀ _ he₃, sub_add_cancel]
  have hsin : ∀ u v : ℝ, waveFactor ![0, -Real.sin v, Real.cos v, 0, 0, 0] u =
      Real.sin (u - v) := fun u v => by
    simp [waveFactor, Fin.sum_univ_six, waveCoeff, Real.sin_sub]
    ring
  have hdsin : ∀ v : ℝ, HasDerivAt (fun u => Real.sin (u - v)) 1 v := fun v => by
    simpa using ((hasDerivAt_id v).sub_const v).sin
  by_cases hi : i₁ = i₂
  · subst hi
    have hD : 1 - Real.cos (u₁ - u₂) ≠ 0 :=
      sub_ne_zero.2 (Ne.symm (hne.resolve_left (not_not.2 rfl)))
    set F : ℝ → ℝ → Fin 6 → ℝ := fun v w => ![0, -Real.sin v, Real.cos v,
      Real.sin v * Real.cos w, Real.sin v * Real.sin w - Real.cos v * Real.cos w,
      -(Real.cos v * Real.sin w)]
    have hF : ∀ v w, waveFactor (F v w) =
        fun u => Real.sin (u - v) * (1 - Real.cos (u - w)) := fun v w => funext fun u => by
      simp [waveFactor, Fin.sum_univ_six, waveCoeff, F, Real.sin_sub, Real.cos_sub]
      ring
    have hdF : ∀ v w, HasDerivAt (fun u => Real.sin (u - v) * (1 - Real.cos (u - w)))
        (1 - Real.cos (v - w)) v := fun v w => by
      simpa using (hdsin v).fun_mul (((hasDerivAt_id v).sub_const w).cos.const_sub 1)
    have hdF' : ∀ v w, HasDerivAt (fun u => Real.sin (u - v) * (1 - Real.cos (u - w))) 0 w :=
      fun v w => by
      simpa using ((hasDerivAt_id w).sub_const v).sin.fun_mul
        (((hasDerivAt_id w).sub_const w).cos.const_sub 1)
    set B : Fin 6 → ℝ := ![1, -Real.cos u₂, -Real.sin u₂, 0, 0, 0]
    have hB : waveFactor B = fun u => 1 - Real.cos (u - u₂) := funext fun u => by
      simp [waveFactor, Fin.sum_univ_six, waveCoeff, B, Real.cos_sub]
      ring
    refine ⟨Pi.single i₁ (F u₁ u₂), Pi.single i₁ (F u₂ u₁), Pi.single i₁ B,
      p₁ * ((1 - Real.cos (u₁ - u₂)) * (deriv Q₁ σ₁).1),
      p₂ * ((1 - Real.cos (u₁ - u₂)) * (deriv Q₂ σ₂).1), p₁ * (1 - Real.cos (u₁ - u₂)),
      _, _, mul_ne_zero hp₁ (mul_ne_zero hD h₁.deriv_fst_ne_zero),
      mul_ne_zero hp₂ (mul_ne_zero hD h₂.deriv_fst_ne_zero), mul_ne_zero hp₁ hD, ?_, ?_,
      (happ _).trans (Prod.ext rfl (Prod.ext rfl ?_))⟩
    · rw [happ]
      simp only [Pi.single_eq_same, h₁.sum_levelTerm hG₁, h₂.sum_levelTerm hG₂,
        h₁.sum_deriv_levelTerm hG₁ hr _ (hF u₁ u₂) (hdF u₁ u₂),
        h₂.sum_deriv_levelTerm hG₂ hr _ (hF u₁ u₂) (hdF' u₁ u₂), hF]
      simp [u₁, u₂, p₁]
    · rw [happ]
      simp only [Pi.single_eq_same, h₁.sum_levelTerm hG₁, h₂.sum_levelTerm hG₂,
        h₁.sum_deriv_levelTerm hG₁ hr _ (hF u₂ u₁) (hdF' u₂ u₁),
        h₂.sum_deriv_levelTerm hG₂ hr _ (hF u₂ u₁) (hdF u₂ u₁), hF]
      simp [u₁, u₂, p₂, ← Real.cos_neg ((Q₂ σ₂).1 - (Q₁ σ₁).1)]
    · simp only [Pi.single_eq_same, h₁.sum_levelTerm hG₁, h₂.sum_levelTerm hG₂, hB]
      simp [u₁, u₂, p₁]
  · set one : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
    have hone : waveFactor one = fun _ => 1 := funext fun u => by
      simp [waveFactor, Fin.sum_univ_six, waveCoeff, one]
    refine ⟨Pi.single i₁ ![0, -Real.sin u₁, Real.cos u₁, 0, 0, 0],
      Pi.single i₂ ![0, -Real.sin u₂, Real.cos u₂, 0, 0, 0], Pi.single i₁ one,
      p₁ * (deriv Q₁ σ₁).1, p₂ * (deriv Q₂ σ₂).1, p₁,
      _, _, mul_ne_zero hp₁ h₁.deriv_fst_ne_zero, mul_ne_zero hp₂ h₂.deriv_fst_ne_zero, hp₁, ?_,
      ?_, (happ _).trans (Prod.ext rfl (Prod.ext rfl ?_))⟩
    · rw [happ]
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hi), h₁.sum_levelTerm hG₁,
        h₁.sum_deriv_levelTerm hG₁ hr _ (funext fun u => hsin u u₁) (hdsin u₁), hsin]
      simp [u₁, p₁]
    · rw [happ]
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hi, h₂.sum_levelTerm hG₂,
        h₂.sum_deriv_levelTerm hG₂ hr _ (funext fun u => hsin u u₂) (hdsin u₂), hsin]
      simp [u₂, p₂]
    · simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hi), h₁.sum_levelTerm hG₁, hone]
      simp [p₁]

/-- Smooth weights give a smooth family of sums. -/
theorem contDiffOn_coeffSum [Fintype n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : n) {T : E → Fin 6 → ℝ} {U : Set E} (h : ∀ k, ContDiffOn ℝ 1 (fun x => T x k) U) :
    ContDiffOn ℝ 1 (fun x => coeffSum i (T x)) U :=
  ContDiffOn.sum fun k _ => (h k).smul contDiffOn_const

/-- A pair of smooth families of linear maps is a smooth family. -/
theorem contDiffOn_clm_prod {E P C C' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup C'] [NormedSpace ℝ C'] {f : E → P →L[ℝ] C} {g : E → P →L[ℝ] C'}
    {U : Set E} (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U) :
    ContDiffOn ℝ 1 (fun x => (f x).prod (g x)) U :=
  (((contDiffOn_const (c := ContinuousLinearMap.inl ℝ C C')).clm_comp hf).add
    ((contDiffOn_const (c := ContinuousLinearMap.inr ℝ C C')).clm_comp hg)).congr fun x _ => by
      ext v <;> simp

/-- **Dense coefficients are generic.** -/
theorem dense_setOf_isGenericWave [Fintype n] [Countable m] {G : n → ℝ × ℝ → S}
    (hG : ∀ i, IsBand (G i)) (hr : r ≠ 0) (α : m → ℝ → S) :
    Dense {a : n → Fin 6 → ℝ | IsGenericWave G r α a} := by
  classical
  rcases isEmpty_or_nonempty n with h | h
  · rw [show {a | IsGenericWave G r α a} = univ from eq_univ_of_forall fun a =>
      ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩]
    exact dense_univ
  have hne : Nontrivial (n → Fin 6 → ℝ) := inferInstance
  let φ : n → m → Fin 6 → ℝ → ℝ := fun i j k s => levelTerm (G i) r k (α j s)
  let ψ : n → m → ℝ → ℝ := fun i j s => levelThrough (G i) r (α j s)
  let U : n → m → Set ℝ := fun i j => {s | ∃ Q, IsWaveLift (G i) (α j) s Q}
  have hU : ∀ i j, IsOpen (U i j) := fun i j => isOpen_setOf_isWaveLift _ _
  have hφ : ∀ i j k, ContDiffOn ℝ 3 (φ i j k) (U i j) := fun i j k s ⟨Q, hQ⟩ =>
    (hQ.contDiffAt_levelTerm (hG i) hr k).contDiffWithinAt
  have hψ : ∀ i j, ContDiffOn ℝ 3 (ψ i j) (U i j) := fun i j s ⟨Q, hQ⟩ =>
    (hQ.contDiffAt_levelThrough (hG i) hr).contDiffWithinAt
  have h1 : ∀ {f : ℝ → ℝ} {V : Set ℝ}, IsOpen V → ContDiffOn ℝ 3 f V →
      ContDiffOn ℝ 1 f V ∧ ContDiffOn ℝ 1 (deriv f) V ∧ ContDiffOn ℝ 1 (deriv (deriv f)) V :=
    fun hV hf => ⟨hf.of_le (by norm_num), hf.deriv_of_isOpen hV (by norm_num),
      (hf.deriv_of_isOpen (m := 2) hV (by norm_num)).deriv_of_isOpen hV (by norm_num)⟩
  -- the derivatives of the level, affine in the coefficients
  have hlev : ∀ (a : n → Fin 6 → ℝ) i j σ, σ ∈ U i j →
      deriv (fun s => waveLevel (G i) r (a i) (α j s)) σ =
        deriv (ψ i j) σ + coeffSum i (fun k => deriv (φ i j k) σ) a ∧
      deriv (deriv fun s => waveLevel (G i) r (a i) (α j s)) σ =
        deriv (deriv (ψ i j)) σ + coeffSum i (fun k => deriv (deriv (φ i j k)) σ) a := by
    intro a i j σ hσ
    have hd : ∀ s ∈ U i j, HasDerivAt (fun s => waveLevel (G i) r (a i) (α j s))
        (deriv (ψ i j) s + ∑ k, a i k * deriv (φ i j k) s) s := fun s hs => by
      simp only [waveLevel_eq_sum]
      exact (((hψ i j).contDiffAt ((hU i j).mem_nhds hs)).differentiableAt
        (by norm_num)).hasDerivAt.add (HasDerivAt.fun_sum fun k _ =>
          ((((hφ i j k).contDiffAt ((hU i j).mem_nhds hs)).differentiableAt
            (by norm_num)).hasDerivAt).const_mul _)
    have hσ' := (hU i j).mem_nhds hσ
    refine ⟨by rw [(hd σ hσ).deriv, coeffSum_apply], ?_⟩
    rw [coeffSum_apply]
    refine ((((h1 (hU i j) (hψ i j)).2.1.contDiffAt hσ').differentiableAt
      one_ne_zero).hasDerivAt.add (HasDerivAt.fun_sum fun k _ =>
        ((((h1 (hU i j) (hφ i j k)).2.1.contDiffAt hσ').differentiableAt
          one_ne_zero).hasDerivAt).const_mul (a i k))).congr_of_eventuallyEq ?_ |>.deriv
    filter_upwards [hσ'] with s hs
    exact (hd s hs).deriv
  -- a degenerate critical point
  let B₁ : n × m → Set (n → Fin 6 → ℝ) := fun p => {a | ∃ σ ∈ U p.1 p.2,
    (coeffSum p.1 fun k => deriv (φ p.1 p.2 k) σ).prod
      (coeffSum p.1 fun k => deriv (deriv (φ p.1 p.2 k)) σ) a =
        (-deriv (ψ p.1 p.2) σ, -deriv (deriv (ψ p.1 p.2)) σ)}
  -- two critical points with one level
  let V : (n × m) × (n × m) → Set (ℝ × ℝ) := fun p => {w | ∃ Q₁ Q₂,
    IsWaveLift (G p.1.1) (α p.1.2) w.1 Q₁ ∧ IsWaveLift (G p.2.1) (α p.2.2) w.2 Q₂ ∧
      (p.1.1 ≠ p.2.1 ∨ Real.cos ((Q₁ w.1).1 - (Q₂ w.2).1) ≠ 1)}
  let B₂ : (n × m) × (n × m) → Set (n → Fin 6 → ℝ) := fun p => {a | ∃ w ∈ V p,
    (coeffSum p.1.1 fun k => deriv (φ p.1.1 p.1.2 k) w.1).prod
      ((coeffSum p.2.1 fun k => deriv (φ p.2.1 p.2.2 k) w.2).prod
        ((coeffSum p.1.1 fun k => φ p.1.1 p.1.2 k w.1) -
          coeffSum p.2.1 fun k => φ p.2.1 p.2.2 k w.2)) a =
      (-deriv (ψ p.1.1 p.1.2) w.1, -deriv (ψ p.2.1 p.2.2) w.2,
        ψ p.2.1 p.2.2 w.2 - ψ p.1.1 p.1.2 w.1)}
  have hV : ∀ p, IsOpen (V p) := fun p => isOpen_iff_eventually.2 fun w ⟨Q₁, Q₂, h₁, h₂, hne⟩ => by
    have hev : ∀ᶠ z : ℝ × ℝ in 𝓝 w,
        p.1.1 ≠ p.2.1 ∨ Real.cos ((Q₁ z.1).1 - (Q₂ z.2).1) ≠ 1 := by
      rcases hne with hne | hne
      · exact Eventually.of_forall fun _ => Or.inl hne
      · have hcts : ContinuousAt (fun z : ℝ × ℝ => Real.cos ((Q₁ z.1).1 - (Q₂ z.2).1)) w :=
          Real.continuous_cos.continuousAt.comp
          (((continuous_fst.continuousAt.comp h₁.contDiffAt.continuousAt).comp
            continuousAt_fst).sub
            ((continuous_fst.continuousAt.comp h₂.contDiffAt.continuousAt).comp continuousAt_snd))
        exact (hcts.eventually_ne hne).mono fun _ => Or.inr
    filter_upwards [continuousAt_fst.eventually h₁.eventually,
      continuousAt_snd.eventually h₂.eventually, hev] with z e₁ e₂ e₃
    exact ⟨Q₁, Q₂, e₁, e₂, e₃⟩
  have hB₁ : ∀ p, dimH (B₁ p) ≤ _ := fun p =>
    dimH_setOf_exists_apply_eq_le (hU p.1 p.2)
      (L := fun σ => (coeffSum p.1 fun k => deriv (φ p.1 p.2 k) σ).prod
        (coeffSum p.1 fun k => deriv (deriv (φ p.1 p.2 k)) σ))
      (contDiffOn_clm_prod (contDiffOn_coeffSum p.1 fun k => (h1 (hU p.1 p.2) (hφ _ _ k)).2.1)
        (contDiffOn_coeffSum p.1 fun k => (h1 (hU p.1 p.2) (hφ _ _ k)).2.2))
      (b := fun σ => (-deriv (ψ p.1 p.2) σ, -deriv (deriv (ψ p.1 p.2)) σ))
      ((h1 (hU p.1 p.2) (hψ _ _)).2.1.neg.prodMk (h1 (hU p.1 p.2) (hψ _ _)).2.2.neg)
      (fun σ ⟨Q, hQ⟩ => hQ.surjective_derivs (hG _) hr _) (by simp)
  have hB₂ : ∀ p, dimH (B₂ p) ≤ _ := fun p => by
    have m₁ : MapsTo Prod.fst (V p) (U p.1.1 p.1.2) := fun w ⟨Q, _, h, _⟩ => ⟨Q, h⟩
    have m₂ : MapsTo Prod.snd (V p) (U p.2.1 p.2.2) := fun w ⟨_, Q, _, h, _⟩ => ⟨Q, h⟩
    have c₁ := h1 (hU p.1.1 p.1.2) (hψ p.1.1 p.1.2)
    have c₂ := h1 (hU p.2.1 p.2.2) (hψ p.2.1 p.2.2)
    refine dimH_setOf_exists_apply_eq_le (hV p) ?_
      (b := fun w : ℝ × ℝ => (-deriv (ψ p.1.1 p.1.2) w.1, -deriv (ψ p.2.1 p.2.2) w.2,
        ψ p.2.1 p.2.2 w.2 - ψ p.1.1 p.1.2 w.1))
      (((c₁.2.1.comp contDiffOn_fst m₁).neg).prodMk (((c₂.2.1.comp contDiffOn_snd m₂).neg).prodMk
        ((c₂.1.comp contDiffOn_snd m₂).sub (c₁.1.comp contDiffOn_fst m₁))))
      (fun w ⟨Q₁, Q₂, e₁, e₂, e₃⟩ => surjective_separated (hG _) (hG _) e₁ e₂ hr e₃) (by simp)
    exact contDiffOn_clm_prod
      (contDiffOn_coeffSum (n := n) _ fun k =>
        (h1 (hU _ _) (hφ p.1.1 p.1.2 k)).2.1.comp contDiffOn_fst m₁)
      (contDiffOn_clm_prod
        (contDiffOn_coeffSum (n := n) _ fun k =>
          (h1 (hU _ _) (hφ p.2.1 p.2.2 k)).2.1.comp contDiffOn_snd m₂)
        ((contDiffOn_coeffSum (n := n) _ fun k =>
          (h1 (hU _ _) (hφ p.1.1 p.1.2 k)).1.comp contDiffOn_fst m₁).sub
        (contDiffOn_coeffSum (n := n) _ fun k =>
          (h1 (hU _ _) (hφ p.2.1 p.2.2 k)).1.comp contDiffOn_snd m₂)))
  refine (dense_iInter_compl (B := Sum.elim B₁ B₂) (Sum.forall.2 ⟨hB₁, hB₂⟩)).mono fun a ha => ?_
  simp only [mem_iInter, mem_compl_iff] at ha
  refine ⟨fun i j σ Q hQ h0 h2 => ha (Sum.inl (i, j)) ⟨σ, ⟨Q, hQ⟩, ?_⟩,
    fun i₁ j₁ σ₁ Q₁ i₂ j₂ σ₂ Q₂ hQ₁ hQ₂ d₁ d₂ he => ?_⟩
  · have e := hlev a i j σ ⟨Q, hQ⟩
    rw [h0] at e
    rw [h2] at e
    rw [ContinuousLinearMap.prod_apply]
    exact Prod.ext (by linarith [e.1]) (by linarith [e.2])
  · by_contra hc
    refine ha (Sum.inr ((i₁, j₁), (i₂, j₂)))
      ⟨(σ₁, σ₂), ⟨Q₁, Q₂, hQ₁, hQ₂, not_and_or.1 hc⟩, ?_⟩
    have e₁ := (hlev a i₁ j₁ σ₁ ⟨Q₁, hQ₁⟩).1
    have e₂ := (hlev a i₂ j₂ σ₂ ⟨Q₂, hQ₂⟩).1
    rw [d₁] at e₁
    rw [d₂] at e₂
    simp only [waveLevel_eq_sum] at he
    simp only [ContinuousLinearMap.prod_apply, sub_apply]
    refine Prod.ext (by linarith) (Prod.ext (by linarith) ?_)
    simp only [coeffSum_apply, φ, ψ]
    linarith

end FarFloer.Signs

end
