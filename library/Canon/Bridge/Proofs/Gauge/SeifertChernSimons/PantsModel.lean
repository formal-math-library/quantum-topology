import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.Axis
import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.Density
import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.PantsIntegral

/-!
# Twisting a flat connection on a pair of pants along the fibre

A flat connection `a` on the pair of pants is lifted to pants times line and transformed by
`U exp(π k φ J) Uᴴ`, `φ` the third coordinate and the axis `U J Uᴴ` varying along a path.  The
result is periodic of period one for an integer `k`, flat, abelian where `U` is constant and `a`
lies along `U J Uᴴ`, and its density is the curl of `π k tr (U J Uᴴ a)` up to a derivative along
`φ` of a periodic function.

## Main results

* `Gauge.pantsModel_add_single`, `Gauge.curvature_pantsModel`, `Gauge.pantsModel_of_abelian`.
* `Gauge.chernSimonsDensity_pantsModel`, `Gauge.setIntegral_pantsModel`.
-/

noncomputable section

open Matrix Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Gauge

/-- The gauge that turns `k` half turns about the axis `U J Uᴴ` along the third coordinate. -/
def axisTwist (k : ℤ) (γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (σ : ℂ → ℝ) (t : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  γ (σ (planeProj t)) * diagonalRotation (Real.pi * k * t 2) * (γ (σ (planeProj t)))ᴴ

/-- A form on the plane as a form on space. -/
def planarLift (a : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (t v : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  a (planeProj t) (planeProj v)

/-- The twisted connection. -/
def pantsModel (k : ℤ) (γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (σ : ℂ → ℝ)
    (a : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
  Canon.gaugeTransformed (axisTwist k γ σ) (planarLift a)

/-- The component of the connection along the axis, times `π k`. -/
def axisComponent (k : ℤ) (γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (σ : ℂ → ℝ)
    (a : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z w : ℂ) : ℝ :=
  Real.pi * k * (Matrix.trace (γ (σ z) * suAxis * (γ (σ z))ᴴ * a z w)).re

variable {k : ℤ} {γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {σ : ℂ → ℝ}
  {a : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

theorem hasFDerivAt_twistAngle (k : ℤ) (t : Fin 3 → ℝ) :
    HasFDerivAt (fun z : Fin 3 → ℝ => Real.pi * k * z 2)
      ((Real.pi * k : ℝ) • (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ)) t :=
  (hasFDerivAt_apply 2 t).const_mul _

theorem planeProj_single_two : planeProj (Pi.single 2 (1 : ℝ)) = 0 := by simp [planeProj]

theorem planeProj_single_zero : planeProj (Pi.single 0 (1 : ℝ)) = 1 := by simp [planeProj]

theorem planeProj_single_one : planeProj (Pi.single 1 (1 : ℝ)) = Complex.I := by simp [planeProj]

theorem contDiff_axisTwist (hγ : ∀ i j, ContDiff ℝ ∞ fun s => γ s i j) (hσ : ContDiff ℝ ∞ σ)
    (i j : Fin 2) : ContDiff ℝ ∞ fun t => axisTwist k γ σ t i j := by
  have hu : ∀ i j, ContDiff ℝ ∞ fun t => γ (σ (planeProj t)) i j := fun i j =>
    (hγ i j).comp (hσ.comp planeProj.contDiff)
  have hD : ∀ i j, ContDiff ℝ ∞ fun t : Fin 3 → ℝ => diagonalRotation (Real.pi * k * t 2) i j := by
    intro i j
    have hφ : ContDiff ℝ ∞ fun t : Fin 3 → ℝ => Real.pi * k * t 2 :=
      contDiff_const.mul (contDiff_apply ℝ ℝ 2)
    have hc := Complex.ofRealCLM.contDiff.comp hφ.cos
    have hs := (Complex.ofRealCLM.contDiff.comp hφ.sin).mul (contDiff_const (c := Complex.I))
    fin_cases i <;> fin_cases j
    exacts [hc.add hs, contDiff_const, contDiff_const, hc.sub hs]
  simp only [axisTwist, Matrix.mul_apply, conjTranspose_apply]
  exact ContDiff.sum fun l _ =>
    (ContDiff.sum fun p _ => (hu i p).mul (hD p l)).mul
      (Complex.conjCLE.contDiff.comp (hu j l))

theorem conjTranspose_mul_self_axisTwist (hu : ∀ s, (γ s)ᴴ * γ s = 1) (t : Fin 3 → ℝ) :
    (axisTwist k γ σ t)ᴴ * axisTwist k γ σ t = 1 := by
  set u := γ (σ (planeProj t))
  set D := diagonalRotation (Real.pi * k * t 2)
  have h2 : u * uᴴ = 1 := mul_eq_one_comm.1 (hu _)
  calc (u * D * uᴴ)ᴴ * (u * D * uᴴ) = u * (Dᴴ * (uᴴ * u) * D) * uᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
    _ = 1 := by rw [hu, mul_one, conjTranspose_mul_self_axisRotation, mul_one, h2]

/-- The turn by a whole period changes the gauge by a sign. -/
theorem axisTwist_add_single (t : Fin 3 → ℝ) :
    axisTwist k γ σ (t + Pi.single 2 1) = ((-1 : ℝ) ^ k) • axisTwist k γ σ t := by
  rw [axisTwist, axisTwist, map_add, planeProj_single_two, add_zero,
    show Real.pi * k * (t + (Pi.single 2 1 : Fin 3 → ℝ)) 2 = k * Real.pi + Real.pi * k * t 2 by
      simp; ring,
    diagonalRotation_add, diagonalRotation_int_mul_pi, smul_mul_assoc, one_mul, mul_smul_comm,
    smul_mul_assoc]

theorem matrixDeriv_axisTwist_add_single (hγ : ∀ i j, ContDiff ℝ ∞ fun s => γ s i j)
    (hσ : ContDiff ℝ ∞ σ) (t v : Fin 3 → ℝ) :
    Canon.matrixDeriv (axisTwist k γ σ) (t + Pi.single 2 1) v =
      ((-1 : ℝ) ^ k) • Canon.matrixDeriv (axisTwist k γ σ) t v := by
  ext i j
  have h := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℂ => L v)
    (fderiv_comp_add_right (𝕜 := ℝ) (f := fun z => axisTwist k γ σ z i j) (x := t)
      (Pi.single 2 (1 : ℝ)))
  simp only [axisTwist_add_single, Matrix.smul_apply] at h
  rw [fderiv_fun_const_smul ((contDiff_axisTwist hγ hσ i j).differentiable (by simp) t)] at h
  simpa [Canon.matrixDeriv] using h.symm

/-- The twisted connection has period one. -/
theorem pantsModel_add_single (hγ : ∀ i j, ContDiff ℝ ∞ fun s => γ s i j)
    (hσ : ContDiff ℝ ∞ σ) (t v : Fin 3 → ℝ) :
    pantsModel k γ σ a (t + Pi.single 2 1) v = pantsModel k γ σ a t v := by
  have h1 : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
    rw [← mul_zpow, neg_mul_neg, one_mul, one_zpow]
  simp only [pantsModel, Canon.gaugeTransformed, Canon.pureGauge, planarLift, map_add,
    planeProj_single_two, add_zero, axisTwist_add_single,
    matrixDeriv_axisTwist_add_single hγ hσ, conjTranspose_smul, star_trivial, smul_mul_assoc,
    mul_smul_comm, smul_smul, h1, one_smul]

theorem contDiffOn_planarLift {Ω : Set ℂ}
    (ha : ∀ v i j, ContDiffOn ℝ ∞ (fun z => a z v i j) Ω) (v : Fin 3 → ℝ) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun t => planarLift a t v i j) (planeProj ⁻¹' Ω) :=
  (ha _ i j).comp planeProj.contDiff.contDiffOn fun _ h => h

/-- The twisted connection is flat where the connection on the plane is. -/
theorem curvature_pantsModel {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hγ : ∀ i j, ContDiff ℝ ∞ fun s => γ s i j) (hσ : ContDiff ℝ ∞ σ)
    (hu : ∀ s, (γ s)ᴴ * γ s = 1) (ha : ∀ v i j, ContDiffOn ℝ ∞ (fun z => a z v i j) Ω)
    {t : Fin 3 → ℝ} (ht : planeProj t ∈ Ω)
    (hflat : ∀ u w, Canon.curvature a (planeProj t) u w = 0) (v w : Fin 3 → ℝ) :
    Canon.curvature (pantsModel k γ σ a) t v w = 0 := by
  have hd : ∀ v i j, DifferentiableAt ℝ (fun z => a z v i j) (planeProj t) := fun v i j =>
    ((ha v i j).contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by simp)
  have hl : ∀ v i j, DifferentiableAt ℝ (fun z => planarLift a z v i j) t := fun v i j =>
    (hd _ i j).comp t planeProj.differentiableAt
  have hg : ∀ i j, ContDiffAt ℝ 2 (fun z => axisTwist k γ σ z i j) t := fun i j =>
    ((contDiff_axisTwist hγ hσ i j).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt
  refine (Canon.curvature_gaugeTransformed hg
    (.of_forall (conjTranspose_mul_self_axisTwist hu)) hl v w).trans ?_
  have h : Canon.curvature (planarLift a) t v w = 0 := by
    have hD : ∀ x y, Canon.directionalDerivative (planarLift a) t x y =
        Canon.directionalDerivative a (planeProj t) (planeProj x) (planeProj y) := fun x y => by
      ext i j
      simp only [Canon.directionalDerivative, Matrix.of_apply, planarLift]
      exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℂ => L x)
        (((hd _ i j).hasFDerivAt).comp t planeProj.hasFDerivAt).fderiv
    rw [Canon.curvature, hD, hD]
    exact hflat _ _
  simp [h]

/-- Where the axis is constant and the connection lies along it, so does the twisted one. -/
theorem pantsModel_of_abelian (hu : ∀ s, (γ s)ᴴ * γ s = 1) {W : Set ℂ} (hW : IsOpen W)
    {s₀ : ℝ} (hs : ∀ z ∈ W, γ (σ z) = γ s₀) {l : ℂ → ℂ → ℝ}
    (ha : ∀ z ∈ W, ∀ w, a z w = l z w • (γ s₀ * suAxis * (γ s₀)ᴴ)) {t : Fin 3 → ℝ}
    (ht : planeProj t ∈ W) (v : Fin 3 → ℝ) :
    pantsModel k γ σ a t v =
      (l (planeProj t) (planeProj v) + Real.pi * k * v 2) • (γ s₀ * suAxis * (γ s₀)ᴴ) := by
  set u := γ s₀
  have he : axisTwist k γ σ =ᶠ[𝓝 t]
      fun z => u * diagonalRotation (Real.pi * k * z 2) * uᴴ := by
    filter_upwards [(hW.preimage planeProj.continuous).mem_nhds ht] with z hz
    rw [axisTwist, hs _ hz]
  set φ := fun z : Fin 3 → ℝ => Real.pi * k * z 2
  set D := diagonalRotation (φ t)
  have hd : Canon.matrixDeriv (axisTwist k γ σ) t v =
      (Real.pi * k * v 2) • (u * (D * suAxis) * uᴴ) := by
    rw [show Canon.matrixDeriv (axisTwist k γ σ) t v =
        Canon.matrixDeriv (fun z => u * diagonalRotation (φ z) * uᴴ) t v by
      ext i j
      have e : (fun z => axisTwist k γ σ z i j) =ᶠ[𝓝 t]
          fun z => (u * diagonalRotation (φ z) * uᴴ) i j :=
        he.mono fun z hz => congrFun (congrFun hz i) j
      simp [Canon.matrixDeriv, e.fderiv_eq]]
    have hr := fun i j =>
      (hasFDerivAt_axisRotation_comp (hasFDerivAt_twistAngle k t) i j).differentiableAt
    have h0 : ∀ C : Matrix (Fin 2) (Fin 2) ℂ,
        Canon.matrixDeriv (fun _ : Fin 3 → ℝ => C) t v = 0 := fun C => by
      ext i j
      simp [Canon.matrixDeriv]
    rw [Canon.matrixDeriv_mul (g := fun z => u * diagonalRotation (φ z))
        (h := fun _ : Fin 3 → ℝ => uᴴ)
        (Canon.differentiableAt_entry_mul (p := fun _ => u) (fun _ _ => differentiableAt_const _)
          hr) (fun _ _ => differentiableAt_const _),
      Canon.matrixDeriv_mul (g := fun _ : Fin 3 → ℝ => u) (h := fun z => diagonalRotation (φ z))
        (fun _ _ => differentiableAt_const _) hr,
      h0, h0, zero_mul, zero_add, mul_zero, add_zero,
      matrixDeriv_axisRotation_comp (hasFDerivAt_twistAngle k t)]
    simp [D, φ]
  have hU : u * uᴴ = 1 := mul_eq_one_comm.1 (hu _)
  rw [pantsModel, Canon.gaugeTransformed, Canon.pureGauge, hd, he.self_of_nhds, planarLift,
    ha _ ht]
  simp only [mul_smul_comm, smul_mul_assoc, conjTranspose_mul, conjTranspose_conjTranspose]
  have h1 : u * (Dᴴ * uᴴ) * (u * suAxis * uᴴ) * (u * D * uᴴ) =
      u * (Dᴴ * suAxis * D) * uᴴ := by
    simp only [mul_assoc]
    rw [← mul_assoc uᴴ u, hu, one_mul, ← mul_assoc uᴴ u, hu, one_mul]
  have h2 : u * (Dᴴ * uᴴ) * (u * (D * suAxis) * uᴴ) = u * (Dᴴ * D * suAxis) * uᴴ := by
    simp only [mul_assoc]
    rw [← mul_assoc uᴴ u, hu, one_mul]
  rw [h1, h2, conjTranspose_axisRotation_conj_suAxis, conjTranspose_mul_self_axisRotation,
    one_mul, ← add_smul]

/-- The derivative of the twist along the third coordinate. -/
theorem matrixDeriv_axisTwist_two (hγ : ∀ i j, ContDiff ℝ ∞ fun s => γ s i j)
    (hσ : ContDiff ℝ ∞ σ) (hu : ∀ s, (γ s)ᴴ * γ s = 1) (t : Fin 3 → ℝ) :
    Canon.matrixDeriv (axisTwist k γ σ) t (Canon.coordinateVector 2) * (axisTwist k γ σ t)ᴴ =
      (Real.pi * k) • (γ (σ (planeProj t)) * suAxis * (γ (σ (planeProj t)))ᴴ) := by
  set φ := fun z : Fin 3 → ℝ => Real.pi * k * z 2
  have h0 : ∀ (i j : Fin 2) (f : Fin 2 → Fin 2 → ℂ → ℂ),
      (∀ i j, ContDiff ℝ ∞ (f i j)) →
      fderiv ℝ (fun z => f i j (planeProj z)) t (Canon.coordinateVector 2) = 0 := by
    intro i j f hf
    have h := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℂ => L (Canon.coordinateVector 2))
      ((((hf i j).differentiable (by simp)) _).hasFDerivAt.comp t planeProj.hasFDerivAt).fderiv
    exact h.trans (by simp [planeProj_single_two])
  have hu' : ∀ i j, ContDiff ℝ ∞ fun z => γ (σ z) i j := fun i j => (hγ i j).comp hσ
  have hA : ∀ i j, DifferentiableAt ℝ (fun z => γ (σ (planeProj z)) i j) t := fun i j =>
    ((hu' i j).comp planeProj.contDiff).differentiable (by simp) t
  have hB : ∀ i j, DifferentiableAt ℝ (fun z => (γ (σ (planeProj z)))ᴴ i j) t := fun i j => by
    simpa using (hA j i).star
  have hR := fun i j =>
    (hasFDerivAt_axisRotation_comp (hasFDerivAt_twistAngle k t) i j).differentiableAt
  have dA : Canon.matrixDeriv (fun z => γ (σ (planeProj z))) t (Canon.coordinateVector 2) = 0 := by
    ext i j
    exact h0 i j (fun i j z => γ (σ z) i j) hu'
  have dB : Canon.matrixDeriv (fun z => (γ (σ (planeProj z)))ᴴ) t (Canon.coordinateVector 2) =
      0 := by
    rw [Canon.matrixDeriv_conjTranspose, dA, conjTranspose_zero]
  set u := γ (σ (planeProj t))
  set D := diagonalRotation (φ t)
  have hd : Canon.matrixDeriv (axisTwist k γ σ) t (Canon.coordinateVector 2) =
      (Real.pi * k) • (u * (D * suAxis) * uᴴ) := by
    rw [show axisTwist k γ σ = fun z => γ (σ (planeProj z)) * diagonalRotation (φ z) *
        (γ (σ (planeProj z)))ᴴ from rfl,
      Canon.matrixDeriv_mul (g := fun z => γ (σ (planeProj z)) * diagonalRotation (φ z))
        (h := fun z => (γ (σ (planeProj z)))ᴴ) (Canon.differentiableAt_entry_mul hA hR) hB,
      Canon.matrixDeriv_mul (g := fun z => γ (σ (planeProj z)))
        (h := fun z => diagonalRotation (φ z)) hA hR,
      dA, dB, zero_mul, zero_add, mul_zero, add_zero,
      matrixDeriv_axisRotation_comp (hasFDerivAt_twistAngle k t)]
    simp [u, D, φ, Canon.coordinateVector]
  rw [hd, smul_mul_assoc]
  congr 1
  have h3 : D * suAxis * Dᴴ = suAxis := by
    rw [← suAxis_mul_axisRotation, mul_assoc,
      mul_eq_one_comm.1 (conjTranspose_mul_self_axisRotation (φ t)), mul_one]
  calc u * (D * suAxis) * uᴴ * (u * D * uᴴ)ᴴ
      = u * (D * suAxis * (uᴴ * u) * Dᴴ) * uᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
    _ = u * suAxis * uᴴ := by rw [hu, mul_one, h3]

/-- The density of the twisted connection. -/
theorem chernSimonsDensity_pantsModel {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hγ : ∀ i j, ContDiff ℝ ∞ fun s => γ s i j) (hσ : ContDiff ℝ ∞ σ)
    (hu : ∀ s, (γ s)ᴴ * γ s = 1) (ha : ∀ v i j, ContDiffOn ℝ ∞ (fun z => a z v i j) Ω)
    (ha0 : ∀ z, a z 0 = 0) {t : Fin 3 → ℝ} (ht : planeProj t ∈ Ω) :
    Canon.chernSimonsDensity (pantsModel k γ σ a) t =
      Canon.planeCurl (axisComponent k γ σ a) (planeProj t) -
        fderiv ℝ (fun z => Canon.gaugeBoundaryTerm (axisTwist k γ σ) (planarLift a) 0 1 z -
          Canon.gaugeBoundaryTerm (axisTwist k γ σ) (planarLift a) 1 0 z) t (Pi.single 2 1) := by
  have hd : ∀ v i j, DifferentiableAt ℝ (fun z => a z v i j) (planeProj t) := fun v i j =>
    ((ha v i j).contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by simp)
  have hl : ∀ v i j, DifferentiableAt ℝ (fun z => planarLift a z v i j) t := fun v i j =>
    (hd _ i j).comp t planeProj.differentiableAt
  have hg : ∀ i j, ContDiffAt ℝ 2 (fun z => axisTwist k γ σ z i j) t := fun i j =>
    ((contDiff_axisTwist hγ hσ i j).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt
  have hP : ∀ (z : Fin 3 → ℝ) (m : Fin 3), m = 2 → planarLift a z (Canon.coordinateVector m) = 0 :=
    fun z m hm => by simp [hm, planarLift, planeProj_single_two, ha0]
  have hplanar : Canon.chernSimonsDensity (planarLift a) t = 0 := by
    refine chernSimonsDensity_of_planar (fun z => hP z 2 rfl) fun m => ?_
    ext i j
    simp only [Canon.directionalDerivative, Matrix.of_apply, planarLift]
    have h := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℂ => L (Canon.coordinateVector 2))
      (((hd (planeProj (Canon.coordinateVector m)) i j).hasFDerivAt.comp t
        planeProj.hasFDerivAt)).fderiv
    exact h.trans (by simp [planeProj_single_two])
  -- the first two derivatives of the twist are proportional
  have hdep : Canon.chernSimonsDensity (Canon.pureGauge (axisTwist k γ σ)) t = 0 := by
    let F : (ℝ × ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun p =>
      γ p.1 * diagonalRotation (Real.pi * k * p.2) * (γ p.1)ᴴ
    have hF : ∀ i j, DifferentiableAt ℝ (fun p => F p i j) (σ (planeProj t), t 2) := by
      intro i j
      have hφ : DifferentiableAt ℝ (fun p : ℝ × ℝ => Real.pi * k * p.2)
          (σ (planeProj t), t 2) := by fun_prop
      have hr := fun i j =>
        (hasFDerivAt_axisRotation_comp hφ.hasFDerivAt i j).differentiableAt
      have hu1 : ∀ i j, DifferentiableAt ℝ (fun p : ℝ × ℝ => γ p.1 i j)
          (σ (planeProj t), t 2) := fun i j =>
        ((hγ i j).differentiable (by simp) _).comp _ differentiableAt_fst
      exact Canon.differentiableAt_entry_mul (p := fun p : ℝ × ℝ =>
        γ p.1 * diagonalRotation (Real.pi * k * p.2)) (q := fun p => (γ p.1)ᴴ)
        (Canon.differentiableAt_entry_mul hu1 hr) (fun i j => by simpa using (hu1 j i).star) i j
    set dσ := fderiv ℝ σ (planeProj t)
    have hsd : HasFDerivAt (fun z : Fin 3 → ℝ => (σ (planeProj z), z 2))
        ((dσ.comp planeProj).prod (ContinuousLinearMap.proj 2)) t :=
      (((hσ.differentiable (by simp)) _).hasFDerivAt.comp t planeProj.hasFDerivAt).prodMk
        (hasFDerivAt_apply 2 t)
    have hval : ∀ v : Fin 3 → ℝ, v 2 = 0 → Canon.matrixDeriv (axisTwist k γ σ) t v =
        dσ (planeProj v) • Canon.matrixDeriv F (σ (planeProj t), t 2) (1, 0) := by
      intro v hv
      ext i j
      have h := ((hF i j).hasFDerivAt.comp t hsd).fderiv
      show fderiv ℝ (fun z => F (σ (planeProj z), z 2) i j) t v = _
      rw [show (fun z : Fin 3 → ℝ => F (σ (planeProj z), z 2) i j) =
        (fun p => F p i j) ∘ fun z => (σ (planeProj z), z 2) from rfl, h]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.proj_apply, hv, Canon.matrixDeriv, Matrix.smul_apply, Matrix.of_apply]
      rw [← map_smul]
      congr 1
      simp
    refine chernSimonsDensity_pureGauge_of_dependent hg
      (.of_forall (conjTranspose_mul_self_axisTwist hu))
      (W := (axisTwist k γ σ t)ᴴ * Canon.matrixDeriv F (σ (planeProj t), t 2) (1, 0))
      (p := dσ (planeProj (Canon.coordinateVector 0)))
      (q := dσ (planeProj (Canon.coordinateVector 1))) ?_ ?_
    all_goals rw [Canon.pureGauge, hval _ (by simp), mul_smul_comm]
  rw [pantsModel, chernSimonsDensity_gaugeTransformed_of_eq_zero hg
    (.of_forall (conjTranspose_mul_self_axisTwist hu)) hl hplanar hdep]
  set β := Canon.gaugeBoundaryTerm (axisTwist k γ σ) (planarLift a)
  have hz : ∀ j, β j 2 = fun _ => 0 := fun j => funext fun z => by
    simp [β, Canon.gaugeBoundaryTerm, hP z 2 rfl]
  have hv : ∀ (m : Fin 3) (w : ℂ), planeProj (Canon.coordinateVector m) = w → β 2 m =
      fun z => axisComponent k γ σ a (planeProj z) w := fun m w hm => funext fun z => by
    simp only [β, Canon.gaugeBoundaryTerm, matrixDeriv_axisTwist_two hγ hσ hu, planarLift, hm,
      smul_mul_assoc, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, axisComponent]
  have hc : ∀ w, DifferentiableAt ℝ (fun z => axisComponent k γ σ a z w) (planeProj t) := by
    intro w
    have h1 : ∀ i j, DifferentiableAt ℝ (fun z => γ (σ z) i j) (planeProj t) := fun i j =>
      ((hγ i j).comp hσ).differentiable (by simp) _
    have h2 := Canon.differentiableAt_entry_mul (Canon.differentiableAt_entry_mul
      (Canon.differentiableAt_entry_mul (q := fun _ => suAxis) h1
        (fun _ _ => differentiableAt_const _))
      (q := fun z => (γ (σ z))ᴴ) (fun i j => by simpa using (h1 j i).star))
      (q := fun z => a z w) (hd w)
    unfold axisComponent
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    exact (DifferentiableAt.fun_sum fun i _ =>
      Complex.reCLM.differentiableAt.comp _ (h2 i i)).const_mul _
  have hcomp : ∀ (w : ℂ) (m : Fin 3),
      fderiv ℝ (fun z => axisComponent k γ σ a (planeProj z) w) t (Canon.coordinateVector m) =
        fderiv ℝ (fun z => axisComponent k γ σ a z w) (planeProj t)
          (planeProj (Canon.coordinateVector m)) := fun w m =>
    congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Canon.coordinateVector m))
      ((hc w).hasFDerivAt.comp t planeProj.hasFDerivAt).fderiv
  have hβ : ∀ j m : Fin 3, DifferentiableAt ℝ (β j m) t := fun j m => by
    have h1 : ∀ p q, DifferentiableAt ℝ
        (fun z => Canon.matrixDeriv (axisTwist k γ σ) z (Canon.coordinateVector j) p q) t :=
      fun p q => by
      simpa [Canon.matrixDeriv] using
        (((contDiff_axisTwist hγ hσ p q).fderiv_right (m := 1)
          (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero t).clm_apply
          (differentiableAt_const (Canon.coordinateVector j))
    have h2 := Canon.differentiableAt_entry_mul (Canon.differentiableAt_entry_mul h1
      (q := fun z => (axisTwist k γ σ z)ᴴ) (fun p q => by
        simpa using ((contDiff_axisTwist hγ hσ q p).differentiable (by simp) t).star))
      (hl (Canon.coordinateVector m))
    unfold β Canon.gaugeBoundaryTerm
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    exact DifferentiableAt.fun_sum fun i _ => Complex.reCLM.differentiableAt.comp _ (h2 i i)
  rw [Canon.gaugeExactTerm, Canon.ChernSimonsForm.alternation_apply fun i j l =>
    fderiv ℝ (β j l) t (Canon.coordinateVector i)]
  simp only [hz, hv 0 1 planeProj_single_zero, hv 1 Complex.I planeProj_single_one, hcomp,
    fderiv_fun_const, Canon.coordinateVector, planeProj_single_zero, planeProj_single_one,
    Canon.planeCurl, fderiv_fun_sub (hβ 0 1) (hβ 1 0)]
  simp
  ring

/-- **The Chern–Simons integral of the twisted connection over the pants times a period.** -/
theorem setIntegral_pantsModel (hγ : ∀ i j, ContDiff ℝ ∞ fun s => γ s i j)
    (hσ : ContDiff ℝ ∞ σ) (hu : ∀ s, (γ s)ᴴ * γ s = 1)
    (ha : ∀ v i j, ContDiffOn ℝ ∞ (fun z => a z v i j) {z | z ≠ -2 ∧ z ≠ 2})
    (ha0 : ∀ z, a z 0 = 0) {C₁ C₂ C₃ : ℝ}
    (h₁ : ∀ z w, z ≠ -2 → ‖z + 2‖ < 1 → axisComponent k γ σ a z w = C₁ * (w / (z + 2)).im)
    (h₂ : ∀ z w, z ≠ 2 → ‖z - 2‖ < 1 → axisComponent k γ σ a z w = C₂ * (w / (z - 2)).im)
    (h₃ : ∀ z w, 7 ≤ ‖z‖ → axisComponent k γ σ a z w = C₃ * (w / (z + 2)).im) :
    ∫ t in pantsSlab, Canon.chernSimonsDensity (pantsModel k γ σ a) t =
      2 * Real.pi * (C₃ - C₁ - C₂) := by
  set Ω : Set ℂ := {z | z ≠ -2 ∧ z ≠ 2}
  have hΩ : IsOpen Ω := isOpen_ne.inter isOpen_ne
  have hsm : ∀ w, ContDiffOn ℝ ∞ (fun z => axisComponent k γ σ a z w) Ω := by
    intro w
    have h1 : ∀ i j, ContDiffOn ℝ ∞ (fun z => γ (σ z) i j) Ω := fun i j =>
      ((hγ i j).comp hσ).contDiffOn
    unfold axisComponent
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
    exact contDiffOn_const.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      Complex.reCLM.contDiff.comp_contDiffOn ((ContDiffOn.sum fun l _ =>
        (ContDiffOn.sum fun p _ => (h1 i p).mul contDiffOn_const).mul
          (Complex.conjCLE.contDiff.comp_contDiffOn (h1 j l))).mul (ha w j i)))
  set G := fun z => Canon.gaugeBoundaryTerm (axisTwist k γ σ) (planarLift a) 0 1 z -
    Canon.gaugeBoundaryTerm (axisTwist k γ σ) (planarLift a) 1 0 z
  have hG : ContDiffOn ℝ 1 G (planeProj ⁻¹' Ω) := by
    have hb : ∀ j m, ContDiffOn ℝ 1
        (Canon.gaugeBoundaryTerm (axisTwist k γ σ) (planarLift a) j m) (planeProj ⁻¹' Ω) := by
      intro j m
      unfold Canon.gaugeBoundaryTerm
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
        Canon.matrixDeriv, Matrix.of_apply]
      refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun l _ =>
        Complex.reCLM.contDiff.comp_contDiffOn ((ContDiffOn.sum fun p _ => ?_).mul
          ((contDiffOn_planarLift ha _ l i).of_le (by simp)))
      exact ((((contDiff_axisTwist hγ hσ i p).fderiv_right (m := 1)
        (WithTop.coe_le_coe.2 le_top)).clm_apply contDiff_const).mul
        (Complex.conjCLE.contDiff.comp
          ((contDiff_axisTwist hγ hσ l p).of_le (by simp)))).contDiffOn
    exact (hb 0 1).sub (hb 1 0)
  have hper : ∀ t, G (t + Pi.single 2 1) = G t := fun t => by
    simp only [G, Canon.gaugeBoundaryTerm, matrixDeriv_axisTwist_add_single hγ hσ,
      axisTwist_add_single, planarLift, map_add, planeProj_single_two, add_zero,
      conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← mul_zpow, neg_mul_neg, one_mul, one_zpow, one_smul]
  have hF : ContinuousOn (Canon.planeCurl (axisComponent k γ σ a)) pantsRegion := by
    have h : ∀ w, ContinuousOn (fun z => fderiv ℝ (fun y => axisComponent k γ σ a y w) z) Ω :=
      fun w => (hsm w).continuousOn_fderiv_of_isOpen hΩ (by simp)
    exact (((h Complex.I).clm_apply continuousOn_const).sub
      ((h 1).clm_apply continuousOn_const)).mono fun z hz => ne_of_mem_pantsRegion hz
  rw [← setIntegral_planeCurl_pants hsm h₁ h₂ h₃, ← setIntegral_pantsSlab hF hG hper]
  refine setIntegral_congr_fun ?_ fun t ht =>
    chernSimonsDensity_pantsModel hΩ hγ hσ hu ha ha0 (ne_of_mem_pantsRegion ht.1)
  exact (planeProj.continuous.measurable isCompact_pantsRegion.measurableSet).inter
    ((measurable_pi_apply 2) measurableSet_Icc)

end Gauge

end
