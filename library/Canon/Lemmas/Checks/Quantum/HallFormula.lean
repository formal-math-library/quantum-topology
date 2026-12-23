/-
The Hall conductance from the ground states at one flux at a time.
-/
import Canon.Lemmas.Quantum.HallConductance.Kubo
import Canon.Lemmas.Quantum.HallConductance.TorusModel

/-!
# The Hall conductance from ground states at one flux at a time

The Hall conductance at zero flux is `2 Im ⟨∂ψ₁, ∂ψ₀⟩`, in units with `e²/h = 1/(2π)`, for unit
ground states `ψ₀ t` with the flux `t` in the first direction only and `ψ₁ t` with the flux `t` in
the second direction only, that agree and are differentiable at `t = 0`.  For the Hamiltonian
`H(θx, φx, θy, φy)` with a unique ground state and a gap at zero flux such ground states exist.

* `Checks.Quantum.hallConductance_eq_im_inner_curves`: the formula.
* `Checks.Quantum.exists_hallConductance_twistedHamiltonian`: the Hamiltonian with fluxes.

Hastings and Michalakis, p. 18.
-/

open Filter LatticeDynamics Quantum Quantum.HallTorus
open scoped InnerProductSpace Topology ContDiff

namespace Checks.Quantum

variable {ι : Type*} [Fintype ι]

/-- **The Kubo formula with one flux at a time.** Any unit ground states with the flux in one
direction only that agree and are differentiable at zero flux give the Hall conductance. -/
theorem hallConductance_eq_im_inner_curves
    {H : (Fin 2 → ℝ) → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    {ψ : Fin 2 → ℝ → EuclideanSpace ℂ ι} {ψ' : Fin 2 → EuclideanSpace ℂ ι}
    (hψ : ∀ k, ∀ᶠ t in 𝓝 0, ‖ψ k t‖ = 1 ∧ groundSpace (H (Pi.single k t)) = ℂ ∙ ψ k t)
    (h0 : ψ 0 0 = ψ 1 0) (hd : ∀ k, HasDerivAt (ψ k) (ψ' k) 0) :
    hallConductance H = ((2 * (⟪ψ' 1, ψ' 0⟫_ℂ).im : ℝ) : ℂ) := by
  obtain ⟨φ, hφk⟩ : ∃ φ, ∀ k, ψ k 0 = φ := ⟨ψ 0 0, fun k => by fin_cases k <;> simp [h0]⟩
  have hφ1 : ⟪φ, φ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ← hφk 0, (hψ 0).self_of_nhds.1]
    simp
  let B₀ : EuclideanSpace ℂ ι →ₗ[ℝ] EuclideanSpace ℂ ι →ₗ[ℝ]
      EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    LinearMap.mk₂ ℝ (fun x y : EuclideanSpace ℂ ι => InnerProductSpace.rankOne ℂ x y)
      (fun x x' y => by ext1 w; simp)
      (fun c x y => by ext1 w; simp [smul_comm c])
      (fun x y y' => by ext1 w; simp)
      (fun c x y => by ext1 w; simp [← Complex.coe_smul])
  let B := B₀.mkContinuous₂ 1 fun x y => by simp [B₀, InnerProductSpace.norm_rankOne]
  have hB : ∀ x y, B x y = InnerProductSpace.rankOne ℂ x y := fun _ _ => rfl
  have hP : ∀ k, ∀ᶠ t in 𝓝 0, (groundSpace (H (0 + t • Pi.single k 1))).starProjection =
      InnerProductSpace.rankOne ℂ (ψ k t) (ψ k t) := fun k => (hψ k).mono fun t ht => by
    have : (0 + t • Pi.single k 1 : Fin 2 → ℝ) = Pi.single k t := by
      rw [zero_add, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this]
    refine ContinuousLinearMap.ext fun w => ?_
    simp [ht.2, Submodule.starProjection_unit_singleton ℂ ht.1]
  have hP0 : (groundSpace (H 0)).starProjection = InnerProductSpace.rankOne ℂ φ φ := by
    simpa [hφk] using (hP 0).self_of_nhds
  have hD : ∀ k : Fin 2, lineDeriv ℝ (fun θ => (groundSpace (H θ)).starProjection) 0
      (Pi.single k 1) = InnerProductSpace.rankOne ℂ φ (ψ' k) +
        InnerProductSpace.rankOne ℂ (ψ' k) φ := fun k => by
    refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq ?_ (hP k))
    simpa [hB, hφk] using B.hasDerivAt_of_bilinear (fun _ => hd k) (fun _ => hd k)
  have horth : ∀ k, ⟪φ, ψ' k⟫_ℂ = -⟪ψ' k, φ⟫_ℂ := fun k => by
    have h := ((hd k).inner ℂ (hd k)).congr_of_eventuallyEq (f₁ := fun _ => (1 : ℂ))
      ((hψ k).mono fun t ht => by simp [inner_self_eq_norm_sq_to_K, ht.1])
    rw [hφk] at h
    exact eq_neg_of_add_eq_zero_left (h.unique (hasDerivAt_const 0 1))
  have htr : ∀ X : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι,
      LinearMap.trace ℂ (EuclideanSpace ℂ ι)
        ((InnerProductSpace.rankOne ℂ φ φ * X : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
          EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) = ⟪φ, X φ⟫_ℂ := fun X => by
    rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp,
      InnerProductSpace.trace_rankOne, ContinuousLinearMap.adjoint_inner_left]
  rw [hallConductance]
  simp only [hD]
  simp only [hP0, htr, sub_apply, add_apply, mul_apply_eq_comp, InnerProductSpace.rankOne_apply,
    map_add, map_smul, inner_sub_right, inner_add_right, inner_smul_right, hφ1, one_smul, mul_one,
    horth]
  have hre := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) (ψ' 0) (ψ' 1))
  have him := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (ψ' 0) (ψ' 1))
  rw [Complex.conj_re] at hre
  rw [Complex.conj_im] at him
  apply Complex.ext <;> simp <;> linarith

/-- Next to a unique ground state with a gap there are differentiable unit ground states. -/
theorem exists_groundState_curves {H : (Fin 2 → ℝ) → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hH : ContDiff ℝ ∞ H) (hsa : ∀ θ, IsSelfAdjoint (H θ)) {Δ : ℝ}
    (hgap : HasGappedUniqueGround (H 0) Δ) :
    ∃ (ψ : Fin 2 → ℝ → EuclideanSpace ℂ ι) (ψ' : Fin 2 → EuclideanSpace ℂ ι),
      (∀ k, ∀ᶠ t in 𝓝 0, ‖ψ k t‖ = 1 ∧ groundSpace (H (Pi.single k t)) = ℂ ∙ ψ k t) ∧
        ψ 0 0 = ψ 1 0 ∧ ∀ k, HasDerivAt (ψ k) (ψ' k) 0 := by
  have hΔ := hgap.1
  obtain ⟨φ, hφ⟩ := hgap.exists_isGappedVector
  set e := groundEnergy (H 0)
  obtain ⟨v, a, hvs, hv0, ha, hev⟩ := hφ.exists_contDiffAt_eigenvector hH hΔ
  have hnear : ∀ᶠ θ in 𝓝 0, v θ ≠ 0 ∧ groundSpace (H θ) = ℂ ∙ v θ := by
    filter_upwards [hev,
      ha.eventually (Metric.closedBall_mem_nhds (e : ℂ) (by linarith : 0 < Δ / 8)),
      (hH.continuous.tendsto 0).eventually
        (Metric.closedBall_mem_nhds (H 0) (by linarith : 0 < Δ / 8))] with θ hθ haθ hHθ
    rw [dist_eq_norm] at haθ hHθ
    exact ⟨hθ.1, (groundSpace_of_near hφ hΔ (hsa θ) hHθ hθ.1 hθ.2 haθ).1⟩
  have hlim : ∀ k : Fin 2, Tendsto (fun t : ℝ => (Pi.single k t : Fin 2 → ℝ)) (𝓝 0) (𝓝 0) := by
    intro k
    have : Continuous fun t : ℝ => (Pi.single k t : Fin 2 → ℝ) :=
      continuous_single (A := fun _ => ℝ) k
    simpa using this.tendsto 0
  have hne : v 0 ≠ 0 := hnear.self_of_nhds.1
  have hdiff : DifferentiableAt ℝ (fun θ => ‖v θ‖⁻¹ • v θ) 0 :=
    (((hvs.norm ℂ hne).inv (norm_ne_zero_iff.2 hne)).smul hvs).differentiableAt (by simp)
  refine ⟨fun k t => ‖v (Pi.single k t)‖⁻¹ • v (Pi.single k t),
    fun k => lineDeriv ℝ (fun θ => ‖v θ‖⁻¹ • v θ) 0 (Pi.single k 1), fun k => ?_, by simp,
    fun k => ?_⟩
  · filter_upwards [(hlim k).eventually hnear] with t ht
    refine ⟨by simp [norm_smul, ht.1], ht.2.trans ?_⟩
    rw [← Complex.coe_smul]
    exact (Submodule.span_singleton_smul_eq (by simpa using ht.1) _).symm
  · have h : HasDerivAt _ _ _ := hdiff.lineDifferentiableAt.hasLineDerivAt (v := Pi.single k 1)
    have hs : ∀ t : ℝ, (0 + t • Pi.single k 1 : Fin 2 → ℝ) = Pi.single k t := fun t => by
      rw [zero_add, ← Pi.single_smul, smul_eq_mul, mul_one]
    simpa only [hs] using h

section Torus

variable {L m : ℕ} [NeZero L]

/-- The half twists are smooth in the angle. -/
theorem contDiff_fluxHalfTwist (k : Fin 2) {f : (Fin 2 → ℝ) → ℝ} {g : (Fin 2 → ℝ) → Observable L m}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun θ => halfTwist k (f θ) (g θ) := by
  let +nondep : NormedAlgebra ℚ (Observable L m) := .restrictScalars ℚ ℂ _
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : Observable L m → Observable L m) :=
    contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hgen : ContDiff ℝ ∞ fun θ => (Complex.I * (f θ : ℂ)) •
      Fermion.charge (siteModes (L := L) (m := m) {x | coordinate x k ≤ L / 2}) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hf)).smul contDiff_const
  exact ((hexp.comp hgen).mul hg).mul (hexp.comp hgen.neg)

omit [NeZero L] in
/-- The angles of the terms are smooth in the fluxes. -/
theorem contDiff_fluxTwistAngle (R : ℝ) (X : Finset (Fin 2 → ZMod L)) (k : Fin 2) :
    ContDiff ℝ ∞ fun θ : Fin 2 → ℝ => twistAngle R X k (θ k) 0 := by
  unfold twistAngle
  split_ifs
  exacts [contDiff_apply ℝ ℝ k, contDiff_const, contDiff_const]

/-- **The Hall conductance of the Hamiltonian with fluxes.** With a unique gapped ground state at
zero flux the Hall conductance of `H(θx, 0, θy, 0)` is `2 Im ⟨∂ψ_y, ∂ψ_x⟩` for ground states `ψ_x`
of `H(θx, 0, 0, 0)` and `ψ_y` of `H(0, 0, θy, 0)`. -/
theorem exists_hallConductance_twistedHamiltonian (R : ℝ)
    {h : Finset (Fin 2 → ZMod L) → Observable L m} (hh : ∀ Z, IsSelfAdjoint (h Z)) {Δ : ℝ}
    (hgap : HasGappedUniqueGround (∑ Z, h Z) Δ) :
    ∃ (ψx ψy : ℝ → EuclideanSpace ℂ (Finset (Mode L m)))
      (ψx' ψy' : EuclideanSpace ℂ (Finset (Mode L m))),
      (∀ᶠ t in 𝓝 0, ‖ψx t‖ = 1 ∧ groundSpace (twistedHamiltonian R h t 0 0 0) = ℂ ∙ ψx t) ∧
        (∀ᶠ t in 𝓝 0, ‖ψy t‖ = 1 ∧ groundSpace (twistedHamiltonian R h 0 0 t 0) = ℂ ∙ ψy t) ∧
        ψx 0 = ψy 0 ∧ HasDerivAt ψx ψx' 0 ∧ HasDerivAt ψy ψy' 0 ∧
        hallConductance (fun θ => twistedHamiltonian R h (θ 0) 0 (θ 1) 0) =
          ((2 * (⟪ψy', ψx'⟫_ℂ).im : ℝ) : ℂ) := by
  set H : (Fin 2 → ℝ) → Observable L m :=
    fun θ => twistedHamiltonian R h (θ 0) 0 (θ 1) 0 with hHdef
  have hH : ContDiff ℝ ∞ H := ContDiff.sum fun X _ =>
    contDiff_fluxHalfTwist 0 (contDiff_fluxTwistAngle R X 0)
      (contDiff_fluxHalfTwist 1 (contDiff_fluxTwistAngle R X 1) contDiff_const)
  have hsa : ∀ θ, IsSelfAdjoint (H θ) := fun θ => isSelfAdjoint_sum (R := Observable L m) _
    fun X _ => isSelfAdjoint_heisenberg (Fermion.isSelfAdjoint_charge _) _
      (isSelfAdjoint_heisenberg (Fermion.isSelfAdjoint_charge _) _ (hh X))
  have h0 : H 0 = ∑ Z, h Z := Finset.sum_congr rfl fun X _ => by
    have ha : ∀ k, twistAngle R X k 0 0 = 0 := fun k => by simp [twistAngle]
    have ht : ∀ (k : Fin 2) (A : Observable L m), halfTwist k 0 A = A := fun k =>
      heisenberg_zero_time _
    simp only [Pi.zero_apply, ha, ht]
  obtain ⟨ψ, ψ', hψ, h01, hd⟩ := exists_groundState_curves hH hsa (h0 ▸ hgap)
  exact ⟨ψ 0, ψ 1, ψ' 0, ψ' 1, by simpa [hHdef] using hψ 0, by simpa [hHdef] using hψ 1, h01, hd 0,
    hd 1, hallConductance_eq_im_inner_curves hψ h01 hd⟩

end Torus

end Checks.Quantum
