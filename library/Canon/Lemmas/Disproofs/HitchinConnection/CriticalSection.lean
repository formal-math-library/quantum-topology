/-
A holomorphic section of a power of a line bundle with a critical point off its zeros.
-/
import Canon.Lemmas.Disproofs.HitchinConnection.CriticalPoint
import Canon.Lemmas.Disproofs.HitchinConnection.SeparatingFunctions

/-!
# Sections with a critical point

Holomorphic sections of a power of a line bundle that have no common zero and separate the points
of an open set have a combination whose covariant derivative vanishes at a point at which the
combination itself does not (`Disproofs.exists_frameCov_eq_zero`).
-/

open Set Filter Module
open scoped Topology ContDiff

noncomputable section

namespace Disproofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A complex functional on the complex covectors of a real space is the value at one vector plus
`√-1` times the value at another. -/
theorem exists_apply_add_I_mul_apply (Λ : (E →L[ℝ] ℂ) →ₗ[ℂ] ℂ) :
    ∃ X Y : E, ∀ α : E →L[ℝ] ℂ, Λ α = α X + Complex.I * α Y := by
  let b := Module.finBasis ℝ E
  let e := fun i => Complex.ofRealCLM.comp (b.coord i).toContinuousLinearMap
  refine ⟨∑ i, (Λ (e i)).re • b i, ∑ i, (Λ (e i)).im • b i, fun α => ?_⟩
  have h : α = ∑ i, α (b i) • e i := by
    refine ContinuousLinearMap.coe_injective (b.ext fun j => ?_)
    have h1 : ∀ i, e i (b j) = if j = i then 1 else 0 := fun i => by
      simp [e, Finsupp.single_apply, apply_ite]
    simp [h1]
  conv_lhs => rw [h]
  rw [map_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, map_smul, smul_eq_mul, Complex.real_smul, Complex.real_smul]
  nth_rewrite 1 [← Complex.re_add_im (Λ (e i))]
  ring

/-- **A holomorphic section with a critical point.**  Let the sections `T s` of the `k`-th power,
holomorphic on the open set `U`, have no common zero there and separate its points.  Then at some
point of `U` one of them has derivative zero and is not zero itself. -/
theorem exists_frameCov_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] (E → ℂ))
    {θ : E → E →L[ℝ] ℝ} {k : ℕ} {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hT : ∀ s, ContDiffOn ℝ ∞ (T s) U) (hnz : ∀ x ∈ U, ∃ s, T s x ≠ 0)
    (hsep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ s, T s x = 0 ∧ T s y ≠ 0) {J : E → E → E}
    (hJ : ∀ x ∈ U, ∀ s Y, frameCov θ k (T s) x (J x Y) = Complex.I * frameCov θ k (T s) x Y) :
    ∃ x ∈ U, ∃ s, T s x ≠ 0 ∧ frameCov θ k (T s) x = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨s₀, hs₀⟩ := hnz x₀ hx₀
  let U' : Set E := U ∩ T s₀ ⁻¹' {0}ᶜ
  have hU' : IsOpen U' := (hT s₀).continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  have hq : ∀ s, ContDiffOn ℝ ∞ (fun x => T s x * (T s₀ x)⁻¹) U' := fun s x hx =>
    (((hT s).contDiffAt (hU.mem_nhds hx.1)).mul
      (((hT s₀).contDiffAt (hU.mem_nhds hx.1)).inv hx.2)).contDiffWithinAt
  obtain ⟨x, ⟨hx, hx0⟩, hker⟩ := exists_forall_fderiv_eq_zero_imp hU' ⟨x₀, hx₀, hs₀⟩ hq
    fun y hy z hz h => by
      by_contra hne
      obtain ⟨s, h1, h2⟩ := hsep y hy.1 z hz.1 hne
      have h3 := h s
      rw [h1, zero_mul, eq_comm, mul_eq_zero, inv_eq_zero] at h3
      exact h3.elim h2 hz.2
  have hx0 : T s₀ x ≠ 0 := hx0
  have hd : ∀ s, DifferentiableAt ℝ (T s) x := fun s =>
    ((hT s).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  let D : V →ₗ[ℂ] E →L[ℝ] ℂ :=
    { toFun := fun s => frameCov θ k (T s) x
      map_add' := fun s t => by
        rw [frameCov, map_add, fderiv_add (hd s) (hd t)]
        ext v
        simp only [frameCov, Pi.add_apply, add_apply, smul_apply, smul_eq_mul]
        ring
      map_smul' := fun a s => by
        rw [frameCov, map_smul, fderiv_const_smul (hd s)]
        ext v
        simp only [frameCov, Pi.smul_apply, add_apply, smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let W : Submodule ℂ (E →L[ℝ] ℂ) :=
    (LinearMap.ker ((LinearMap.proj x : (E → ℂ) →ₗ[ℂ] ℂ) ∘ₗ T)).map D
  have ha : D s₀ ∈ W := by
    by_contra ha
    obtain ⟨Λ, h1, h2⟩ := Submodule.exists_le_ker_of_notMem ha
    obtain ⟨X, Y, hΛ⟩ := exists_apply_add_I_mul_apply Λ
    have hD : ∀ s, Λ (D s) = D s (X + J x Y) := fun s => by
      rw [hΛ, map_add]
      exact congrArg (_ + ·) (hJ x hx s Y).symm
    have h3 : X + J x Y = 0 := hker _ fun s => by
      have h4 : D (s - (T s x * (T s₀ x)⁻¹) • s₀) ∈ W := ⟨_, by
        change T _ x = 0
        rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          inv_mul_cancel_right₀ hx0, sub_self], rfl⟩
      have h5 := h2 h4
      rw [LinearMap.mem_ker, hD, map_sub, map_smul] at h5
      have h6 := (((hq s).contDiffAt (hU'.mem_nhds ⟨hx, hx0⟩)).differentiableAt
        (by simp)).hasFDerivAt.mul (hd s₀).hasFDerivAt
      have h7 : (fun x => T s x * (T s₀ x)⁻¹ * T s₀ x) =ᶠ[𝓝 x] T s := by
        filter_upwards [hU'.mem_nhds ⟨hx, hx0⟩] with y hy
        exact inv_mul_cancel_right₀ hy.2 _
      have h8 := congrArg (· (X + J x Y)) (h6.unique ((hd s).hasFDerivAt.congr_of_eventuallyEq h7))
      simp only [add_apply, smul_apply, smul_eq_mul] at h8
      simp only [D, LinearMap.coe_mk, AddHom.coe_mk, frameCov, sub_apply, add_apply, smul_apply,
        smul_eq_mul] at h5
      refine (mul_eq_zero.1 ?_).resolve_left hx0
      linear_combination h8 + h5 + T s x * (k * Complex.I) * (Complex.ofRealCLM.comp (θ x))
        (X + J x Y) * mul_inv_cancel₀ hx0
    exact h1 (by rw [hD, h3, map_zero])
  obtain ⟨s, hs, hDs⟩ := ha
  refine ⟨x, hx, s₀ - s, ?_, ?_⟩
  · have : T s x = 0 := hs
    rw [map_sub, Pi.sub_apply, this, sub_zero]
    exact hx0
  · have : D (s₀ - s) = 0 := by rw [map_sub, hDs, sub_self]
    exact this

end Disproofs

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
