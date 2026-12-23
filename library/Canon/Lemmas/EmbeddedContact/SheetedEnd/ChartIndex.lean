/-
The Conley–Zehnder indices of the covers of a closed orbit in a fibred chart.
-/
import Canon.Lemmas.EmbeddedContact.Ends.OrbitIndex
import Canon.Lemmas.EmbeddedContact.Ends.ReversedIndex
import Canon.Lemmas.EmbeddedContact.Index.OrbitTube
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartSection
import Canon.Lemmas.EmbeddedContact.SheetedEnd.HyperbolicOrbit

/-!
# The indices of the covers of an orbit

In the frame that fits a fibred chart the linearised Reeb flow along the orbit is the linear flow of
the normal term, run backwards if the height tends to minus infinity. So the rotation number gives
the Conley–Zehnder indices of all covers of the orbit.

## Main result

* `EmbeddedContact.Ends.IsFibredChart.hasOrbitIndex`
-/

open Complex Function Manifold3 Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {C : Set M} {σ : ℤˣ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M} {θ : ℝ}
  {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- **The linearised flow** in the frame of a fibred chart is the linear flow of the normal term. -/
theorem IsFibredChart.framedFlow_eq (hΦ : IsFibredChart α (complexStructure α J) σ C K Φ)
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0)
    (hΨψ : ∀ θ : ℝ, ∃ a : ℝ, modelDeriv (fun q => (Φ (0, q)).2) (θ, 0) (0, 1) =
      (show EuclideanSpace ℝ (Fin 3) from ψ (Φ (0, θ, 0)).2) + a • reebVector α (Φ (0, θ, 0)).2)
    {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {γ : ℝ → M} (hγ : IsReebTrajectory α γ) {c : ℝ}
    (hc : c ≠ 0) (hr : ∀ (a : ℝ) p, Φ (p + (a, 0, 0)) = raise (c * a) (Φ p))
    (h0 : ∀ t : ℝ, (Φ (0, t, 0)).2 = γ (c * t)) {S : ℝ → ℂ →L[ℝ] ℂ}
    (hS0 : S 0 = ContinuousLinearMap.id ℝ ℂ)
    (hS : ∀ t, HasDerivAt S (I • (normalTerm K t).comp (S t)) t) (t : ℝ) :
    framedFlow α J ψ φ (γ 0) (c * t) = S t := by
  have hN := hΦ.isNormalPart hα hJ hψ hψα hΨψ
  have hne (θ : ℝ) : α (Φ (0, θ, 0)).2 (fun _ => ψ (Φ (0, θ, 0)).2) = 0 ∧ ψ (Φ (0, θ, 0)).2 ≠ 0 :=
    ⟨hψα _, hN.frame_ne_zero θ⟩
  have h1 (θ : ℝ) (q : ℝ × ℂ) : frameCoord α J ψ (Φ (0, θ, 0)).2
      (modelDeriv (fun q => (Φ (0, q)).2) (θ, 0) q) = q.2 := by
    obtain ⟨κ, -, h2⟩ := hN.exists_eq θ
    obtain ⟨a, ha⟩ := hΨψ θ
    have h3 := h2 (0, 1)
    rw [tubeCoord_apply, ha] at h3
    have h4 := frameCoord_smul_add_smul hα hJ (hne θ) 1 a
    rw [one_smul] at h4
    have h5 := h2 q
    rwa [tubeCoord_apply, ← mul_one (κ : ℂ), ← h3, h4, ofReal_one, one_mul] at h5
  ext1 z
  have h2 : (Φ (0, 0, 0)).2 = γ 0 := (h0 0).trans (by rw [mul_zero])
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := J (Φ (0, 0, 0)).2
  let u : EuclideanSpace ℝ (Fin 3) := ψ (Φ (0, 0, 0)).2
  let v : EuclideanSpace ℝ (Fin 3) := z.re • u + z.im • L u
  have hP := isComplexPlane_reebVector hα hJ (Φ (0, 0, 0)).2
  have hu : contactCovector α (Φ (0, 0, 0)).2 u = 0 := (contactCovector_apply _ _).trans (hψα _)
  have hv : contactCovector α (Φ (0, 0, 0)).2 v = 0 := by
    rw [map_add, map_smul, map_smul, hu, smul_zero, zero_add, hP.apply_structure, smul_zero]
  obtain ⟨q, hq⟩ := (hΦ.bijective_modelDeriv hr hc (p := (0, 0)) (by simp)).2 v
  have hqz : q.2 = z := by
    rw [← h1 0 q, hq, frameCoord_eq]
    have h3 := hP.planeCoord_add hu (hne 0).2 z.re z.im 0
    rwa [zero_smul, add_zero] at h3
  obtain ⟨a, h3, h4⟩ := hΦ.exists_flowDifferential_eq hr hα hφ hγ hc h0 hS0 hS q t
  rw [hq, hqz] at h3
  rw [hq, hqz, hv] at h4
  have h5 := frameCoord_smul_add hα hJ (hne t) ((contactCovector_apply _ _).symm.trans h4)
  rw [h1 t] at h5
  rw [← h2] at h3 ⊢
  refine framedFlow_apply_eq (y := (Φ (0, t, 0)).2) ?_ ?_ (h3.trans h5.symm)
  · rw [h2, Reeb.flow_trajectory hα hφ hγ, add_zero, h0]
  · exact ((isComplexPlane_reebVector hα hJ _).form_pos _
      ((contactCovector_apply _ _).trans (hψα _)) (hne t).2).ne'

/-- **The indices of the covers** of the orbit of a fibred chart, by its rotation number. -/
theorem IsFibredChart.hasOrbitIndex (hΦ : IsFibredChart α (complexStructure α J) σ C K Φ)
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0)
    (hΨψ : ∀ θ : ℝ, ∃ a : ℝ, modelDeriv (fun q => (Φ (0, q)).2) (θ, 0) (0, 1) =
      (show EuclideanSpace ℝ (Fin 3) from ψ (Φ (0, θ, 0)).2) + a • reebVector α (Φ (0, θ, 0)).2)
    (hθ : HasRotation K θ) {k : ℕ} (hk : 0 < k) :
    HasOrbitIndex α J ψ C k (σ * (⌊k * θ⌋ + ⌈k * θ⌉)) := by
  obtain ⟨S, hS0, hS, hSk⟩ := hθ
  obtain ⟨φ, hφ, -⟩ := id hn
  obtain ⟨γ, T, hγ, rfl, h0, hr⟩ := hΦ.exists_isReebOrbit
  have hσ : ((σ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 σ.ne_zero
  have hc : (σ : ℤ) * T ≠ 0 := mul_ne_zero hσ hγ.1.ne'
  have hst := isStableStructure_of_isContactForm hα hJ
  have hfr : IsFrameOn α ψ (range γ) := by
    rintro _ ⟨τ, rfl⟩
    refine ⟨hψα _, ?_⟩
    have h1 : ψ (Φ (0, τ / ((σ : ℤ) * T), 0)).2 ≠ 0 :=
      (hΦ.isNormalPart hα hJ hψ hψα hΨψ).frame_ne_zero _
    rwa [h0, mul_div_cancel₀ _ hc] at h1
  have hS1 := injective_flow hΦ.isSymmetricLoop hS0 hS
  have hSc : Continuous S := continuous_iff_continuousAt.2 fun t => (hS t).continuousAt
  have hflow (t : ℝ) : framedFlow α J ψ φ (γ 0) (T * t) = S ((σ : ℤ) * t) := by
    rw [← hΦ.framedFlow_eq hα hJ hψ hψα hΨψ hφ hγ.2.1 hc hr
      (fun t => congrArg Prod.snd (h0 0 t)) hS0 hS]
    congr 1
    have h1 : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
    linear_combination (-(T * t)) * h1
  refine ⟨hk, hfr, fun y hy => hst.area_pos y _ (hψα y) (hfr y hy).2, hψ.continuous.continuousOn,
    (hst.contMDiff_complex hψ).continuous.continuousOn, φ, γ, T, hφ, hγ, rfl, fun v hv => ?_, ?_⟩
  · rw [mul_comm, hflow] at hv
    exact hΦ.eq_zero_of_apply_eq hα hn hS0 hS (m := σ * k)
      (mul_ne_zero σ.ne_zero (Int.natCast_ne_zero.2 hk.ne')) (by exact_mod_cast hv)
  · have hT : T ≠ 0 := hγ.1.ne'
    have hG : framedFlow α J ψ φ (γ 0) = fun t => S ((σ : ℤ) * (T⁻¹ * t)) := funext fun t => by
      rw [← hflow, mul_inv_cancel_left₀ hT]
    have hσk : conleyZehnderIndex (framedFlow α J ψ φ (γ 0)) (k * T) =
        conleyZehnderIndex (fun t => S ((σ : ℤ) * t)) k := by
      rw [hG, ← conleyZehnderIndex_comp_mul (by fun_prop) (fun t => hS1 _)
        (mul_pos (Nat.cast_pos.2 hk) hγ.1), ← conleyZehnderIndex_comp_mul (by fun_prop)
          (fun t => hS1 _) (Nat.cast_pos.2 hk)]
      congr 1
      funext t
      congr 2
      field_simp
    rw [hσk]
    obtain rfl | rfl := Int.units_eq_one_or σ
    · simpa using hSk k hk
    · simpa [hSk k hk] using conleyZehnderIndex_neg hΦ.isSymmetricLoop hS0 hS k

end EmbeddedContact.Ends
