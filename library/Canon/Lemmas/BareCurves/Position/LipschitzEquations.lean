/-
Lipschitz functions on the solutions of regular equations.
-/
import Canon.Lemmas.BareCurves.Position.LipschitzValues
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Values of Lipschitz functions on solutions

The solutions of regular equations form a manifold.  If a Lipschitz function has as many components
as this manifold has dimensions, then for almost all values it is differentiable along the manifold
where it takes the value, with an invertible derivative.

## Main result

* `BareCurves.ae_exists_isLittleO`
-/

open Asymptotics Filter Function MeasureTheory Module Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {B V P L K : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [NormedAddCommGroup K] [NormedSpace ℝ K] {U : Set V} {y : V → P}

/-- A Lipschitz function of a map does not move where the map does not move. -/
private theorem apply_eq_zero (hU : IsOpen U) (hy : LocallyLipschitzOn U y) {f : K → V} {t : K}
    (ht : f t ∈ U) {D : K →L[ℝ] V} (hD : HasFDerivAt f D t) {C : K →L[ℝ] P}
    (hC : HasFDerivAt (fun t => y (f t)) C t) {s : K} (hs : D s = 0) : C s = 0 := by
  have h1 : HasDerivAt (fun r : ℝ => t + r • s) s 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add t
  have h2 : HasDerivAt (fun r : ℝ => y (f (t + r • s))) (C s) 0 :=
    hC.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have h3 : HasDerivAt (fun r : ℝ => f (t + r • s)) 0 0 :=
    hs ▸ hD.comp_hasDerivAt_of_eq 0 h1 (by simp)
  obtain ⟨k, S, hS, hk⟩ := hy ht
  rw [hU.nhdsWithin_eq ht] at hS
  have h4 : (fun r : ℝ => y (f (t + r • s)) - y (f t)) =O[𝓝 0]
      fun r => f (t + r • s) - f t := by
    have h5 : Tendsto (fun r : ℝ => f (t + r • s)) (𝓝 0) (𝓝 (f t)) := by
      simpa using h3.continuousAt.tendsto
    refine .of_bound k ((h5.eventually hS).mono fun r hr => ?_)
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact hk.dist_le_mul _ hr _ (mem_of_mem_nhds hS)
  refine h2.unique (hasDerivAt_iff_isLittleO.2 ?_)
  have h5 := hasDerivAt_iff_isLittleO.1 h3
  simp only [zero_smul, add_zero, smul_zero, sub_zero] at h5 ⊢
  exact h4.trans_isLittleO h5

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ L] [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]

/-- **Lipschitz functions on the solutions of regular equations** have an invertible derivative
there for almost all values. -/
theorem ae_exists_isLittleO (hU : IsOpen U) (hy : LocallyLipschitzOn U y) (p : B →L[ℝ] V)
    {G : B → L} {x₀ : B} (hx₀ : p x₀ ∈ U) (hG : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ G x)
    (hs : Surjective (fderiv ℝ G x₀)) (hd : finrank ℝ B = finrank ℝ L + finrank ℝ P) :
    ∃ W ∈ 𝓝 x₀, ∀ᵐ c ∂μ, ∀ x ∈ W, G x = 0 → y (p x) = c → ∃ A : V →L[ℝ] P, Surjective A ∧
      (∀ b, fderiv ℝ G x b = 0 → A (p b) = 0 → p b = 0) ∧
        (fun x' => y (p x') - y (p x) - A (p x' - p x)) =o[𝓝[{x' | G x' = 0}] x]
          fun x' => p x' - p x := by
  let K := LinearMap.ker (fderiv ℝ G x₀ : B →ₗ[ℝ] L)
  obtain ⟨π', hπ'⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  let π : B →L[ℝ] K := π'.toContinuousLinearMap
  have hπ (b : K) : π b = b := congrArg (fun f => f b) hπ'
  have hK : finrank ℝ K = finrank ℝ P := by
    have h1 : finrank ℝ (LinearMap.range (fderiv ℝ G x₀ : B →ₗ[ℝ] L)) + finrank ℝ K = finrank ℝ B :=
      (fderiv ℝ G x₀ : B →ₗ[ℝ] L).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hs, finrank_top] at h1
    omega
  have hΦ : Injective ((fderiv ℝ G x₀).prod π) := by
    refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    have h1 : fderiv ℝ G x₀ b = 0 := congrArg Prod.fst hb
    have h2 : π b = 0 := congrArg Prod.snd hb
    exact congrArg Subtype.val ((hπ ⟨b, h1⟩).symm.trans h2)
  let e₀ : B ≃L[ℝ] L × K := (LinearEquiv.ofInjectiveOfFinrankEq
    ((fderiv ℝ G x₀).prod π : B →ₗ[ℝ] L × K) hΦ (by
      rw [finrank_prod, hK, hd])).toContinuousLinearEquiv
  have he₀ : (fderiv ℝ G x₀).prod π = (e₀ : B →L[ℝ] L × K) := rfl
  have hF {x : B} (hx : ContDiffAt ℝ ∞ G x) :
      HasStrictFDerivAt (fun x => (G x, π x)) ((fderiv ℝ G x).prod π) x :=
    (hx.hasStrictFDerivAt (by simp)).prodMk π.hasStrictFDerivAt
  have hF₀ : HasStrictFDerivAt (fun x => (G x, π x)) (e₀ : B →L[ℝ] L × K) x₀ := hF hG.self_of_nhds
  let e := hF₀.toOpenPartialHomeomorph
  have he (x : B) : e x = (G x, π x) := rfl
  let N : Set B := {x | p x ∈ U ∧ ContDiffAt ℝ ∞ G x ∧
    ∃ e' : B ≃L[ℝ] L × K, (e' : B →L[ℝ] L × K) = (fderiv ℝ G x).prod π}
  have hN : N ∈ 𝓝 x₀ := by
    have h1 : ContinuousAt (fun x => (fderiv ℝ G x).prod π) x₀ :=
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp (f := fun x => (fderiv ℝ G x, π))
        ((hG.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt.prodMk continuousAt_const)
    filter_upwards [p.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hx₀), hG,
      h1.preimage_mem_nhds (he₀ ▸ e₀.nhds)] with x h2 h3 h4
    exact ⟨h2, h3, h4⟩
  let W : Set B := e.source ∩ interior N
  have hWo : IsOpen W := e.open_source.inter isOpen_interior
  have hW : W ∈ 𝓝 x₀ := inter_mem (e.open_source.mem_nhds
    (hF₀.mem_toOpenPartialHomeomorph_source)) (interior_mem_nhds.2 hN)
  let O : Set K := {t | ((0 : L), t) ∈ e.target ∩ e.symm ⁻¹' W}
  have hO : IsOpen O := (e.symm.isOpen_inter_preimage hWo).preimage (by fun_prop)
  let ψ (t : K) : B := e.symm (0, t)
  have hψ {t : K} (ht : t ∈ O) {e' : B ≃L[ℝ] L × K}
      (he' : (e' : B →L[ℝ] L × K) = (fderiv ℝ G (ψ t)).prod π) :
      HasStrictFDerivAt (fun t => p (ψ t))
        (p ∘L (e'.symm : L × K →L[ℝ] B) ∘L .inr ℝ L K) t := by
    have h1 := e.hasStrictFDerivAt_symm ht.1 (f' := e') (he' ▸ hF (interior_subset ht.2.2).2.1)
    exact p.hasStrictFDerivAt.comp t (h1.comp t (ContinuousLinearMap.inr ℝ L K).hasStrictFDerivAt)
  have hY : LocallyLipschitzOn O fun t => y (p (ψ t)) := fun t ht => by
    obtain ⟨htU, -, e', he'⟩ := interior_subset ht.2.2
    obtain ⟨k, S, hS, hk⟩ := hy htU
    rw [hU.nhdsWithin_eq htU] at hS
    obtain ⟨k', S', hS', hk'⟩ := (hψ ht he').exists_lipschitzOnWith
    exact ⟨k * k', _, mem_nhdsWithin_of_mem_nhds (inter_mem hS'
      ((hψ ht he').continuousAt.preimage_mem_nhds hS)),
      hk.comp (hk'.mono inter_subset_left) fun t ht => ht.2⟩
  refine ⟨W, hW, (ae_forall_exists_hasFDerivAt μ hO hY hK).mono ?_⟩
  rintro c hc x hx hGx hxc
  have key {x : B} (hx : x ∈ W) (hGx : G x = 0) : π x ∈ O ∧ ψ (π x) = x := by
    have h1 : e x = (0, π x) := by rw [he, hGx]
    have h2 : e.symm (0, π x) = x := h1 ▸ e.left_inv hx.1
    exact ⟨⟨h1 ▸ e.map_source hx.1, (congrArg (· ∈ W) h2).mpr hx⟩, h2⟩
  obtain ⟨ht, hψx⟩ := key hx hGx
  obtain ⟨C, hC⟩ := hc (π x) ht ((congrArg (fun x => y (p x)) hψx).trans hxc)
  obtain ⟨hxU, hxG, e', he'⟩ := interior_subset hx.2
  have hD := (hψ ht (hψx.symm ▸ he')).hasFDerivAt
  set D : K →L[ℝ] V := p ∘L (e'.symm : L × K →L[ℝ] B) ∘L .inr ℝ L K with hD'
  have hDi : Injective D := (injective_iff_map_eq_zero _).2 fun s hs =>
    (map_eq_zero_iff C C.injective).1
      (apply_eq_zero hU hy (f := fun t => p (ψ t)) (hψx.symm ▸ hxU) hD hC hs)
  obtain ⟨R', hR'⟩ := (D : K →ₗ[ℝ] V).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hDi)
  let R : V →L[ℝ] K := R'.toContinuousLinearMap
  have hR (s : K) : R (D s) = s := congrArg (fun f => f s) hR'
  refine ⟨(C : K →L[ℝ] P) ∘L R, fun q => ⟨D (C.symm q), by simp [hR]⟩, fun b hb hbR => ?_, ?_⟩
  · have h1 : e' b = (0, π b) := by
      rw [← hb]
      exact congrArg (fun f : B →L[ℝ] L × K => f b) he'
    have h2 : D (π b) = p b := congrArg p ((congrArg e'.symm h1.symm).trans (e'.symm_apply_apply b))
    have h3 : C (R (p b)) = 0 := hbR
    rw [← h2, hR, map_eq_zero_iff C C.injective] at h3
    rw [← h2, h3, map_zero]
  · have h0 : ∀ᶠ x' in 𝓝[{x' | G x' = 0}] x, ψ (π x') = x' :=
      eventually_nhdsWithin_iff.2 ((hWo.eventually_mem hx).mono fun x' h1 h2 => (key h1 h2).2)
    have hl : Tendsto π (𝓝[{x' | G x' = 0}] x) (𝓝 (π x)) :=
      π.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : (fun x' => y (p x') - y (p x) - C (π x' - π x)) =o[𝓝[{x' | G x' = 0}] x]
        fun x' => π x' - π x := (hC.isLittleO.comp_tendsto hl).congr' (h0.mono fun x' h => by
      simp [h, hψx]) .rfl
    have h2 : (fun x' => p x' - p x - D (π x' - π x)) =o[𝓝[{x' | G x' = 0}] x]
        fun x' => π x' - π x := (hD.isLittleO.comp_tendsto hl).congr' (h0.mono fun x' h => by
      simp [h, hψx]) .rfl
    have h3 : (fun x' => R (p x' - p x) - (π x' - π x)) =o[𝓝[{x' | G x' = 0}] x]
        fun x' => π x' - π x := ((R.isBigO_comp _ _).trans_isLittleO h2).congr_left fun x' => by
      rw [map_sub R, hR]
    have h4 : (fun x' => π x' - π x) =O[𝓝[{x' | G x' = 0}] x] fun x' => p x' - p x :=
      h3.right_isBigO_add.trans ((R.isBigO_comp (fun x' => p x' - p x) _).congr_left fun x' =>
        (sub_add_cancel _ _).symm)
    refine ((h1.sub (((C : K →L[ℝ] P).isBigO_comp _ _).trans_isLittleO h3)).trans_isBigO
      h4).congr_left fun x' => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_sub]
    abel

end BareCurves
