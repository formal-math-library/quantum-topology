/-
Holomorphic maps between complements of coordinate hyperplanes.
-/
import Canon.Lemmas.DeligneWeight.Log.Local
import Canon.Lemmas.DeligneWeight.Log.Monomial

/-!
# Holomorphic maps and logarithmic forms

Let `g` be a holomorphic map near a point of `ℂ^d` that takes points off the hyperplanes `z_i = 0`
with `i ∈ T` to points off the hyperplanes `z_i = 0` with `i ∈ T'`.  Its components with an index in
`T'` are products of powers of coordinates and functions without zeros.  So `g` respects the vector
fields `z_i ∂/∂z_i`, and the pull-backs of logarithmic forms are logarithmic.

## Main results

* `FurtherNotions.DeligneWeight.isLogMapAt`
-/

open Topology Filter

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d d' : ℕ}

/-- The derivative of a product of powers of coordinates in the directions of the vector fields. -/
theorem exists_hasFDerivAt_prod {S T : Finset (Fin d)} (h : S ⊆ T) (a : Fin d → ℕ)
    (z : Fin d → ℂ) : ∃ D, HasFDerivAt (𝕜 := ℂ) (fun z : Fin d → ℂ => ∏ i ∈ S, z i ^ a i) D z ∧
      ∀ v, D (anchor T z v) = (∏ i ∈ S, z i ^ a i) * ∑ i ∈ S, a i * v i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simpa using hasFDerivAt_const (1 : ℂ) z, by simp⟩
  | insert i S hi ih =>
    obtain ⟨D, hD, hDv⟩ := ih ((Finset.subset_insert i S).trans h)
    have h1 := (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin d => ℂ) i z).pow (a i)
    refine ⟨_, by simpa only [Finset.prod_insert hi] using h1.fun_mul hD, fun v => ?_⟩
    have hiT : i ∈ T := h (Finset.mem_insert_self i S)
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    simp only [add_apply, smul_apply, hDv, ContinuousLinearMap.proj_apply, anchor_apply, hiT,
      if_true, smul_eq_mul, nsmul_eq_mul]
    rcases a i with _ | k
    · simp
    · simp [pow_succ]
      ring

/-- A function without zeros off the hyperplanes has a holomorphic logarithmic derivative in the
directions of the vector fields. -/
theorem exists_logDeriv (T : Finset (Fin d)) {g : (Fin d → ℂ) → ℂ} {x : Fin d → ℂ}
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ g z)
    (h0 : ∀ᶠ z in 𝓝 x, (∀ i ∈ T, z i ≠ 0) → g z ≠ 0) :
    ∃ L : (Fin d → ℂ) → (Fin d → ℂ) →L[ℂ] ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ L z ∧
      ∀ v, fderiv ℂ g z (anchor T z v) = g z * L z v := by
  classical
  set S := T.filter fun i => x i = 0 with hS
  have hadd : Tendsto (fun z => x + z) (𝓝 0) (𝓝 x) := by
    simpa using (continuous_const.add continuous_id).tendsto (0 : Fin d → ℂ) (f := fun z => x + z)
  have hsub : Tendsto (fun z => z - x) (𝓝 x) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const).tendsto x (f := fun z => z - x)
  have hT : ∀ᶠ z in 𝓝 x, ∀ i ∈ T, x i ≠ 0 → z i ≠ 0 := (Finset.eventually_all T).2 fun i _ => by
    by_cases hi : x i = 0
    · exact Eventually.of_forall fun _ h => absurd hi h
    · exact ((continuous_apply i).continuousAt.eventually_ne hi).mono fun _ h _ => h
  obtain ⟨a, u, hu, hu0, hgu⟩ := exists_eq_prod_coordinate_pow_mul S
    (g := fun z => g (x + z))
    ((hadd.eventually hg).mono fun z hz => hz.comp z (by fun_prop))
    (((hadd.eventually h0).and (hadd.eventually hT)).mono fun z hz hS => hz.1 fun i hi => by
      by_cases hx : x i = 0
      · simpa [hx] using hS i (Finset.mem_filter.2 ⟨hi, hx⟩)
      · exact hz.2 i hi hx)
  obtain ⟨U, hU, hUo, hU0⟩ :=
    eventually_nhds_iff.1 (hu.and (hu.self_of_nhds.continuousAt.eventually_ne hu0))
  have hu' := StableMappingClass.Moduli.differentiableOn_fderiv hUo fun z hz =>
    (hU z hz).1.differentiableWithinAt
  have hgx : ∀ᶠ z in 𝓝 x, g z = (∏ i ∈ S, z i ^ a i) * u (z - x) :=
    (hsub.eventually hgu).mono fun z hz => by
      rw [add_sub_cancel] at hz
      rw [hz]
      refine congrArg (· * u (z - x)) (Finset.prod_congr rfl fun i hi => ?_)
      rw [Pi.sub_apply, (Finset.mem_filter.1 hi).2, sub_zero]
  refine ⟨fun z => ∑ i ∈ S, (a i : ℂ) • ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : Fin d => ℂ) i + (u (z - x))⁻¹ • (fderiv ℂ u (z - x)).comp (anchor T z), ?_⟩
  filter_upwards [hgx.eventually_nhds, hsub.eventually (hUo.mem_nhds hU0)] with z hz hzU
  have hs : DifferentiableAt ℂ (fun z => z - x) z := by fun_prop
  obtain ⟨D, hD, hDv⟩ := exists_hasFDerivAt_prod (Finset.filter_subset (fun i => x i = 0) T) a z
  have hu1 : HasFDerivAt (fun z => u (z - x)) (fderiv ℂ u (z - x)) z :=
    (hU _ hzU).1.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
  refine ⟨?_, fun v => ?_⟩
  · refine (differentiableAt_const _).add (DifferentiableAt.smul (hu1.differentiableAt.inv
      (hU _ hzU).2) (DifferentiableAt.clm_comp ?_ (differentiable_anchor T z)))
    exact ((hu'.differentiableAt (hUo.mem_nhds hzU)).comp z hs)
  · rw [EventuallyEq.fderiv_eq hz, (hD.fun_mul hu1).fderiv, hz.self_of_nhds]
    simp only [add_apply, smul_apply, hDv, smul_eq_mul, sum_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply]
    have := (hU _ hzU).2
    field_simp
    ring

/-- **A holomorphic map respects logarithmic forms** if it takes points off the hyperplanes to
points off the hyperplanes. -/
theorem isLogMapAt {T : Finset (Fin d)} {T' : Finset (Fin d')} {g : (Fin d → ℂ) → Fin d' → ℂ}
    {x : Fin d → ℂ} (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ g z)
    (h0 : ∀ᶠ z in 𝓝 x, (∀ i ∈ T, z i ≠ 0) → ∀ i ∈ T', g z i ≠ 0) : IsLogMapAt T T' g x := by
  classical
  have key (i : Fin d') : ∃ L : (Fin d → ℂ) → (Fin d → ℂ) →L[ℂ] ℂ, ∀ᶠ z in 𝓝 x,
      DifferentiableAt ℂ L z ∧ ∀ v, (if i ∈ T' then g z i else 1) * L z v =
        fderiv ℂ g z (anchor T z v) i := by
    have hgi : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (fun z => g z i) z :=
      hg.mono fun z hz => differentiableAt_pi.1 hz i
    by_cases hi : i ∈ T'
    · obtain ⟨L, hL⟩ := exists_logDeriv T hgi (h0.mono fun z hz h => hz h i hi)
      refine ⟨L, (hL.and hg).mono fun z hz => ⟨hz.1.1, fun v => ?_⟩⟩
      rw [if_pos hi, ← hz.1.2, fderiv_apply hz.2]
      rfl
    · obtain ⟨U, hU, hUo, hx⟩ := eventually_nhds_iff.1 hgi
      have h1 := StableMappingClass.Moduli.differentiableOn_fderiv hUo fun z hz =>
        (hU z hz).differentiableWithinAt
      refine ⟨fun z => (fderiv ℂ (fun z => g z i) z).comp (anchor T z),
        ((hUo.eventually_mem hx).and hg).mono fun z hz => ⟨?_, fun v => ?_⟩⟩
      · exact (h1.differentiableAt (hUo.mem_nhds hz.1)).clm_comp (differentiable_anchor T z)
      · rw [if_neg hi, one_mul]
        exact DFunLike.congr_fun (fderiv_apply hz.2 i) (anchor T z v)
  choose L hL using key
  refine ⟨fun z => ∑ i, ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) (Fin d' → ℂ) (L i z)
    (Pi.single i 1), (hg.and ((eventually_all.2 hL).and h0)).mono fun z ⟨hg, hL, h0⟩ =>
      ⟨hg, ?_, fun v => funext fun i => ?_, h0⟩⟩
  · exact DifferentiableAt.fun_sum fun i _ =>
      ((ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) (Fin d' → ℂ)).differentiableAt.comp z
        (hL i).1).clm_apply (differentiableAt_const _)
  · rw [anchor_apply, ← (hL i).2 v]
    simp [sum_apply, Pi.single_apply]

end FurtherNotions.DeligneWeight

end
