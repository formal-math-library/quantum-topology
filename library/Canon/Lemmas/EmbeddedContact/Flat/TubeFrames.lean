/-
Frames in the coordinates of a contact tube.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Linearised
import Canon.Lemmas.EmbeddedContact.Flat.NarrowBounds
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.TangentPullback
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Frames in tubes

Derivatives along a frame near a closed orbit are bounded by those in the coordinates.

## Main results

* `EmbeddedContact.Flat.IsContactTube.exists_fields`: the frame in the coordinates.
* `EmbeddedContact.Flat.IsContactTube.exists_norm_frameDeriv_le`: the derivatives along it.
* `EmbeddedContact.Flat.IsContactTube.extDeriv_eq_zero`: one-forms that vanish on the orbit to the
  second order.
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Flat

open Ends (modelDeriv)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}

/-- The fields of a frame in the coordinates of a tube, and the fields of the coordinates in the
frame. -/
theorem IsContactTube.exists_fields (h : IsContactTube α T ρ Ψ H)
    (hb : ∀ p : ℝ × ℂ, ‖p.2‖ < ρ → Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p))
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ (F : Fin 3 → ℝ × ℂ → ℝ × ℂ) (L : ℝ × ℂ → ℝ × ℂ →L[ℝ] Fin 3 → ℝ), ∀ p : ℝ × ℂ, ‖p.2‖ < ρ →
      (ContDiffAt ℝ ∞ L p ∧ L (p + (T, 0)) = L p ∧
        ∀ w, modelDeriv Ψ p w = ∑ k, L p w k • e k (Ψ p)) ∧
      ∀ k, ContDiffAt ℝ ∞ (F k) p ∧ F k (p + (T, 0)) = F k p ∧
        modelDeriv Ψ p (F k p) = e k (Ψ p) := by
  have hopen : IsOpen {q : ℝ × ℂ | ‖q.2‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
  let F (k : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ := VectorField.mpullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (e k) p
  have hi (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) := Manifold.isInvertible_mfderiv_of_bijective (hb p hp)
  have hF (k : Fin 3) (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) : modelDeriv Ψ p (F k p) = e k (Ψ p) :=
    (hi p hp).self_apply_inverse _
  have hFc (k : Fin 3) (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) : ContDiffAt ℝ ∞ (F k) p :=
    contMDiffAt_vectorSpace_iff_contDiffAt.1 (ContMDiffAt.mpullback_vectorField_preimage
      (contMDiffOn_univ.1 (he.contMDiffOn k) (Ψ p)) (h.contMDiffOn.contMDiffAt (hopen.mem_nhds hp))
        (hi p hp) le_rfl)
  have hFT (k : Fin 3) (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) : F k (p + (T, 0)) = F k p := by
    have h1 : p + (T, 0) = (p.1 + (1 : ℤ) * T, p.2) := by simp [Prod.ext_iff]
    refine (hb p hp).1 ((DFunLike.congr_fun (h.modelDeriv_add_mul hp 1) _).symm.trans ?_)
    rw [h1]
    exact (hF k (p.1 + (1 : ℤ) * T, p.2) hp).trans ((congrArg
      (fun x => (e k x : EuclideanSpace ℝ (Fin 3)))
      ((h.eq_iff p (p.1 + (1 : ℤ) * T, p.2) hp hp).2 ⟨rfl, 1, rfl⟩)).symm.trans (hF k p hp).symm)
  let Λ (F : Fin 3 → ℝ × ℂ) : (Fin 3 → ℝ) →L[ℝ] ℝ × ℂ :=
    ∑ j, (ContinuousLinearMap.proj j).smulRight (F j)
  have hΛ (F : Fin 3 → ℝ × ℂ) (x : Fin 3 → ℝ) : Λ F x = ∑ j, x j • F j := by simp [Λ]
  have hΛc : ContDiff ℝ ∞ Λ := by
    refine contDiff_clm_apply_iff.2 fun x => ?_
    simp only [hΛ]
    fun_prop
  have hΛe (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) (x : Fin 3 → ℝ) :
      modelDeriv Ψ p (Λ (fun k => F k p) x) = ∑ k, x k • e k (Ψ p) := by
    rw [hΛ, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (congrArg _ (hF k p hp))
  have hΛi (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) : (Λ fun k => F k p).IsInvertible := by
    have h1 : Function.Bijective (Λ fun k => F k p) := by
      refine (Function.Bijective.of_comp_iff' (hb p hp) _).1 ?_
      convert (he.toBasisAt (mem_univ (Ψ p))).equivFun.symm.bijective using 1
      funext x
      rw [Module.Basis.equivFun_symm_apply]
      simp only [IsLocalFrameOn.toBasisAt_coe]
      exact hΛe p hp x
    exact ⟨(LinearEquiv.ofBijective (Λ fun k => F k p).toLinearMap h1).toContinuousLinearEquiv, rfl⟩
  refine ⟨F, fun p => (Λ fun k => F k p).inverse, fun p hp => ⟨⟨?_, ?_, fun w => ?_⟩, fun k =>
    ⟨hFc k p hp, hFT k p hp, hF k p hp⟩⟩⟩
  · exact (hΛi p hp).contDiffAt_map_inverse.comp p (hΛc.contDiffAt.comp p
      (contDiffAt_pi.2 fun k => hFc k p hp))
  · simp only [hFT _ p hp]
  · rw [← hΛe p hp, (hΛi p hp).self_apply_inverse]

/-- **Derivatives along the frame** in the coordinates of a tube. -/
theorem IsContactTube.exists_norm_frameDeriv_le (h : IsContactTube α T ρ Ψ H) (hT : 0 < T)
    (hb : ∀ p : ℝ × ℂ, ‖p.2‖ < ρ → Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p))
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {r : ℝ} (hr : r < ρ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∃ C, ∀ f : M → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ∀ p : ℝ × ℂ, ‖p.2‖ < r → ∀ k,
      ‖Manifold.frameDeriv e k f (Ψ p)‖ ≤ C * ‖fderiv ℝ (fun q => f (Ψ q)) p‖ ∧
      ∀ l, ‖Manifold.frameDeriv e l (Manifold.frameDeriv e k f) (Ψ p)‖ ≤
        C * (‖fderiv ℝ (fun q => f (Ψ q)) p‖ +
          ‖fderiv ℝ (fderiv ℝ fun q => f (Ψ q)) p‖) := by
  have hopen : IsOpen {q : ℝ × ℂ | ‖q.2‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨F, L, hFL⟩ := h.exists_fields hb he
  choose B hB hB' using fun k => exists_hasTubeBounds hT (fun p hp => ((hFL p hp).2 k).1)
    (fun p hp => ((hFL p hp).2 k).2.1) hr
  have hf {f : M → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ)
      (k : Fin 3) : ContDiffAt ℝ ∞ (fun q => f (Ψ q)) p ∧
        Manifold.frameDeriv e k f (Ψ p) = fderiv ℝ (fun q => f (Ψ q)) p (F k p) := by
    have h1 := h.contMDiffOn.contMDiffAt (hopen.mem_nhds hp)
    refine ⟨((hf (Ψ p)).comp p h1).contDiffAt, ?_⟩
    have h2 := mfderiv_comp p ((hf (Ψ p)).mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp))
    rw [← mfderiv_eq_fderiv]
    refine Eq.trans ?_ (DFunLike.congr_fun h2 (F k p)).symm
    exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, V) f (Ψ p)) ((hFL p hp).2 k).2.2.symm
  obtain ⟨K, hK1, hK⟩ : ∃ K, 1 ≤ K ∧ ∀ k, B k ≤ K := by
    refine ⟨1 + ∑ k, |B k|, le_add_of_nonneg_right (by positivity), fun k => ?_⟩
    have h1 := Finset.single_le_sum (f := fun k => |B k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ k)
    linarith [le_abs_self (B k)]
  refine ⟨K ^ 2, fun f hfs p hp k => ⟨?_, fun l => ?_⟩⟩
  · rw [(hf hfs (hp.trans hr) k).2, mul_comm]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (by
      gcongr
      exact (hB' k p hp).trans ((hK k).trans (le_self_pow₀ hK1 two_ne_zero)))
  · have hfk := Manifold.contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) hfs
    have h1 : ∀ᶠ q in 𝓝 p, Manifold.frameDeriv e k f (Ψ q) =
        fderiv ℝ (fun q => f (Ψ q)) q (F k q) :=
      eventually_of_mem (hopen.mem_nhds (hp.trans hr)) fun q hq => (hf hfs hq k).2
    have h2 := (((hf hfs (hp.trans hr) k).1.fderiv_right (m := ∞) le_rfl).differentiableAt
      (by simp)).hasFDerivAt.clm_apply (((hFL p (hp.trans hr)).2 k).1.differentiableAt
        (by simp)).hasFDerivAt
    rw [(hf hfk (hp.trans hr) l).2, EventuallyEq.fderiv_eq h1, h2.fderiv]
    have h3 := norm_nonneg (fderiv ℝ (fun q => f (Ψ q)) p)
    have h4 := norm_nonneg (fderiv ℝ (fderiv ℝ fun q => f (Ψ q)) p)
    have h5 : ‖fderiv ℝ (F k) p (F l p)‖ ≤ K * K :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (((hB k) p hp).2.1.trans (hK k))
        ((hB' l p hp).trans (hK l)) (norm_nonneg _) (zero_le_one.trans hK1))
    have h6 : ‖fderiv ℝ (fderiv ℝ fun q => f (Ψ q)) p (F l p) (F k p)‖ ≤
        ‖fderiv ℝ (fderiv ℝ fun q => f (Ψ q)) p‖ * K * K :=
      (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (by
        gcongr
        exacts [(hB' l p hp).trans (hK l), (hB' k p hp).trans (hK k)])
    refine (norm_add_le _ _).trans ((add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left h5 h3)) h6).trans_eq (by ring))

/-- The derivative of a one-form that vanishes on the axis to the second order. -/
theorem IsContactTube.extDeriv_eq_zero (h : IsContactTube α T ρ Ψ H)
    {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hβ : Manifold.IsSmoothForm (𝓡 3) β)
    {C δ : ℝ} (hδ : 0 < δ) (hC : ∀ p : ℝ × ℂ, ‖p.2‖ < δ → ∀ w : ℝ × ℂ,
      |β (Ψ p) fun _ => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p w| ≤ C * ‖p.2‖ ^ 2 * ‖w‖) (t : ℝ)
    (u w : ℝ × ℂ) : Manifold.extDeriv (𝓡 3) β (Ψ (t, 0))
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) u, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) w] = 0 := by
  have hopen (r : ℝ) : IsOpen {q : ℝ × ℂ | ‖q.2‖ < r} := isOpen_lt (by fun_prop) continuous_const
  let η : ℝ × ℂ → (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ := Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ β
  have h1 : η =O[𝓝 (t, 0)] fun q => ‖q - (t, 0)‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound |C| ?_
    filter_upwards [(hopen δ).mem_nhds (x := (t, 0)) (by simpa using hδ)] with q hq
    refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun m => ?_
    rw [Fin.prod_univ_one]
    have h2 : m = fun _ => m 0 := funext fun i => by fin_cases i; rfl
    refine (congrArg (fun m => ‖η q m‖) h2).trans_le ((hC q hq (m 0)).trans ?_)
    gcongr
    · exact le_abs_self C
    · rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact (congrArg norm (sub_zero q.2)).symm.trans_le (norm_snd_le (q - (t, 0)))
  have h2 : HasFDerivAt (𝕜 := ℝ) η 0 (t, 0) := h1.hasFDerivAt one_lt_two
  have h3 := Manifold.extDeriv_pullback_apply (x := (t, (0 : ℂ))) (eventually_of_mem
    ((hopen ρ).mem_nhds (by simpa using h.radius_pos)) fun q hq =>
      h.contMDiffOn.contMDiffAt ((hopen ρ).mem_nhds hq)) (hβ.differentiableWithinAt (Ψ (t, 0)))
  have h4 : Manifold.extDeriv 𝓘(ℝ, ℝ × ℂ) (M := ℝ × ℂ) η (t, 0) ![u, w] = 0 := by
    rw [Manifold.extDeriv_self, extDeriv, h2.fderiv]
    exact congrArg (fun ζ : (ℝ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ => ζ ![u, w])
      (map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ℝ × ℂ) ℝ))
  refine Eq.trans ?_ ((congrArg (fun ζ : (ℝ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ => ζ ![u, w]) h3).symm.trans h4)
  exact congrArg (Manifold.extDeriv (𝓡 3) β (Ψ (t, 0))) (funext fun i => by fin_cases i <;> rfl)

end EmbeddedContact.Flat
