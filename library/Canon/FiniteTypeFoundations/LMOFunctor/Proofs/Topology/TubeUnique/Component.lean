/-
One tube carried by a diffeomorphism and compared with another one.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Regularise.SoftTubes
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.Family
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.Framing

/-!
# One component carried along

A diffeomorphism of space carries the core of a tube to that of a second tube, and a field on
space deforms the framing carried along into the second framing through vectors nowhere tangent
to the core.  Then the carried tube and the second one give all that their comparison asks.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_component`
* `FiniteTypeFoundations.RelativeKirby.IsCoreAlong.fract`
-/

open Set Filter Topology Metric Function
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {K K' : ℝ × ℂ → Space} {γ v γ' v' : ℝ → Space} {T A : Set ℝ}

/-- The curve of a core over an open set of parameters has the first direction as velocity. -/
theorem IsCoreAlong.hasDerivAt (hK : IsCoreAlong γ v T K) (hT : IsOpen T) {t : ℝ} (ht : t ∈ T) :
    HasDerivAt γ (fderiv ℝ K (t, 0) (1, 0)) t := by
  refine (((hK t ht).1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))).congr_of_eventuallyEq ?_
  filter_upwards [hT.mem_nhds ht] with s hs
  exact (hK s hs).2.1.symm

/-- A core over the unit interval, continued periodically over the parameters that are not
integers. -/
theorem IsCoreAlong.fract (hK : IsCoreAlong γ v (Icc 0 1) K) :
    IsCoreAlong (fun t => γ (Int.fract t)) (fun t => v (Int.fract t))
        ((range ((↑) : ℤ → ℝ))ᶜ) (fun p => K (Int.fract p.1, p.2)) ∧
      ∀ t ∉ range ((↑) : ℤ → ℝ),
        fderiv ℝ (fun p : ℝ × ℂ => K (Int.fract p.1, p.2)) (t, 0) =
          fderiv ℝ K (Int.fract t, 0) := by
  have key : ∀ t ∉ range ((↑) : ℤ → ℝ), ∀ w,
      (fun p : ℝ × ℂ => ((Int.fract p.1, p.2) : ℝ × ℂ)) =ᶠ[𝓝 (t, w)]
        fun p => p - ((⌊t⌋ : ℝ), 0) := fun t ht w => by
    have hm : t ∈ Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1) :=
      ⟨(Int.floor_le t).lt_of_ne fun e => ht ⟨_, e⟩, Int.lt_floor_add_one t⟩
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds (show (t, w) ∈
      Prod.fst ⁻¹' Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1) from hm)] with p hp
    have e : ⌊p.1⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨hp.1.le, hp.2⟩
    exact Prod.ext (by simp [Int.fract, e]) (by simp)
  have hD : ∀ t ∉ range ((↑) : ℤ → ℝ),
      fderiv ℝ (fun p : ℝ × ℂ => K (Int.fract p.1, p.2)) (t, 0) = fderiv ℝ K (Int.fract t, 0) :=
    fun t ht => by
      refine ((key t ht 0).fun_comp K).fderiv_eq.trans ?_
      show fderiv ℝ (fun p => K (p - _)) _ = _
      rw [fderiv_comp_sub]
      simp [Int.self_sub_floor]
  refine ⟨fun t ht => ?_, hD⟩
  have hI : Int.fract t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (fract_mem_Ioo ht)
  obtain ⟨hg, hc, C, D, hC, he⟩ := hK _ hI
  refine ⟨?_, hc, C, D, hC, ?_⟩
  · have hm : Tendsto (fun p : ℝ × ℂ => p - ((⌊t⌋ : ℝ), 0)) (𝓝 (t, 0)) (𝓝 (Int.fract t, 0)) :=
      (continuous_id.sub continuous_const).tendsto' _ _ (by simp [Int.self_sub_floor])
    filter_upwards [hm.eventually hg, ((key t ht 0).fun_comp K).eventuallyEq_nhds] with p hp hp'
    exact (hp.comp p (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq hp'
  · rw [hD t ht, he]
    congr 2
    have e : (fun s => γ (Int.fract s)) =ᶠ[𝓝 t] fun s => γ (s - ⌊t⌋) := by
      filter_upwards [(key t ht 0).comp_tendsto ((continuous_id.prodMk
        continuous_const).tendsto t : Tendsto (fun s : ℝ => ((s, 0) : ℝ × ℂ)) (𝓝 t) _)] with s hs
      simpa using congrArg (fun q : ℝ × ℂ => γ q.1) hs
    rw [e.deriv_eq, deriv_comp_sub_const]
    rfl

/-- Reflecting the discs composes the differential along the core with the reflection. -/
theorem fderiv_comp_reflect {F : ℝ × ℂ → Space} (ρ : ℂ ≃ₗᵢ[ℝ] ℂ) {t : ℝ}
    (hF : DifferentiableAt ℝ F (t, 0)) :
    fderiv ℝ (fun p : ℝ × ℂ => F (p.1, ρ p.2)) (t, 0) =
      (fderiv ℝ F (t, 0)).comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((ρ.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) := by
  let L := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((ρ.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hF' : HasFDerivAt F (fderiv ℝ F (t, 0)) (L (t, 0)) := by
    simpa [L] using hF.hasFDerivAt
  exact (hF'.comp (t, 0) L.hasFDerivAt).fderiv

/-- **The data of one component for the comparison.** -/
theorem exists_component (hT : IsOpen T) (hA : IsOpen A) (hTA : Tᶜ ⊆ A)
    (hT1 : ∀ t, t + 1 ∈ T ↔ t ∈ T) (hK : IsCoreAlong γ v T K)
    (hKb : ∀ t ∈ T, Bijective (fderiv ℝ K (t, 0))) (hK' : IsCoreAlong γ' v' T K')
    (hK'b : ∀ t ∈ T, Bijective (fderiv ℝ K' (t, 0)))
    (hper : ∀ t ∈ T, fderiv ℝ K' (t + 1, 0) = fderiv ℝ K' (t, 0)) (hv : ContinuousOn v T)
    (hγ1 : ∀ t ∈ T, γ (t + 1) = γ t) (hv1 : ∀ t ∈ T, v (t + 1) = v t)
    (hγ'1 : ∀ t ∈ T, γ' (t + 1) = γ' t) {φ : ℝ → ℝ} (hφ : TangleB.IsIncrDiffeo φ)
    (hφ1 : ∀ t, φ (t + 1) = φ t + 1) (hφT : ∀ t ∈ T, φ t ∈ T) {G : Space → Space}
    (hG : ContDiff ℝ ∞ G) (hGb : ∀ y, Bijective (fderiv ℝ G y))
    (hG0 : ∀ t ∈ T, G (γ t) = γ' (φ t)) {U : ℝ × Space → Space} (hU : Continuous U)
    (hU1 : ∀ t ∈ T, fderiv ℝ G (γ t) (v t) + U (1, γ' (φ t)) = v' (φ t))
    (hU0 : ∀ t ∈ T, U (0, γ' (φ t)) = 0)
    (hUne : ∀ s, ∀ t ∈ T, ∀ r : ℝ,
      fderiv ℝ G (γ t) (v t) + U (s, γ' (φ t)) ≠ r • deriv γ' (φ t))
    (hUA : ∀ t ∈ A ∩ T, ∀ s, U (s, γ' (φ t)) = 0) {ρ : ℂ ≃ₗᵢ[ℝ] ℂ} (hρ : ρ 1 = 1)
    {F : ℝ × ℂ → Space} (hF : ∀ p, F p = G (K (p.1, ρ p.2))) :
    (∀ t ∈ T, ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ F p) ∧
      ContinuousOn (fun t => frameDet (fderiv ℝ F (t, 0)) (fderiv ℝ K' (φ t, 0))) T ∧
      (∀ t ∈ T, frameDet (fderiv ℝ F (t, 0)) (fderiv ℝ K' (φ t, 0)) ≠ 0) ∧
      ∃ Z : ℝ → ℝ → ℂ, ContinuousOn (uncurry Z) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
        (∀ u t, u ∈ Icc (0 : ℝ) 1 → Z u t ≠ 0) ∧ (∀ u, Periodic (Z u) 1) ∧
        (∀ t, ∃ c : ℝ, 0 < c ∧ Z 0 t = c) ∧
        (∀ t ∈ T, ∃ c : ℝ, 0 < c ∧ Z 1 t =
          c • ((fderiv ℝ K' (φ t, 0)).inverse (fderiv ℝ F (t, 0) (0, 1))).2) ∧
        ∀ t ∈ A, ∀ u ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧ Z u t = c := by
  obtain rfl : F = fun p => G (K (p.1, ρ p.2)) := funext hF
  set L := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((ρ.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) with hL
  set F : ℝ × ℂ → Space := fun p => G (K (p.1, ρ p.2)) with hFdef
  have hLb : Bijective L := (Prod.map_bijective (f := id) (g := ρ)).2 ⟨bijective_id, ρ.bijective⟩
  have hd : ∀ t ∈ T, ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ F p := fun t ht => by
    have hm : Tendsto L (𝓝 (t, 0)) (𝓝 (t, 0)) := L.continuous.tendsto' _ _ (by simp [L])
    filter_upwards [hm.eventually (hK t ht).1] with p hp
    exact hG.contDiffAt.comp p (hp.comp p L.contDiff.contDiffAt)
  -- the differential of the carried tube
  have hDF : ∀ t ∈ T, fderiv ℝ F (t, 0) =
      (fderiv ℝ G (γ t)).comp ((fderiv ℝ K (t, 0)).comp L) := fun t ht => by
    have hKd : DifferentiableAt ℝ K (t, 0) := (hK t ht).1.self_of_nhds.differentiableAt (by simp)
    have h1 : fderiv ℝ (G ∘ fun p : ℝ × ℂ => K (p.1, ρ p.2)) (t, 0) = _ :=
      fderiv_comp (t, 0) ((hG.differentiable (by simp)) _)
        ((show DifferentiableAt ℝ K (L (t, 0)) by simpa [L] using hKd).comp (t, 0)
          L.differentiableAt)
    rw [fderiv_comp_reflect ρ hKd, map_zero, (hK t ht).2.1] at h1
    exact h1
  have hbij : ∀ t ∈ T, Bijective (fderiv ℝ F (t, 0)) := fun t ht => by
    rw [hDF t ht]
    exact (hGb _).comp ((hKb t ht).comp hLb)
  have hvel : ∀ t ∈ T, fderiv ℝ G (γ t) (fderiv ℝ K (t, 0) (1, 0)) =
      deriv φ t • fderiv ℝ K' (φ t, 0) (1, 0) := fun t ht => by
    have h1 : HasDerivAt (fun s => G (γ s)) (fderiv ℝ G (γ t) (fderiv ℝ K (t, 0) (1, 0))) t :=
      ((hG.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (hK.hasDerivAt hT ht)
    refine h1.unique (((hK'.hasDerivAt hT (hφT t ht)).scomp t
      (hφ.hasDerivAt t)).congr_of_eventuallyEq ?_)
    filter_upwards [hT.mem_nhds ht] with s hs using hG0 s hs
  refine ⟨hd, continuousOn_frameDet hd (fun t ht => ⟨(hK' t ht).1, hK'b t ht⟩) hφ.contDiff.continuous
    hφT, fun t ht => ?_, ?_⟩
  · refine frameDet_ne_zero (hbij t ht) (hK'b _ (hφT t ht)) (hφ.deriv_pos t).ne' ?_
    rw [hDF t ht, ← hvel t ht]
    simp [L]
  refine exists_framing_homotopy (W := fun u t => fderiv ℝ G (γ t) (v t) + U (1 - u, γ' (φ t)))
    hT hA hTA hT1 hφ.contDiff.continuous hφ1 hφT (fun t ht => ⟨(hK' t ht).1, hK'b t ht⟩) hper
    ?_ (fun u t ht => ?_) (fun u _ t ht r => ?_) (fun t ht => ?_) (fun t ht => ?_)
    fun t ht u _ => ?_
  · have hγc : ContinuousOn γ T := fun t ht =>
      (hK.hasDerivAt hT ht).continuousAt.continuousWithinAt
    have hγ'c : ContinuousOn γ' T := fun t ht =>
      (hK'.hasDerivAt hT ht).continuousAt.continuousWithinAt
    refine ((((hG.continuous_fderiv (by simp)).comp_continuousOn hγc).clm_apply hv).comp
      continuousOn_snd fun p hp => hp.2).add (hU.comp_continuousOn ?_)
    exact (continuous_const.sub continuous_fst).continuousOn.prodMk
      (hγ'c.comp (hφ.contDiff.continuous.comp continuous_snd).continuousOn fun p hp => hφT _ hp.2)
  · rw [hγ1 t ht, hv1 t ht, hφ1, hγ'1 _ (hφT t ht)]
  · rw [← (hK'.hasDerivAt hT (hφT t ht)).deriv]
    exact hUne _ t ht r
  · obtain ⟨C, D, hC, e⟩ := (hK' _ (hφT t ht)).2.2
    refine ⟨C, D, hC, e.trans ?_⟩
    rw [sub_zero, hU1 t ht, (hK'.hasDerivAt hT (hφT t ht)).deriv]
  · obtain ⟨C, D, hC, e⟩ := (hK t ht).2.2
    refine ⟨C, D * deriv φ t, hC, ?_⟩
    have e1 : L (0, 1) = (0, 1) := by simp [L, hρ]
    rw [hDF t ht, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e1, e,
      map_add, map_smul, map_smul, (hK.hasDerivAt hT ht).deriv, hvel t ht, smul_smul, sub_self,
      hU0 t ht, add_zero]
  · rw [hUA t ht, hUA t ht]

end FiniteTypeFoundations.RelativeKirby

end
