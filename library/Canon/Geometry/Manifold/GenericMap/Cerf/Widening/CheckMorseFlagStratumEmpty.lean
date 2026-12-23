import Canon.Geometry.Manifold.GenericMap.Cerf
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

open Set Manifold Manifold.JetSpace
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.CerfMorseFlagRecord

/-- For a domain modelled on `ℝ³` and the target `ℝ³`, no `2`-jet lies in `S_[011],[101]`: the
conditions `c = 1` (the second derivative vanishes on `K₁`) and `b = 0` (it pairs `K₁` with `K₂`
nontrivially) force the symmetric form on the plane `K₂` to be nondegenerate, so `a = 0`.
See more: Schommer-Pries, thesis, §1.2.6, Table 1.2, pp. 27-30 (auxiliary: a record on
`morseFlagStratum`; the emptiness is not claimed to be printed there).
Catalogue: qt-con-refined-thom-boardman-stratification-of-j-x-i-r-x-i-via-the. -/
theorem morseFlagStratum_one_zero_one_eq_empty {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (Fin 3 → ℝ) H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] :
    (morseFlagStratum 1 0 1 : Set (JetSpace I 𝓘(ℝ, Fin 3 → ℝ) M (Fin 3 → ℝ) 2)) = ∅ := by
  refine eq_empty_of_forall_notMem fun σ hσ => ?_
  have htr : ∀ τ : JetSpace I 𝓘(ℝ, Fin 3 → ℝ) M (Fin 3 → ℝ) 2,
      differential le_rfl (truncate one_le_two τ) = differential one_le_two τ := fun τ => by
    induction τ using Quotient.ind; rfl
  have hswap : ∀ x y : Fin 3 → ℝ,
      iteratedDerivative 2 le_rfl σ ![x, y] = iteratedDerivative 2 le_rfl σ ![y, x] := by
    intro x y
    induction σ using Quotient.inductionOn with
    | h p =>
      obtain ⟨z, f⟩ := p
      show iteratedFDerivWithin ℝ 2 (writtenInExtChartAt I 𝓘(ℝ, Fin 3 → ℝ) z f) (range I)
          (extChartAt I z z) ![x, y] =
        iteratedFDerivWithin ℝ 2 (writtenInExtChartAt I 𝓘(ℝ, Fin 3 → ℝ) z f) (range I)
          (extChartAt I z z) ![y, x]
      have hz : extChartAt I z z ∈ range I :=
        extChartAt_target_subset_range z (mem_extChartAt_target z)
      have hf : ContDiffWithinAt ℝ ∞ (writtenInExtChartAt I 𝓘(ℝ, Fin 3 → ℝ) z f) (range I)
          (extChartAt I z z) := (contMDiffAt_iff.mp (f.contMDiff z)).2
      have hn : minSmoothness ℝ 2 ≤ ∞ := by
        rw [minSmoothness_of_isRCLikeNormedField]
        show ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
        exact WithTop.coe_le_coe.mpr le_top
      have hsymm := (isSymmSndFDerivWithinAt_iff_iteratedFDerivWithin I.uniqueDiffOn hz).mp
        (hf.isSymmSndFDerivWithinAt hn I.uniqueDiffOn (I.range_subset_closure_interior hz) hz)
      have h := congrArg (fun D => D ![y, x]) hsymm
      rw [← h, ContinuousMultilinearMap.domDomCongr_apply]
      congr 1
      funext i
      fin_cases i <;> rfl
  obtain ⟨⟨⟨-, hP⟩, hT⟩, ha, hb, hc⟩ := hσ
  have hd : Module.finrank ℝ (LinearMap.range
      (differential one_le_two σ : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)) = 2 := by
    have h : Module.finrank ℝ (LinearMap.range (differential le_rfl (truncate one_le_two σ) :
        (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)) + 1 =
          min (Module.finrank ℝ (Fin 3 → ℝ)) (Module.finrank ℝ (Fin 3 → ℝ)) := hT
    rw [htr, Module.finrank_fin_fun ℝ, min_self] at h
    omega
  have hP1 : Module.finrank ℝ (LinearMap.range ((ContinuousLinearMap.pi fun i : Fin 2 =>
      ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp
        (differential one_le_two σ) : (Fin 3 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)) = 1 := by
    have h : Module.finrank ℝ (LinearMap.range ((ContinuousLinearMap.pi fun i : Fin 2 =>
        ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp
          (differential le_rfl (truncate one_le_two σ)) : (Fin 3 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)) + 1 =
          min (Module.finrank ℝ (Fin 3 → ℝ)) (Module.finrank ℝ (Fin 2 → ℝ)) := hP
    rw [htr, Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ,
      show min 3 2 = 2 from rfl] at h
    omega
  have hL : Module.finrank ℝ (Cokernel one_le_two σ) = 1 := by
    have h := Submodule.finrank_quotient_add_finrank (LinearMap.range
      (differential one_le_two σ : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ))
    rw [hd, Module.finrank_fin_fun ℝ] at h
    change Module.finrank ℝ ((Fin 3 → ℝ) ⧸ LinearMap.range
      (differential one_le_two σ : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)) = 1
    omega
  have hK1 : Module.finrank ℝ (kernel one_le_two σ) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker
      (differential one_le_two σ : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)
    rw [hd, Module.finrank_fin_fun ℝ] at h
    change Module.finrank ℝ (LinearMap.ker
      (differential one_le_two σ : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)) = 1
    omega
  have hK2 : Module.finrank ℝ (LinearMap.ker ((ContinuousLinearMap.pi fun i : Fin 2 =>
      ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp
        (differential one_le_two σ) : (Fin 3 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker ((ContinuousLinearMap.pi fun i : Fin 2 =>
      ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp
        (differential one_le_two σ) : (Fin 3 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)
    rw [hP1, Module.finrank_fin_fun ℝ] at h
    omega
  have hle : kernel one_le_two σ ≤ LinearMap.ker ((ContinuousLinearMap.pi fun i : Fin 2 =>
      ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp
        (differential one_le_two σ) : (Fin 3 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) := by
    intro x hx
    have hx' : differential one_le_two σ x = 0 := hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hx',
      map_zero]
  have core : ∀ K₁ K₂ : Submodule ℝ (Fin 3 → ℝ), K₁ ≤ K₂ → Module.finrank ℝ K₂ = 2 →
      Module.finrank ℝ K₁ = 1 →
      secondDerivativeOn K₂ K₂ σ ∈
        LinearMap.corankLocus ℝ K₂ (K₂ →ₗ[ℝ] Cokernel one_le_two σ) 1 →
      secondDerivativeOn K₂ K₁ σ ∈
        LinearMap.corankLocus ℝ K₂ (K₁ →ₗ[ℝ] Cokernel one_le_two σ) 0 →
      secondDerivativeOn K₁ K₁ σ ∈
        LinearMap.corankLocus ℝ K₁ (K₁ →ₗ[ℝ] Cokernel one_le_two σ) 1 → False := by
    intro K₁ K₂ hle h2 h1 ha hb hc
    have hHom1 : Module.finrank ℝ (K₁ →ₗ[ℝ] Cokernel one_le_two σ) = 1 := by
      rw [Module.finrank_linearMap, h1, hL]
    have hHom2 : Module.finrank ℝ (K₂ →ₗ[ℝ] Cokernel one_le_two σ) = 2 := by
      rw [Module.finrank_linearMap, h2, hL]
    have hc' : Module.finrank ℝ (LinearMap.range (secondDerivativeOn K₁ K₁ σ)) + 1 =
        min (Module.finrank ℝ K₁) (Module.finrank ℝ (K₁ →ₗ[ℝ] Cokernel one_le_two σ)) := hc
    rw [h1, hHom1, min_self] at hc'
    have hc0 : secondDerivativeOn K₁ K₁ σ = 0 := by
      rw [← LinearMap.range_eq_bot]
      exact Submodule.finrank_eq_zero.1 (by omega)
    have hb' : Module.finrank ℝ (LinearMap.range (secondDerivativeOn K₂ K₁ σ)) + 0 =
        min (Module.finrank ℝ K₂) (Module.finrank ℝ (K₁ →ₗ[ℝ] Cokernel one_le_two σ)) := hb
    rw [h2, hHom1, show min 2 1 = 1 from rfl] at hb'
    obtain ⟨u, k, huk⟩ : ∃ (u : K₂) (k : K₁), secondDerivativeOn K₂ K₁ σ u k ≠ 0 := by
      by_contra hno
      have h0 : secondDerivativeOn K₂ K₁ σ = 0 :=
        LinearMap.ext fun u => LinearMap.ext fun k => not_not.1 fun h => hno ⟨u, k, h⟩
      rw [h0, LinearMap.range_zero, finrank_bot] at hb'
      omega
    have ha' : Module.finrank ℝ (LinearMap.range (secondDerivativeOn K₂ K₂ σ)) + 1 =
        min (Module.finrank ℝ K₂) (Module.finrank ℝ (K₂ →ₗ[ℝ] Cokernel one_le_two σ)) := ha
    rw [h2, hHom2, min_self] at ha'
    have hker := LinearMap.finrank_range_add_finrank_ker (secondDerivativeOn K₂ K₂ σ)
    rw [h2] at hker
    have hne : LinearMap.ker (secondDerivativeOn K₂ K₂ σ) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker
      omega
    obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hk0 : (k : Fin 3 → ℝ) ≠ 0 := by
      intro h0
      apply huk
      rw [show k = 0 from Subtype.ext h0, map_zero]
    let kk : K₂ := ⟨k, hle k.2⟩
    let lam : K₂ →ₗ[ℝ] Cokernel one_le_two σ := (secondDerivativeOn K₂ K₁ σ).flip k
    have hlk : lam kk = 0 := by
      have e : lam kk = secondDerivativeOn K₁ K₁ σ k k := rfl
      rw [e, hc0, LinearMap.zero_apply, LinearMap.zero_apply]
    have hlφ : lam φ = 0 := by
      have e : lam φ = secondDerivativeOn K₂ K₂ σ φ kk := rfl
      rw [e, LinearMap.mem_ker.1 hφ, LinearMap.zero_apply]
    have hrl := LinearMap.finrank_range_add_finrank_ker lam
    rw [h2] at hrl
    have hr1 : Module.finrank ℝ (LinearMap.range lam) ≤ 1 :=
      (Submodule.finrank_le _).trans hL.le
    have hr0 : Module.finrank ℝ (LinearMap.range lam) ≠ 0 := by
      intro h0
      have hu := LinearMap.mem_range_self lam u
      rw [Submodule.finrank_eq_zero.1 h0] at hu
      exact huk ((Submodule.mem_bot ℝ).1 hu)
    have hk1 : Module.finrank ℝ (LinearMap.ker lam) = 1 := by omega
    have hkk0 : (⟨kk, LinearMap.mem_ker.2 hlk⟩ : LinearMap.ker lam) ≠ 0 := by
      intro h0
      exact hk0 (congrArg (fun z : LinearMap.ker lam => ((z : K₂) : Fin 3 → ℝ)) h0)
    have hone := finrank_eq_one_iff_of_nonzero' (K := ℝ) (V := LinearMap.ker lam)
      ⟨kk, LinearMap.mem_ker.2 hlk⟩ hkk0
    obtain ⟨c, hcφ⟩ := hone.1 hk1 ⟨φ, LinearMap.mem_ker.2 hlφ⟩
    have hφeq : c • kk = φ := congrArg Subtype.val hcφ
    have hsw : secondDerivativeOn K₂ K₂ σ kk u = secondDerivativeOn K₂ K₁ σ u k :=
      congrArg (Submodule.mkQ (LinearMap.range
        (differential one_le_two σ : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)))
        (hswap (k : Fin 3 → ℝ) (u : Fin 3 → ℝ))
    have hzero : secondDerivativeOn K₂ K₂ σ φ u = 0 := by
      rw [LinearMap.mem_ker.1 hφ, LinearMap.zero_apply]
    rw [← hφeq, map_smul, LinearMap.smul_apply, hsw] at hzero
    rcases smul_eq_zero.1 hzero with hc0' | h'
    · exact hφ0 (by rw [← hφeq, hc0', zero_smul])
    · exact huk h'
  exact core _ _ hle hK2 hK1 ha hb hc

end Manifold.CerfMorseFlagRecord
