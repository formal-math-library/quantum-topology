/-
Parameters at which a family of linear maps keeps the dimension of its kernel.
-/
import Canon.Lemmas.Goldman.Ergodicity.FixedNullTools
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The rank stratum through a point where the kernel moves

Let linear maps depend smoothly on parameters, let `η` be in the kernel at a parameter, and let a
derivative of the image of `η` leave the range there.  Then near that parameter the parameters
with at least as large a kernel form a null set: they satisfy one regular equation.

## Main results

* `Goldman.CompactErgodicity.exists_nhds_measure_finrank_ker_le`
-/

open Filter Function MeasureTheory Module Set
open scoped ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The stratum of constant rank is null** near a parameter where the derivative moves a vector
of the kernel out of the range. -/
theorem exists_nhds_measure_finrank_ker_le {M : P → E →L[ℝ] F} {x : P}
    (hM : ContDiffAt ℝ ∞ M x) {η : E} (hη : M x η = 0) {v : P}
    (hv : fderiv ℝ M x v η ∉ LinearMap.range (M x).toLinearMap) :
    ∃ N ∈ 𝓝 x, ∀ μ : Measure P, μ.IsAddHaarMeasure → μ {y ∈ N |
      finrank ℝ (LinearMap.ker (M x).toLinearMap) ≤
        finrank ℝ (LinearMap.ker (M y).toLinearMap)} = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.ker (M x).toLinearMap)
  let f : U →ₗ[ℝ] F := (M x).toLinearMap ∘ₗ U.subtype
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.2 fun u hu =>
    Subtype.ext (Submodule.disjoint_def.1 hU.disjoint _ hu u.2)
  obtain ⟨p, hp⟩ := f.exists_leftInverse_of_injective hf
  let Φ : F →L[ℝ] U := LinearMap.toContinuousLinearMap p
  let T : P → U →L[ℝ] U := fun y => Φ ∘L M y ∘L U.subtypeL
  have hT : ContDiffAt ℝ ∞ T x := contDiffAt_const.clm_comp (hM.clm_comp contDiffAt_const)
  have hTx : T x = 1 := ContinuousLinearMap.ext fun u => LinearMap.congr_fun hp u
  -- the corrected vector and its image
  let ξ : P → E := fun y => η - U.subtypeL (Ring.inverse (T y) (Φ (M y η)))
  have hη' : ContDiffAt ℝ ∞ (fun y => M y η) x := hM.clm_apply contDiffAt_const
  have hinv : ContDiffAt ℝ ∞ (fun y => Ring.inverse (T y)) x := by
    have h : ContDiffAt ℝ ∞ Ring.inverse (T x) := by
      have : CompleteSpace U := FiniteDimensional.complete ℝ U
      rw [hTx]
      simpa using contDiffAt_ringInverse ℝ (R := U →L[ℝ] U) (n := ∞) 1
    exact h.comp x hT
  have hξ : ContDiffAt ℝ ∞ ξ x :=
    contDiffAt_const.sub (U.subtypeL.contDiff.contDiffAt.comp x
      (hinv.clm_apply (Φ.contDiff.contDiffAt.comp x hη')))
  have hξx : ξ x = η := by simp [ξ, hη]
  obtain ⟨ℓ, hℓv, hℓ⟩ := Submodule.exists_le_ker_of_notMem hv
  let l : F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ
  have hd : fderiv ℝ (fun y => l (M y (ξ y))) x ≠ 0 := by
    intro h0
    have h := (l.hasFDerivAt.comp x
      (((hM.differentiableAt (by simp)).hasFDerivAt).clm_apply
        ((hξ.differentiableAt (by simp)).hasFDerivAt))).fderiv
    rw [comp_def, h0] at h
    have h' := (DFunLike.congr_fun h v).symm
    have hker : ℓ (M x (fderiv ℝ ξ x v)) = 0 := hℓ (LinearMap.mem_range_self _ _)
    simp [l, hξx, hker] at h'
    exact hℓv h'
  obtain ⟨N₀, hN₀, hnull⟩ := exists_nhds_measure_zeroSet_eq_zero
    (l.contDiff.contDiffAt.comp x (hM.clm_apply hξ)) hd
  have hunit : ∀ᶠ y in 𝓝 x, IsUnit (T y) := by
    have : CompleteSpace U := FiniteDimensional.complete ℝ U
    have h : {z : U →L[ℝ] U | IsUnit z} ∈ 𝓝 (T x) :=
      (Units.isOpen (R := U →L[ℝ] U)).mem_nhds (hTx ▸ isUnit_one)
    exact hT.continuousAt.eventually h
  refine ⟨_, inter_mem hN₀ hunit, fun μ hμ => measure_mono_null ?_ (hnull μ hμ)⟩
  rintro y ⟨⟨hy, hyT⟩, hle⟩
  refine ⟨hy, ?_⟩
  -- at such a parameter the image of the corrected vector vanishes
  set L := (M y).toLinearMap
  have hcancel : ∀ z, Ring.inverse (T y) (T y z) = z := fun z =>
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ hyT) z
  have hinjT : Injective fun u : U => Φ (L u) := fun a b hab => by
    rw [← hcancel a, ← hcancel b]
    exact congrArg _ hab
  have hrange : finrank ℝ (LinearMap.range L) ≤ finrank ℝ U := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 := Submodule.finrank_add_eq_of_isCompl hU
    omega
  have heq : LinearMap.range (L ∘ₗ U.subtype) = LinearMap.range L :=
    Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range _ _) (hrange.trans
      (LinearMap.finrank_range_of_inj (f := L ∘ₗ U.subtype) fun a b hab =>
        hinjT (congrArg Φ hab)).ge)
  have hzero : M y (ξ y) = 0 := by
    obtain ⟨u, hu⟩ : L (ξ y) ∈ LinearMap.range (L ∘ₗ U.subtype) :=
      heq ▸ LinearMap.mem_range_self L _
    have hΦ : Φ (L (ξ y)) = 0 := by
      show Φ (M y (ξ y)) = 0
      rw [map_sub, map_sub]
      show Φ (M y η) - T y (Ring.inverse (T y) (Φ (M y η))) = 0
      rw [sub_eq_zero]
      exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hyT) _).symm
    have hu0 : u = 0 := hinjT (show Φ (L u) = Φ (L (0 : U)) by
      rw [show L u = L (ξ y) from hu, hΦ]; simp)
    show L (ξ y) = 0
    rw [← hu, hu0, map_zero]
  show l (M y (ξ y)) = 0
  rw [hzero, map_zero]

end Goldman.CompactErgodicity
