/-
The inverse square root of a positive invertible operator is smooth.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Inverse square roots of operators

On the positive invertible elements of a finite-dimensional C⋆-algebra the square root
is a local inverse of squaring, whose derivative `X ↦ S X + X S` at a positive invertible `S` is
injective; so it is smooth in the self-adjoint operators, and so is its inverse.
-/

open ContinuousLinearMap
open scoped ContDiff Topology

noncomputable section

namespace ChernSimons.Universal

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A positive invertible `s` anticommutes with no self-adjoint operator other than zero. -/
theorem eq_zero_of_mul_add_mul_eq_zero {s x : A} (hs : IsStrictlyPositive s)
    (h : s * x + x * s = 0) : x = 0 := by
  have hanti : s * x = -(x * s) := eq_neg_of_add_eq_zero_left h
  have hsq : Commute (s * s) x := by
    show s * s * x = x * (s * s)
    rw [mul_assoc, hanti, mul_neg, ← mul_assoc, hanti, neg_mul, neg_neg, mul_assoc]
  have hcomm : Commute s x := by
    have := hsq.cfcₙ_nnreal (fun t => NNReal.sqrt t)
    rwa [show cfcₙ (fun t => NNReal.sqrt t) (s * s) = s from
      CFC.sqrt_mul_self s hs.nonneg] at this
  have h2 : (2 : ℂ) • (s * x) = 0 := by
    rw [two_smul]
    calc s * x + s * x = s * x + x * s := by rw [hcomm.eq]
      _ = 0 := h
  have h3 : s * x = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  exact hs.isUnit.mul_right_eq_zero.1 h3

/-- The square root is smooth on the self-adjoint operators near a positive invertible one. -/
theorem contDiffAt_sqrt [FiniteDimensional ℝ A] {a : selfAdjoint.submodule ℝ A}
    (ha : IsStrictlyPositive (a : A)) :
    ContDiffAt ℝ ∞ (fun b : selfAdjoint.submodule ℝ A => CFC.sqrt (b : A)) a := by
  nontriviality A
  let ι : selfAdjoint.submodule ℝ A →L[ℝ] A := (selfAdjoint.submodule ℝ A).subtypeL
  have hsa : ∀ b : selfAdjoint.submodule ℝ A, IsSelfAdjoint (ι b) := fun b => b.2
  let sq : selfAdjoint.submodule ℝ A → selfAdjoint.submodule ℝ A := fun b =>
    ⟨ι b * ι b, show IsSelfAdjoint _ by rw [IsSelfAdjoint, star_mul, (hsa b).star_eq]⟩
  let r : selfAdjoint.submodule ℝ A → selfAdjoint.submodule ℝ A := fun b =>
    ⟨CFC.sqrt (ι b), (CFC.sqrt_nonneg _).isSelfAdjoint⟩
  let S : selfAdjoint.submodule ℝ A := r a
  have hS : IsStrictlyPositive (ι S) := ha.sqrt
  obtain ⟨P, hP⟩ := (selfAdjoint.submodule ℝ A).exists_isCompl
  let π : A →L[ℝ] selfAdjoint.submodule ℝ A :=
    ((selfAdjoint.submodule ℝ A).projectionOnto P hP).toContinuousLinearMap
  have hπ : ∀ b : selfAdjoint.submodule ℝ A, π (ι b) = b := Submodule.projectionOnto_apply_left hP
  let m : A →L[ℝ] A →L[ℝ] A := ContinuousLinearMap.mul ℝ A
  let L₀ : selfAdjoint.submodule ℝ A →L[ℝ] A := (m (ι S) + m.flip (ι S)).comp ι
  let L : selfAdjoint.submodule ℝ A →L[ℝ] selfAdjoint.submodule ℝ A := π.comp L₀
  have hmem : ∀ x, ι (L x) = ι S * ι x + ι x * ι S := fun x => by
    have h : IsSelfAdjoint (ι S * ι x + ι x * ι S) := by
      rw [IsSelfAdjoint, star_add, star_mul, star_mul, (hsa S).star_eq, (hsa x).star_eq, add_comm]
    exact congrArg Subtype.val (hπ ⟨_, h⟩)
  have hLinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun x hx =>
    Subtype.ext (eq_zero_of_mul_add_mul_eq_zero hS
      ((hmem x).symm.trans (by rw [hx, map_zero])))
  let e : selfAdjoint.submodule ℝ A ≃L[ℝ] selfAdjoint.submodule ℝ A :=
    (LinearEquiv.ofInjectiveEndo (L : selfAdjoint.submodule ℝ A →ₗ[ℝ] selfAdjoint.submodule ℝ A)
      hLinj).toContinuousLinearEquiv
  have hsq_eq : sq = π ∘ fun b => m (ι b) (ι b) := funext fun b => (hπ (sq b)).symm
  have hsq : ContDiff ℝ ∞ sq := by
    rw [hsq_eq]
    have hι : ContDiff ℝ ∞ (ι : selfAdjoint.submodule ℝ A → A) :=
      ι.contDiff
    have hm : ContDiff ℝ ∞ (m : A → A →L[ℝ] A) := m.contDiff
    exact π.contDiff.comp ((hm.comp hι).clm_apply hι)
  have hd : HasFDerivAt sq (e : selfAdjoint.submodule ℝ A →L[ℝ] selfAdjoint.submodule ℝ A) S := by
    have he : (e : selfAdjoint.submodule ℝ A →L[ℝ] selfAdjoint.submodule ℝ A) = L :=
      ContinuousLinearMap.ext fun x => rfl
    rw [he, hsq_eq]
    refine HasFDerivAt.comp (f := fun b => m (ι b) (ι b)) S (π.hasFDerivAt (x := m (ι S) (ι S))) ?_
    refine ((m.hasFDerivAt.comp S ι.hasFDerivAt).clm_apply ι.hasFDerivAt).congr_fderiv ?_
    ext x
    simp [L₀]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hinv := hsq.contDiffAt.to_localInverse (n := ∞) hd hn
  have hSa : sq S = a := Subtype.ext (CFC.sqrt_mul_sqrt_self _ ha.nonneg)
  have hev : ∀ᶠ b in 𝓝 a, hsq.contDiffAt.localInverse hd hn b = r b := by
    have hst := hsq.contDiffAt.hasStrictFDerivAt' hd hn
    have hleft := HasStrictFDerivAt.eventually_left_inverse (f := sq) (f' := e) (a := S) hst
    have hopen : ∀ᶠ y in 𝓝 S, 0 ≤ ι y := by
      obtain ⟨ε, hε, hεle⟩ := (CFC.exists_pos_algebraMap_le_iff (hsa S)).2 fun x hx =>
        hS.spectrum_pos hx
      filter_upwards [(ι.continuous.sub continuous_const).norm.continuousAt.preimage_mem_nhds
        (IsOpen.mem_nhds isOpen_Iio (show ‖ι S - ι S‖ < ε by simpa using hε))] with y hy
      have h1 := ((hsa y).sub (hsa S)).neg_algebraMap_norm_le_self
      have h2 : algebraMap ℝ A ‖ι y - ι S‖ ≤ algebraMap ℝ A ε :=
        algebraMap_mono A (le_of_lt hy)
      calc (0 : A) = algebraMap ℝ A ε - algebraMap ℝ A ε := (sub_self _).symm
        _ ≤ ι S - algebraMap ℝ A ‖ι y - ι S‖ := sub_le_sub hεle h2
        _ ≤ ι S + (ι y - ι S) := by rw [sub_eq_add_neg]; exact add_le_add le_rfl h1
        _ = ι y := by abel
    have hmap : Filter.map sq (𝓝 S) = 𝓝 a := hSa ▸ hst.map_nhds_eq_of_equiv
    rw [← hmap, Filter.eventually_map]
    filter_upwards [hleft, hopen] with y hy hy'
    refine hy.trans (Subtype.ext ?_).symm
    exact CFC.sqrt_mul_self _ hy'
  rw [hSa] at hinv
  exact ι.contDiff.contDiffAt.comp a
    (hinv.congr_of_eventuallyEq (hev.mono fun b hb => hb.symm))

end ChernSimons.Universal
