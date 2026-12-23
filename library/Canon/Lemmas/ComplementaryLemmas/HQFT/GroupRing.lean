/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.HQFT.GroupRingAmplitude
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.RingTheory.PiTensorProduct

/-!
# The group ring as a biangular algebra, and its lattice amplitudes

The group ring `R[π]` is the sum of the lines `R α`.  It is a biangular algebra with the canonical
elements `α ⊗ α⁻¹`, and its lattice amplitudes carry the tensor of the holonomies of the incoming
edges of an X-surface to that of the outgoing edges.

## Main results

* `ComplementaryLemmas.GroupRing.isBiangularAlgebra`: the group ring is a biangular algebra.
* `ComplementaryLemmas.GroupRing.bijective_toSpanSingleton`: the module of a trivialized curve is the line
  of the tensor of its holonomies.
* `ComplementaryLemmas.GroupRing.amplitude_comp_toSpanSingleton`: the amplitudes carry these lines to each
  other.
-/

open scoped Manifold TensorProduct
open Set Topology Topology.CWComplex HQFT

universe u v

noncomputable section

namespace ComplementaryLemmas.GroupRing

variable (π R : Type*) [Group π] [CommRing R]

omit [Group π] in
/-- The map `c ↦ c α` from `R` to `R[π]` is injective. -/
theorem lsingle_injective (α : π) :
    Function.Injective (MonoidAlgebra.lsingle (R := R) (S := R) α) :=
  (MonoidAlgebra.coeffLinearEquiv R (S := R) (M := π)).symm.injective.comp
    (Finsupp.single_injective α)

/-- The group ring is graded by the group, with pieces of rank one. -/
theorem isGroupGradedAlgebra : IsGroupGradedAlgebra (MonoidAlgebra.grade R (A := R) π) := by
  let f : (π →₀ R) →ₗ[R] MonoidAlgebra R π :=
    (MonoidAlgebra.coeffLinearEquiv R (S := R) (M := π)).symm.toLinearMap
  have hrange : ∀ α : π, MonoidAlgebra.grade R (A := R) π α =
      (LinearMap.range (Finsupp.lsingle (R := R) (M := R) α)).map f :=
    fun α => LinearMap.range_comp _ _
  refine
    { independent := ?_
      iSup_eq_top := ?_
      one_mem := LinearMap.mem_range.2 ⟨1, rfl⟩
      mul_mem := fun α β x y hx hy => ?_
      projective := fun α => Module.Projective.of_equiv
        (LinearEquiv.ofInjective _ (lsingle_injective π R α))
      finite := fun α => Module.Finite.equiv (LinearEquiv.ofInjective _ (lsingle_injective π R α)) }
  · rw [show MonoidAlgebra.grade R (A := R) π = _ from funext hrange]
    exact f.iSupIndep_map (MonoidAlgebra.coeffLinearEquiv R).symm.injective
      (iSupIndep_range_lsingle π R R)
  · rw [iSup_congr hrange, ← Submodule.map_iSup, Finsupp.iSup_lsingle_range, Submodule.map_top,
      LinearMap.range_eq_top]
    exact (MonoidAlgebra.coeffLinearEquiv R (S := R) (M := π)).symm.surjective
  · obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 hx
    obtain ⟨b, rfl⟩ := LinearMap.mem_range.1 hy
    exact LinearMap.mem_range.2 ⟨a * b, by
      simp only [MonoidAlgebra.lsingle_apply, MonoidAlgebra.single_mul_single]⟩

/-- The identification of `R` with the piece `R α`. -/
def line (α : π) : R ≃ₗ[R] MonoidAlgebra.grade R (A := R) π α :=
  LinearEquiv.ofInjective _ (lsingle_injective π R α)

variable {π}

/-- The group element `α` in its piece `R α`. -/
def of (α : π) : MonoidAlgebra.grade R (A := R) π α :=
  line π R α 1

/-- The group element in the group ring. -/
theorem coe_of (α : π) : (of R α : MonoidAlgebra R π) = MonoidAlgebra.of R π α := rfl

/-- Multiplication by `k` has the trace `k` on every piece of the group ring. -/
theorem pieceTrace_mulLeftOn (α : π) (k : R) :
    (isGroupGradedAlgebra π R).pieceTrace α
      ((isGroupGradedAlgebra π R).mulLeftOn α (line π R 1 k)) = k := by
  have := (isGroupGradedAlgebra π R).finite α
  have := (isGroupGradedAlgebra π R).projective α
  have hf : (isGroupGradedAlgebra π R).mulLeftOn α (line π R 1 k) =
      dualTensorHom R _ _ ((k • (line π R α).symm.toLinearMap) ⊗ₜ[R] of R α) := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨c, rfl⟩ := (line π R α).surjective y
    rw [dualTensorHom_apply]
    refine Subtype.ext ?_
    change MonoidAlgebra.single 1 k * MonoidAlgebra.single α c =
      (k • (line π R α).symm (line π R α c)) • MonoidAlgebra.single α 1
    rw [LinearEquiv.symm_apply_apply, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul, mul_one]
  refine (congrArg _ hf).trans ((congrArg (contractLeft R _)
    ((dualTensorHomEquiv R _ _).symm_apply_apply _)).trans ?_)
  exact (congrArg (k • ·) ((line π R α).symm_apply_apply 1)).trans (mul_one k)

/-- The trace form of the group ring pairs `c α` and `d α⁻¹` to `c d`. -/
theorem traceForm_line (α : π) (c d : R) :
    (isGroupGradedAlgebra π R).traceForm α (line π R α c) (line π R α⁻¹ d) = c * d := by
  rw [IsGroupGradedAlgebra.traceForm_apply]
  refine Eq.trans (congrArg _ (congrArg _ (Subtype.ext ?_))) (pieceTrace_mulLeftOn R 1 (c * d))
  change MonoidAlgebra.single α c * MonoidAlgebra.single α⁻¹ d = MonoidAlgebra.single 1 (c * d)
  rw [MonoidAlgebra.single_mul_single, mul_inv_cancel]

/-- **The group ring is a biangular algebra.** -/
theorem isBiangularAlgebra : IsBiangularAlgebra (MonoidAlgebra.grade R (A := R) π) where
  toIsGroupGradedAlgebra := isGroupGradedAlgebra π R
  trace_eq ℓ α := by
    obtain ⟨k, rfl⟩ := (line π R 1).surjective ℓ
    rw [pieceTrace_mulLeftOn, pieceTrace_mulLeftOn]
  isPerfPair α := by
    have := LinearMap.IsPerfPair.of_bijective (LinearMap.mul R R)
      ⟨fun a b hab => by
        simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun hab 1,
        fun g => ⟨g 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
    refine LinearMap.IsPerfPair.congr (LinearMap.mul R R) (line π R α).symm (line π R α⁻¹).symm _ ?_
    refine LinearMap.ext fun c => LinearMap.ext fun d => ?_
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm, traceForm_line,
      LinearMap.mul_apply']

/-- The canonical elements of the group ring are `α ⊗ α⁻¹`. -/
theorem canonicalElement (α : π) :
    (isBiangularAlgebra R).canonicalElement α = of R α ⊗ₜ[R] of R α⁻¹ := by
  have := (isGroupGradedAlgebra π R).finite α
  have := (isGroupGradedAlgebra π R).projective α
  have := (isBiangularAlgebra R).isPerfPair α
  have hid : (dualTensorHomEquiv R _ _).symm LinearMap.id =
      (line π R α).symm.toLinearMap ⊗ₜ[R] of R α := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun y => (line π R α).symm.injective ?_
    change _ = (line π R α).symm ((line π R α).symm y • line π R α 1)
    rw [map_smul, LinearEquiv.symm_apply_apply, smul_eq_mul, mul_one, LinearMap.id_apply]
  have hq : ((isGroupGradedAlgebra π R).traceForm α).flip.toPerfPair.symm
      (line π R α).symm.toLinearMap = of R α⁻¹ := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun y => ?_
    obtain ⟨c, rfl⟩ := (line π R α).surjective y
    rw [LinearMap.toPerfPair_apply, LinearMap.flip_apply, of, traceForm_line, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, mul_one]
  rw [IsBiangularAlgebra.canonicalElement, hid, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.comm_tmul, LinearEquiv.coe_coe, hq]

/-- The face form of the group ring is `1` on group elements with product `1`. -/
theorem cyclicForm_of [DecidableEq π] (n : ℕ) (l : Fin n → π) (hl : (List.ofFn l).prod = 1) :
    (isBiangularAlgebra R).toIsGroupGradedAlgebra.cyclicForm n
      (fun j => (of R (l j) : MonoidAlgebra R π)) = 1 := by
  have h1 : (List.ofFn fun j => (of R (l j) : MonoidAlgebra R π)).prod = line π R 1 1 := by
    have := map_list_prod (MonoidAlgebra.of R π) (List.ofFn l)
    rw [hl, List.map_ofFn] at this
    exact this.symm
  rw [IsGroupGradedAlgebra.cyclicForm, LinearMap.compMultilinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, h1, LinearMap.comp_apply, LinearMap.comp_apply,
    LatticeAmplitude.proj_coe]
  exact pieceTrace_mulLeftOn R 1 1

/-- The tensors over pieces of the group ring are the multiples of the tensor of the group
elements. -/
theorem bijective_toSpanSingleton {ι : Type*} [Finite ι] (α : ι → π) :
    Function.Bijective (LinearMap.toSpanSingleton R (⨂[R] i, MonoidAlgebra.grade R (A := R) π (α i))
      (PiTensorProduct.tprod R fun i => of R (α i))) := by
  have := Fintype.ofFinite ι
  let e : (⨂[R] i, MonoidAlgebra.grade R (A := R) π (α i)) ≃ₗ[R] R :=
    PiTensorProduct.congr (fun i => (line π R (α i)).symm) ≪≫ₗ
      (PiTensorProduct.constantBaseRingEquiv ι R).toLinearEquiv
  have he : LinearMap.toSpanSingleton R (⨂[R] i, MonoidAlgebra.grade R (A := R) π (α i))
      (PiTensorProduct.tprod R fun i => of R (α i)) = e.symm.toLinearMap := by
    refine LinearMap.ext_ring (e.injective ?_)
    simp [e, of, PiTensorProduct.constantBaseRingEquiv_tprod]
  rw [he]
  exact e.symm.bijective

variable {X : Type v} [TopologicalSpace X] {x : X} [DecidableEq π]

/-- **The amplitudes of the group ring carry the lines of the holonomies to each other.** -/
theorem amplitude_comp_toSpanSingleton {W : XSurface.{u} X x} [CWComplex (univ : Set W.W)]
    [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)]
    (t₀ : W.xBase₀.Trivialization) (t₁ : W.xBase₁.Trivialization) {m : ℕ}
    {P : W.FlagPresentation t₀.k m t₁.k} (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    {g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ} (hg : P.Extends g) :
    XSurface.latticeAmplitude (isBiangularAlgebra R) t₀ t₁ P φ g ∘ₗ
        LinearMap.toSpanSingleton R _
          (PiTensorProduct.tprod R fun e => of R (φ (t₀.system (e, t₀.positive e)))) =
      LinearMap.toSpanSingleton R _
        (PiTensorProduct.tprod R fun e => of R (φ (t₁.system (e, t₁.positive e)))) := by
  refine LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul]
  exact LatticeAmplitude.latticeAmplitude_tprod (isBiangularAlgebra R) (fun α => of R α)
    (fun α => canonicalElement R α) (fun n l hl => cyclicForm_of R n l hl) t₀ t₁ φ hg

/-- The amplitudes of the group ring are surjective. -/
theorem range_amplitude {W : XSurface.{u} X x} [CWComplex (univ : Set W.W)]
    [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)]
    (t₀ : W.xBase₀.Trivialization) (t₁ : W.xBase₁.Trivialization) {m : ℕ}
    {P : W.FlagPresentation t₀.k m t₁.k} (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    {g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ} (hg : P.Extends g) :
    LinearMap.range (XSurface.latticeAmplitude (isBiangularAlgebra R) t₀ t₁ P φ g) = ⊤ := by
  have : Finite (cell (univ : Set W.xBase₁.M) 1) := .of_equiv _ t₁.edge
  have h₁ := (bijective_toSpanSingleton R fun e => φ (t₁.system (e, t₁.positive e))).surjective
  rw [← amplitude_comp_toSpanSingleton R t₀ t₁ φ hg] at h₁
  exact LinearMap.range_eq_top.2 (Function.Surjective.of_comp h₁)

end ComplementaryLemmas.GroupRing

end
