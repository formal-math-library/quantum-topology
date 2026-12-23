/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.RingTheory.GradedAlgebra.NonDegenerate

/-!
# The ground ring as a non-degenerate algebra

A commutative ring `K` is a non-degenerate algebra over the trivial group.  Its inner product is
`η (a, b) = a b`, and its canonical element is `1 ⊗ 1`.

## Main results

* `ComplementaryLemmas.GroundRing.isNonDegenerateAlgebra`: the ground ring is non-degenerate.
* `ComplementaryLemmas.GroundRing.canonicalElement_eq`: its canonical element.
-/

open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.GroundRing

variable {K : Type*} [CommRing K]

/-- The ground ring is an algebra graded by the trivial group. -/
theorem isGroupGradedAlgebra : IsGroupGradedAlgebra fun _ : Unit => (⊤ : Submodule K K) where
  independent := iSupIndep_subsingleton _
  iSup_eq_top := iSup_const
  one_mem := Submodule.mem_top
  mul_mem _ _ _ _ _ _ := Submodule.mem_top
  projective _ := Module.Projective.of_equiv Submodule.topEquiv.symm
  finite _ := Module.Finite.equiv Submodule.topEquiv.symm

/-- The trace of an endomorphism of the ground ring is its value at `1`. -/
theorem regularTrace_apply (f : Module.End K K) :
    (isGroupGradedAlgebra (K := K)).regularTrace f = f 1 := by
  have hf : f = dualTensorHom K K K (LinearMap.id ⊗ₜ f 1) := LinearMap.ext_ring (by
    rw [dualTensorHom_apply, LinearMap.id_apply, one_smul])
  have key := (dualTensorHomEquiv K K K).symm_apply_apply (LinearMap.id ⊗ₜ f 1)
  conv_lhs => rw [hf]
  exact (congrArg (contractLeft K K) key).trans (contractLeft_apply _ _)

/-- The inner product of the ground ring is its multiplication. -/
theorem regularTraceForm_eq :
    (isGroupGradedAlgebra (K := K)).regularTraceForm = LinearMap.mul K K :=
  LinearMap.ext₂ fun _ _ => (regularTrace_apply _).trans (mul_one _)

/-- **The ground ring is a non-degenerate algebra over the trivial group.** -/
theorem isNonDegenerateAlgebra :
    IsNonDegenerateAlgebra fun _ : Unit => (⊤ : Submodule K K) where
  toIsGroupGradedAlgebra := isGroupGradedAlgebra
  isPerfPair := by
    rw [regularTraceForm_eq]
    exact LinearMap.IsPerfPair.of_bijective _
      ⟨fun a b hab => by simpa only [LinearMap.mul_apply', mul_one] using LinearMap.congr_fun hab 1,
        fun g => ⟨g 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply', mul_one])⟩⟩

/-- The copairing of the ground ring is `1 ⊗ 1`. -/
theorem copairing_eq : (isNonDegenerateAlgebra (K := K)).copairing = (1 : K) ⊗ₜ (1 : K) := by
  have := (isNonDegenerateAlgebra (K := K)).isPerfPair
  have hid : (dualTensorHomEquiv K K K).symm LinearMap.id =
      (LinearMap.id : Module.Dual K K) ⊗ₜ[K] (1 : K) := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext_ring ?_
    rw [dualTensorHomEquiv, LinearEquiv.ofBijective_apply, dualTensorHom_apply, LinearMap.id_apply,
      one_smul]
  have hq : (LinearMap.flip
      (isNonDegenerateAlgebra (K := K)).toIsGroupGradedAlgebra.regularTraceForm).toPerfPair.symm LinearMap.id = (1 : K) := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext_ring ?_
    rw [LinearMap.toPerfPair_apply, LinearMap.flip_apply, regularTraceForm_eq, LinearMap.mul_apply',
      mul_one, LinearMap.id_apply]
  rw [IsNonDegenerateAlgebra.copairing, hid, TensorProduct.map_tmul, LinearEquiv.coe_coe, hq,
    LinearMap.id_apply, TensorProduct.comm_tmul]

/-- The projection to the piece of the trivial grading is the identity. -/
theorem decompose_apply (α : Unit) (a : K) :
    (isGroupGradedAlgebra (K := K)).decompose α a = ⟨a, Submodule.mem_top⟩ := by
  rw [IsGroupGradedAlgebra.decompose, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ← DirectSum.apply_eq_component, IsGroupGradedAlgebra.decomposition]
  exact DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem (dec_ι := Classical.decEq Unit) _
    (Submodule.mem_top (x := a))

/-- The canonical element of the ground ring is `1 ⊗ 1`. -/
theorem canonicalElement_eq (α : Unit) : (isNonDegenerateAlgebra (K := K)).canonicalElement α =
    ⟨1, Submodule.mem_top⟩ ⊗ₜ ⟨1, Submodule.mem_top⟩ := by
  rw [IsNonDegenerateAlgebra.canonicalElement, copairing_eq, TensorProduct.map_tmul,
    decompose_apply]

end ComplementaryLemmas.GroundRing

end
