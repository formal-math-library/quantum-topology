/-
Constant loops in the enveloping algebra of an affine Kac-Moody algebra.
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.InducedSpace

/-!
# Constant loops

The enveloping algebra of `g` lies in that of the affine algebra `ĝ_κ` as the constant loops.  It
acts on the vectors of a `ĝ_κ`-module that `t g[[t]]` kills, and these vectors are the values of the
homomorphisms from the module induced from `U(g)`.

## Main definitions

* `ComplementaryLemmas.KacMoodyModules.constantLoops`: the constant loops.

## Main results

* `ComplementaryLemmas.KacMoodyModules.constantLoops_smul_toInduced`: the constant loops act on the
  representation of `g` in an induced module as on the representation.
* `ComplementaryLemmas.KacMoodyModules.loop_smul_eq`: on a vector that `t g[[t]]` kills a loop without a
  pole acts through its value at `t = 0`.
* `ComplementaryLemmas.KacMoodyModules.exists_linearMap_toInduced_one`: such a vector is the value of a
  homomorphism from the module induced from `U(g)`.
-/

universe u v w

open scoped TensorProduct
open LieAlgebra FormalAffineKacMoody LieModule.Cohomology ComplementaryLemmas.Sugawara

noncomputable section

namespace ComplementaryLemmas.KacMoodyModules

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {κ : LinearMap.BilinForm k g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm}

section Constants

attribute [local instance 100] LieRing.ofAssociativeRing

variable (κ hκ hκs) in
/-- The constant loops: the enveloping algebra of `g` in that of the affine algebra. -/
def constantLoops : UniversalEnvelopingAlgebra k g →ₐ[k] Enveloping k g κ hκ hκs :=
  UniversalEnvelopingAlgebra.lift k
    { toLinearMap := loopMap κ hκ hκs ∘ₗ
        TensorProduct.mk k (LaurentSeries k) g (HahnSeries.single 0 1)
      map_lie' := fun {x y} ↦ by
        have h := loop_mul_loop_sub κ hκ hκs (FormalLoopAlgebra.mode k x 0)
          (FormalLoopAlgebra.mode k y 0)
        rw [cocycleMap_mode, if_pos (add_zero 0), Int.cast_zero, zero_mul, map_zero, add_zero,
          lie_mode, add_zero] at h
        exact h.symm }

/-- The constant loop of an element of `g`. -/
theorem constantLoops_ι (x : g) : constantLoops κ hκ hκs (UniversalEnvelopingAlgebra.ι k x) =
    loop k g κ hκ hκs (FormalLoopAlgebra.mode k x 0) :=
  UniversalEnvelopingAlgebra.lift_ι_apply k _ x

omit [CharZero k] in
/-- The value at `t = 0` of a constant loop. -/
theorem evalZero_mode (x : g) :
    FormalLoopAlgebra.evalZero k g (FormalLoopAlgebra.mode k x 0) = x := by
  simp [FormalLoopAlgebra.evalZero, FormalLoopAlgebra.mode]

omit [CharZero k] in
/-- A loop without a pole differs from the constant loop of its value at `t = 0` by a loop in
`t g[[t]]`. -/
theorem sub_mode_evalZero_mem {u : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g 0) :
    u - FormalLoopAlgebra.mode k (FormalLoopAlgebra.evalZero k g u) 0 ∈
      FormalLoopAlgebra.congruence k g 1 := by
  refine congruence_induction (P := fun u ↦ u - FormalLoopAlgebra.mode k
    (FormalLoopAlgebra.evalZero k g u) 0 ∈ FormalLoopAlgebra.congruence k g 1) ?_ ?_ ?_ hu
  · rw [map_zero, FormalLoopAlgebra.mode, TensorProduct.tmul_zero, sub_zero]
    exact zero_mem _
  · intro u u' h h'
    rw [map_add, FormalLoopAlgebra.mode, TensorProduct.tmul_add, add_sub_add_comm]
    exact add_mem h h'
  · intro f x hf
    have h : f ⊗ₜ[k] x - FormalLoopAlgebra.mode k (FormalLoopAlgebra.evalZero k g (f ⊗ₜ[k] x)) 0 =
        (f - f.coeff 0 • HahnSeries.single 0 1) ⊗ₜ[k] x := by
      rw [TensorProduct.sub_tmul, TensorProduct.smul_tmul]
      rfl
    rw [h]
    refine tmul_mem_congruence _ _ fun m hm ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · simp only [HahnSeries.coeff_sub, HahnSeries.coeff_smul, HahnSeries.coeff_single_of_ne hm0,
        smul_zero, sub_zero]
      exact hf m (by push_cast at hm ⊢; omega)

omit [CharZero k] in
/-- The loops in `t g[[t]]` are those without a pole that vanish at `t = 0`. -/
theorem mem_congruence_one {u : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g 0) (h : FormalLoopAlgebra.evalZero k g u = 0) :
    u ∈ FormalLoopAlgebra.congruence k g 1 := by
  simpa only [h, FormalLoopAlgebra.mode, TensorProduct.tmul_zero, sub_zero] using
    sub_mode_evalZero_mem hu

section Module

variable {M : Type*} [AddCommGroup M] [Module (Enveloping k g κ hκ hκs) M]

/-- Where loops without a pole act through their value at `t = 0`, the constant loops act as the
enveloping algebra of `g`. -/
theorem constantLoops_smul {V : Type*} [AddCommGroup V] [Module (UniversalEnvelopingAlgebra k g) V]
    {T : V →+ M} (hT : ∀ u ∈ FormalLoopAlgebra.congruence k g 0, ∀ v, loop k g κ hκ hκs u • T v =
      T (UniversalEnvelopingAlgebra.ι k (FormalLoopAlgebra.evalZero k g u) • v))
    (hc : ∀ (c : k) v, algebraMap k (Enveloping k g κ hκ hκs) c • T v =
      T (algebraMap k (UniversalEnvelopingAlgebra k g) c • v))
    (a : UniversalEnvelopingAlgebra k g) (v : V) :
    constantLoops κ hκ hκs a • T v = T (a • v) := by
  induction a using UniversalEnvelopingAlgebra.induction_left with
  | one => rw [map_one, one_smul, one_smul]
  | add a b ha hb => rw [map_add, add_smul, add_smul, map_add, ha, hb]
  | smul c a ha =>
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_smul, mul_smul, ha, hc]
  | ι_mul x a ha =>
    rw [map_mul, mul_smul, mul_smul, ha, constantLoops_ι,
      hT _ (mode_mem_congruence (N := 0) (m := 0) x le_rfl), evalZero_mode]

/-- The constant loops keep the vectors that `t g[[t]]` kills. -/
theorem loop_smul_constantLoops_smul {m : M}
    (hm : ∀ u ∈ FormalLoopAlgebra.congruence k g 1, loop k g κ hκ hκs u • m = 0)
    (a : UniversalEnvelopingAlgebra k g) {u : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g 1) :
    loop k g κ hκ hκs u • constantLoops κ hκ hκs a • m = 0 := by
  induction a using UniversalEnvelopingAlgebra.induction_left generalizing u with
  | one => rw [map_one, one_smul, hm u hu]
  | add a b ha hb => rw [map_add, add_smul, smul_add, ha hu, hb hu, add_zero]
  | smul c a ha =>
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_smul, ← mul_smul, ← Algebra.commutes,
      mul_smul, ha hu, smul_zero]
  | ι_mul x a ha =>
    have h : ⁅u, FormalLoopAlgebra.mode k x 0⁆ ∈ FormalLoopAlgebra.congruence k g 1 ∧
        cocycleMap k g κ hκ hκs u (FormalLoopAlgebra.mode k x 0) = 0 := by
      have hx : FormalLoopAlgebra.mode k x 0 ∈ FormalLoopAlgebra.congruence k g 0 :=
        mode_mem_congruence x le_rfl
      have h0 := lie_mem_congruence_zero (congruence_anti zero_le_one hu) hx
      exact ⟨mem_congruence_one h0.1 (by rw [h0.2, evalZero_eq_zero hu, zero_lie]),
        cocycleMap_congruence_zero (congruence_anti zero_le_one hu) hx⟩
    have h' := congrArg (· • constantLoops κ hκ hκs a • m)
      (loop_mul_loop_sub κ hκ hκs u (FormalLoopAlgebra.mode k x 0))
    simp only [sub_smul, mul_smul, ha hu, ha h.1, h.2, smul_zero, sub_zero, map_zero,
      add_zero] at h'
    rw [map_mul, mul_smul, constantLoops_ι, h']

/-- On a vector that `t g[[t]]` kills a loop without a pole acts through its value at `t = 0`. -/
theorem loop_smul_eq {m : M}
    (hm : ∀ u ∈ FormalLoopAlgebra.congruence k g 1, loop k g κ hκ hκs u • m = 0)
    {u : formalLoopAlgebra k g} (hu : u ∈ FormalLoopAlgebra.congruence k g 0) :
    loop k g κ hκ hκs u • m = constantLoops κ hκ hκs
      (UniversalEnvelopingAlgebra.ι k (FormalLoopAlgebra.evalZero k g u)) • m := by
  have h' := hm _ (sub_mode_evalZero_mem hu)
  rw [← loopMap_apply, map_sub, sub_smul, sub_eq_zero] at h'
  rw [constantLoops_ι]
  exact h'

end Module

end Constants

/-- On the induced module the constant loops act on the representation of `g` as on itself. -/
theorem constantLoops_smul_toInduced {V : Type w} [AddCommGroup V]
    [Module (UniversalEnvelopingAlgebra k g) V] (a : UniversalEnvelopingAlgebra k g) (v : V) :
    constantLoops κ hκ hκs a • toInduced κ hκ hκs V v = toInduced κ hκ hκs V (a • v) :=
  constantLoops_smul (T := toInduced κ hκ hκs V) (fun _ hu v ↦ loop_smul_toInduced hu v)
    (algebraMap_smul_toInduced κ hκ hκs) a v

/-- The representation of `g` in the induced module is killed by `t g[[t]]`. -/
theorem loop_smul_toInduced_eq_zero {V : Type w} [AddCommGroup V]
    [Module (UniversalEnvelopingAlgebra k g) V] {u : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g 1) (v : V) :
    loop k g κ hκ hκs u • toInduced κ hκ hκs V v = 0 := by
  rw [loop_smul_toInduced (congruence_anti zero_le_one hu), evalZero_eq_zero hu, map_zero,
    zero_smul, map_zero]

/-- A vector that `t g[[t]]` kills is the image of the unit under a homomorphism from the module
induced from the enveloping algebra of `g`. -/
theorem exists_linearMap_toInduced_one {M : Type*} [AddCommGroup M]
    [Module (Enveloping k g κ hκ hκs) M] {m : M}
    (hm : ∀ u ∈ FormalLoopAlgebra.congruence k g 1, loop k g κ hκ hκs u • m = 0) :
    ∃ F : Induced k g κ hκ hκs (UniversalEnvelopingAlgebra k g) →ₗ[Enveloping k g κ hκ hκs] M,
      F (toInduced κ hκ hκs (UniversalEnvelopingAlgebra k g) 1) = m := by
  let T : UniversalEnvelopingAlgebra k g →+ M :=
    (AddMonoidHom.flip (smulAddHom (Enveloping k g κ hκ hκs) M) m).comp
      (constantLoops κ hκ hκs).toRingHom.toAddMonoidHom
  have hT (a) : T a = constantLoops κ hκ hκs a • m := rfl
  refine ⟨inducedLift T (fun u hu v ↦ ?_) fun c v ↦ ?_, ?_⟩
  · rw [hT, hT, loop_smul_eq (fun u ↦ loop_smul_constantLoops_smul hm v) hu, smul_eq_mul, map_mul,
      mul_smul]
  · rw [hT, hT, smul_eq_mul, map_mul, mul_smul, AlgHom.commutes]
  · change (1 : Enveloping k g κ hκ hκs) • T 1 = m
    rw [one_smul, hT, map_one, one_smul]

end ComplementaryLemmas.KacMoodyModules
