/-
Iterated coproducts, defects and the Drinfeld lattice of the h-adic quantum group.
-/
import Canon.Hadic.Core
import Canon.QuantumGroup.UhHopf

/-!
# The Drinfeld lattice of `U_h(𝔤)`

For the topological Hopf algebra `U = U_h(𝔤)` over `k⟦X⟧`, `h = X`, this file defines the
iterated coproducts `Δ^(n) : U → U^{⊗̂ n}`, the defects `δ_n = (id - ε)^{⊗ n} ∘ Δ^(n)`, and the
lattice `U'` of the quantum duality principle: the elements whose `n`-th defect is a multiple
of `hⁿ` for every `n`.  The lattice is filtered by its layers, where the `n`-th defect is divisible by `h ^ max n p`.

## Main definitions

* `Export.iteratedComul`: the iterated coproduct, an algebra map.
* `Export.uhDefect`: the defect `δ_n`.
* `Export.drinfeldLattice`: the lattice `U'`.
* `Export.defectLayer`: the layers of the lattice.
-/

noncomputable section

namespace Export

open QuantumGroup PowerSeries
open scoped TensorProduct

section Legs

variable (k : Type*) [CommRing k] (A : Type*) [Ring A] [Algebra k⟦X⟧ A] (n : ℕ)

/-- The algebra map `a ↦ a ⊗̂ 1 ⊗̂ ⋯ ⊗̂ 1` into the first factor of a completed tensor power. -/
def headLeg : A →ₐ[k⟦X⟧] Hadic.completedPower k A (n + 1) :=
  (Hadic.toCompletion k _).comp
    (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ : Fin (n + 1) => A) 0)

/-- The linear map `x ↦ 1 ⊗ x` from a tensor power to the next one. -/
def tailPowerLinear : (⨂[k⟦X⟧] _ : Fin n, A) →ₗ[k⟦X⟧] ⨂[k⟦X⟧] _ : Fin (n + 1), A :=
  PiTensorProduct.lift ((PiTensorProduct.tprod k⟦X⟧ (s := fun _ : Fin (n + 1) => A)).curryLeft 1)

/-- The algebra map `x ↦ 1 ⊗ x` from a tensor power to the next one. -/
def tailPower : (⨂[k⟦X⟧] _ : Fin n, A) →ₐ[k⟦X⟧] ⨂[k⟦X⟧] _ : Fin (n + 1), A :=
  AlgHom.ofLinearMap (tailPowerLinear k A n)
    (by
      rw [PiTensorProduct.one_def, tailPowerLinear, PiTensorProduct.lift.tprod,
        MultilinearMap.curryLeft_apply, PiTensorProduct.one_def]
      exact congrArg _ (funext fun j => by cases j using Fin.cases <;> simp))
    fun x y => by
      induction x using PiTensorProduct.induction_on with
      | smul_tprod r a =>
        induction y using PiTensorProduct.induction_on with
        | smul_tprod s b =>
          simp only [tailPowerLinear, map_smul, smul_mul_smul_comm,
            PiTensorProduct.tprod_mul_tprod, PiTensorProduct.lift.tprod,
            MultilinearMap.curryLeft_apply]
          congr 2
          exact funext fun j => by cases j using Fin.cases <;> simp
        | add u v hu hv => simp only [mul_add, map_add, hu, hv]
      | add u v hu hv => simp only [add_mul, map_add, hu, hv]

/-- The algebra map `x ↦ 1 ⊗̂ x` from a completed tensor power to the next one. -/
def tailLegs : Hadic.completedPower k A n →ₐ[k⟦X⟧] Hadic.completedPower k A (n + 1) :=
  Hadic.completionMap k (tailPower k A n)

theorem commute_single_tailPower (a : A) (x : ⨂[k⟦X⟧] _ : Fin n, A) :
    Commute (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ : Fin (n + 1) => A) 0 a)
      (tailPower k A n x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r b =>
    rw [map_smul]
    refine Commute.smul_right ?_ r
    simp only [PiTensorProduct.singleAlgHom_apply, tailPower, AlgHom.ofLinearMap_apply,
      tailPowerLinear, PiTensorProduct.lift.tprod, MultilinearMap.curryLeft_apply]
    refine Commute.tprod (funext fun j => ?_)
    cases j using Fin.cases <;> simp
  | add u v hu hv => rw [map_add]; exact hu.add_right hv

/-- The first leg commutes with the other legs. -/
theorem commute_headLeg_tailLegs (a : A) (x : Hadic.completedPower k A n) :
    Commute (headLeg k A n a) (tailLegs k A n x) := by
  refine Subtype.ext (funext fun m => ?_)
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x.1 m)
  simp only [Subalgebra.coe_mul, Pi.mul_apply, headLeg, tailLegs, AlgHom.comp_apply,
    Hadic.toCompletion_apply, Hadic.completionMap_apply_mk k _ x m s hs.symm, ← map_mul,
    (commute_single_tailPower k A n a s).eq]

end Legs

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The algebra map `a ⊗ b ↦ a ⊗̂ f b` from `U ⊗ U` to a completed tensor power. -/
def prependLeg (n : ℕ) (f : UhB k C t →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) n) :
    UhB k C t ⊗[k⟦X⟧] UhB k C t →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) (n + 1) :=
  Algebra.TensorProduct.lift (headLeg k (UhB k C t) n) ((tailLegs k (UhB k C t) n).comp f)
    fun a b => commute_headLeg_tailLegs k (UhB k C t) n a (f b)

/-- The value of `prependLeg` on a pure tensor. -/
theorem prependLeg_tmul (n : ℕ)
    (f : UhB k C t →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) n) (a b : UhB k C t) :
    prependLeg k C t n f (a ⊗ₜ[k⟦X⟧] b) =
      headLeg k (UhB k C t) n a * tailLegs k (UhB k C t) n (f b) :=
  Algebra.TensorProduct.lift_tmul _ _ _ a b

/-- The iterated coproduct `Δ^(n) : U → U^{⊗̂ n}` of `U = U_h(𝔤)`, an algebra map: `Δ^(0)` is the
counit and `Δ^(n + 1) = (id ⊗̂ Δ^(n)) ∘ Δ`, so `Δ^(1)` is the identity and `Δ^(2)` the coproduct.
On the generators `H_i` goes to the sum of its copies in the `n` legs, `E_i` to the sum of
`K_i ⊗̂ ⋯ ⊗̂ K_i ⊗̂ E_i ⊗̂ 1 ⊗̂ ⋯ ⊗̂ 1` and `F_i` to the sum of
`1 ⊗̂ ⋯ ⊗̂ 1 ⊗̂ F_i ⊗̂ K_i⁻¹ ⊗̂ ⋯ ⊗̂ K_i⁻¹`.

See more: standard textbooks
Convention: the new factor is split off on the left; by coassociativity the other orders give the same map. -/
def iteratedComul : (n : ℕ) → UhB k C t →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) n
  | 0 => (Algebra.ofId k⟦X⟧ (Hadic.completedPower k (UhB k C t) 0)).comp (UhB.counit k C t)
  | n + 1 =>
    UhB.lift k C t (fun i => prependLeg k C t n (iteratedComul n) (UhB.tensE k C t i))
      (fun i => prependLeg k C t n (iteratedComul n) (UhB.tensF k C t i))
      (fun i => prependLeg k C t n (iteratedComul n) (UhB.tensH k C t i))
      (UhB.preEval_eq_zero_of_tensor (prependLeg k C t n (iteratedComul n)) _ _ _
        (fun _ => rfl) (fun _ => rfl) fun _ => rfl)

/-- The defect `δ_n = (id - ε)^{⊗ n} ∘ Δ^(n)` of `U_h(𝔤)`, a linear map `U → U^{⊗̂ n}`, where
`ε` is the counit followed by the unit.  For `n = 0` it is the counit.

See more: standard textbooks -/
def uhDefect (n : ℕ) : UhB k C t →ₗ[k⟦X⟧] Hadic.completedPower k (UhB k C t) n :=
  Hadic.completedPowerMap k n
      (LinearMap.id - Algebra.linearMap k⟦X⟧ (UhB k C t) ∘ₗ (UhB.counit k C t).toLinearMap) ∘ₗ
    (iteratedComul k C t n).toLinearMap

/-- The Drinfeld lattice `U'` of `U = U_h(𝔤)` in the quantum duality principle: the elements
`x` such that, for every `n`, the defect `δ_n x` is `hⁿ` times an element of `U^{⊗̂ n}`.

See more: standard textbooks -/
def drinfeldLattice : Submodule k⟦X⟧ (UhB k C t) :=
  ⨅ n : ℕ, (LinearMap.range (LinearMap.lsmul k⟦X⟧ (Hadic.completedPower k (UhB k C t) n)
    (X ^ n))).comap (uhDefect k C t n)

/-- The `p`-th layer of the defect filtration of the Drinfeld lattice `U'`: the elements whose
`n`-th defect `δ_n x` is divisible by `h ^ max n p` for every `n`.  It refines the condition
`hⁿ ∣ δ_n x` of `U'` by the filtration of the completed powers by powers of `h`; it is the set of
elements of `U'` that are divisible by `h^p` in `U`.

See more: standard textbooks
Convention: the filtration is measured in `U` and its powers, so the `p`-th layer is `U' ∩ h^p U`; it is larger than `h^p U'`, and with the latter the continuity of a functional that vanishes on `h U'` would be no condition. -/
def defectLayer (p : ℕ) : Submodule k⟦X⟧ (UhB k C t) :=
  ⨅ n : ℕ, (LinearMap.range (LinearMap.lsmul k⟦X⟧ (Hadic.completedPower k (UhB k C t) n)
    (X ^ max n p))).comap (uhDefect k C t n)

end Export

end
