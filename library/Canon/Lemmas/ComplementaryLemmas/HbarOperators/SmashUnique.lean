/-
The algebra of ħ-differential operators on an affine group is unique.
-/
import Canon.Lemmas.ComplementaryLemmas.HbarOperators.Smash
import Canon.Lemmas.ComplementaryLemmas.HbarOperators.Unique

/-!
# The `ℏ`-differential operators on an affine group are unique

The structure `HbarDiffOperators` of an affine group over a field with finite-dimensional Lie
algebra is unique: it is isomorphic to the algebra `smash` of the same group, with the same
functions, the same two copies of the graded enveloping algebra, and the same action.

## Main results

All names are in `ComplementaryLemmas.HbarOperators`.

* `eq_zero_of_commute_functions`: a vector field that kills the functions is zero.
* `exists_algEquiv_smash`: uniqueness.
-/

noncomputable section

universe u

open HopfAlgebra Polynomial TensorProduct UniversalEnvelopingAlgebra
  UniversalEnvelopingAlgebra.reesAlgebra

namespace ComplementaryLemmas.HbarOperators

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k L : Type u} [Field k] [LieRing L] [LieAlgebra k L]
  (Dh : HbarDiffOperators.{u, u, u} k L)

/-- A function that `ℏ` kills is zero. -/
theorem functions_eq_zero {a : Dh.O} (ha : Dh.residual (hbar k L) * Dh.functions a = 0) :
    a = 0 := by
  have h : productMap Dh.functions Dh.residual (a ⊗ₜ hbar k L) = 0 := by
    rw [productMap_tmul, ← ha]
    exact (Dh.hbar_central _).symm
  have h' := (injective_iff_map_eq_zero _).1 Dh.bijective_functions_residual.1 _ h
  let χ : reesAlgebra k L →ₗ[k] k := (lift k (0 : L →ₗ⁅k⁆ k)).toLinearMap ∘ₗ
    (lcoeff (UniversalEnvelopingAlgebra k L) 1).restrictScalars k ∘ₗ
      (reesAlgebra k L).val.toLinearMap
  have hχ : χ (hbar k L) = 1 := by
    change lift k (0 : L →ₗ⁅k⁆ k) ((X : (UniversalEnvelopingAlgebra k L)[X]).coeff 1) = 1
    rw [coeff_X_one, map_one]
  have e := congrArg (fun t => TensorProduct.rid k Dh.O (χ.lTensor Dh.O t)) h'
  simpa [hχ] using e

variable [Module.Finite k (PointDerivation k Dh.O)]

/-- A combination of left-invariant vector fields that commutes with all functions is zero. -/
theorem eq_zero_of_commute_functions {r : Dh.D}
    (hr : r ∈ Submodule.span k {d | ∃ f y, d = Dh.functions f * Dh.residual (gen k y)})
    (hc : ∀ g, Commute r (Dh.functions g)) : r = 0 := by
  let T : Dh.O ⊗[k] L →ₗ[k] Dh.D := TensorProduct.lift ((LinearMap.mul k Dh.D).compl₁₂
    Dh.functions.toLinearMap (Dh.residual.toLinearMap ∘ₗ genLinear k L))
  obtain ⟨s, rfl⟩ : r ∈ LinearMap.range T := by
    refine Submodule.span_le.2 ?_ hr
    rintro _ ⟨f, y, rfl⟩
    exact ⟨f ⊗ₜ y, rfl⟩
  have hT : ∀ s g, T s * Dh.functions g - Dh.functions g * T s =
      Dh.residual (hbar k L) * Dh.functions (fieldEquiv Dh.lie s g) := fun s g => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht =>
      rw [map_add, map_add, Derivation.add_apply, map_add, mul_add (Dh.residual _), ← hs, ← ht,
        add_mul, mul_add, add_sub_add_comm]
    | tmul f y =>
      have hg : Dh.functions g * Dh.functions f = Dh.functions f * Dh.functions g := by
        rw [← map_mul, mul_comm, map_mul]
      change Dh.functions f * Dh.residual (gen k y) * Dh.functions g -
        Dh.functions g * (Dh.functions f * Dh.residual (gen k y)) = _
      rw [fieldEquiv_tmul, Derivation.smul_apply, smul_eq_mul, map_mul, ← mul_assoc, hg, mul_assoc,
        mul_assoc, ← mul_sub, Dh.residual_functions, ← mul_assoc, ← mul_assoc, Dh.hbar_central]
  have hs : fieldEquiv Dh.lie s = 0 := Derivation.ext fun g => functions_eq_zero Dh <| by
    rw [← hT, hc g, sub_self]
  rw [(fieldEquiv Dh.lie).map_eq_zero_iff.1 hs, map_zero]

/-- **Uniqueness of the algebra of `ℏ`-differential operators.** -/
theorem exists_algEquiv_smash : ∃ Φ : Dh.D ≃ₐ[k] (smash Dh.lie).D,
    (∀ f, Φ (Dh.functions f) = (smash Dh.lie).functions f) ∧
    (∀ u, Φ (Dh.residual u) = (smash Dh.lie).residual u) ∧
    (∀ u, Φ (Dh.reduced u) = (smash Dh.lie).reduced u) ∧
    ∀ x d, Φ (Dh.ad x d) = (smash Dh.lie).ad x (Φ d) := by
  let D' := smash Dh.lie
  let Φ : Dh.D ≃ₐ[k] D'.D := combinationEquiv (F := Dh.functions) (F' := D'.functions)
    Dh.hbar_central D'.hbar_central Dh.residual_functions D'.residual_functions
    Dh.bijective_functions_residual D'.bijective_functions_residual
  have hF : ∀ f, Φ (Dh.functions f) = D'.functions f :=
    combinationLinearEquiv_functions Dh.bijective_functions_residual D'.bijective_functions_residual
  have hR : ∀ u, Φ (Dh.residual u) = D'.residual u :=
    combinationLinearEquiv_residual Dh.bijective_functions_residual D'.bijective_functions_residual
  have : Module.Finite k (PointDerivation k D'.O) := ‹Module.Finite k (PointDerivation k Dh.O)›
  have had : ∀ x f, Φ (Dh.ad x (Dh.functions f)) = D'.ad x (D'.functions f) := fun x f => by
    rw [Dh.ad_functions, hF]
    exact (D'.ad_functions x f).symm
  have hred : ∀ x, Φ (Dh.reduced (gen k x)) = D'.reduced (gen k x) := fun x => by
    refine sub_eq_zero.1 (eq_zero_of_commute_functions D' (sub_mem ?_ (D'.reduced_gen_mem x))
      fun (g : Dh.O) => ?_)
    · have h := Submodule.mem_map_of_mem (f := Φ.toLinearMap) (Dh.reduced_gen_mem x)
      rw [Submodule.map_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨_, ⟨f, y, rfl⟩, rfl⟩
      exact ⟨f, y, by rw [AlgEquiv.toLinearMap_apply, map_mul, hF, hR]⟩
    · have h1 := congrArg Φ (Dh.hbar_ad x (Dh.functions g))
      have h2 := D'.hbar_ad x (D'.functions g)
      rw [map_mul, had, Dh.reduced_hbar, hR, map_sub, map_mul, map_mul, hF] at h1
      rw [D'.reduced_hbar] at h2
      have h3 := h1.symm.trans h2
      change (_ - _) * _ = _ * (_ - _)
      rw [sub_mul, mul_sub]
      rw [sub_eq_sub_iff_sub_eq_sub] at h3
      exact h3
  refine ⟨Φ, hF, hR, fun u => ?_, fun x d => ?_⟩
  · refine map_rees_mem (AlgHom.id k _) (AlgHom.equalizer (Φ.toAlgHom.comp Dh.reduced) D'.reduced)
      ?_ hred u
    change Φ (Dh.reduced (hbar k L)) = D'.reduced (hbar k L)
    rw [Dh.reduced_hbar, D'.reduced_hbar, hR]
  · let S : Subalgebra k Dh.D :=
      { carrier := {d | Φ (Dh.ad x d) = D'.ad x (Φ d)}
        mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by
          change Φ (Dh.ad x (a * b)) = D'.ad x (Φ (a * b))
          rw [Dh.ad_mul, map_add, map_mul, map_mul, ha, hb, map_mul, D'.ad_mul]
        add_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by
          change Φ (Dh.ad x (a + b)) = D'.ad x (Φ (a + b))
          rw [map_add, map_add, ha, hb, map_add, map_add]
        algebraMap_mem' := fun c => by
          change Φ (Dh.ad x (algebraMap k _ c)) = D'.ad x (Φ (algebraMap k _ c))
          rw [← AlgHom.commutes Dh.residual, Dh.ad_residual, hR, D'.ad_residual, map_zero] }
    refine mem_of_generators Dh.functions Dh.residual Dh.bijective_functions_residual.2 S
      (fun f => ?_) ?_ (fun y => ?_) d
    · change Φ (Dh.ad x (Dh.functions f)) = D'.ad x (Φ (Dh.functions f))
      rw [had, hF]
    · change Φ (Dh.ad x (Dh.residual _)) = D'.ad x (Φ (Dh.residual _))
      rw [Dh.ad_residual, hR, D'.ad_residual, map_zero]
    · change Φ (Dh.ad x (Dh.residual _)) = D'.ad x (Φ (Dh.residual _))
      rw [Dh.ad_residual, hR, D'.ad_residual, map_zero]

end ComplementaryLemmas.HbarOperators
