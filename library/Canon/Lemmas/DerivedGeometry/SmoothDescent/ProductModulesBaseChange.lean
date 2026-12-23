import Canon.Lemmas.DerivedGeometry.FlatDescent.ProductFactors

/-!
# Base change to the factors of a finite product

If a ring is the product of finitely many rings, semilinear base changes from one module to
modules over all the factors identify the module with the product of the others.

## Main results

* `RingHom.exists_pi_single`: elements with a given value at one factor;
* `LinearMap.bijective_pi_of_isSemilinearBaseChange`.
-/

universe u v

open TensorProduct

variable {ι : Type*} {R : Type u} {S : ι → Type u} [CommRing R] [∀ i, CommRing (S i)]
  {φ : ∀ i, R →+* S i} (hφ : Function.Bijective fun r i => φ i r)

include hφ

namespace RingHom

/-- The element of the ring with a given value at one factor and zero at the others. -/
theorem exists_pi_single [DecidableEq ι] (i : ι) :
    ∃ e : S i → R, (∀ s, φ i (e s) = s) ∧ (∀ s j, j ≠ i → φ j (e s) = 0) ∧
      (∀ s t, e (s + t) = e s + e t) ∧ ∀ r s, e (φ i r * s) = r * e s := by
  choose e he using fun s => hφ.2 (Pi.single i s)
  have h₁ : ∀ s, φ i (e s) = s := fun s => (congrFun (he s) i).trans (Pi.single_eq_same i s)
  have h₂ : ∀ s j, j ≠ i → φ j (e s) = 0 := fun s j hj =>
    (congrFun (he s) j).trans (Pi.single_eq_of_ne hj s)
  refine ⟨e, h₁, h₂, fun s t => hφ.1 (funext fun j => ?_),
    fun r s => hφ.1 (funext fun j => ?_)⟩
  · show φ j _ = φ j _
    by_cases hj : j = i
    · subst hj
      rw [map_add, h₁, h₁, h₁]
    · rw [map_add, h₂ _ j hj, h₂ _ j hj, h₂ _ j hj, add_zero]
  · show φ j _ = φ j _
    by_cases hj : j = i
    · subst hj
      rw [map_mul, h₁, h₁]
    · rw [map_mul, h₂ _ j hj, h₂ _ j hj, mul_zero]

end RingHom

namespace LinearMap

variable [Fintype ι] {M : Type v} [AddCommGroup M] [Module R M] {N : ι → Type v}
  [∀ i, AddCommGroup (N i)] [∀ i, Module (S i) (N i)] {g : ∀ i, M →ₛₗ[φ i] N i}

/-- Base changes to all the factors identify a module with the product. -/
theorem bijective_pi_of_isSemilinearBaseChange (hg : ∀ i, (g i).IsSemilinearBaseChange) :
    Function.Bijective fun m i => g i m := by
  classical
  choose e h₁ h₂ hadd hmul using fun i => RingHom.exists_pi_single hφ i
  have hsum : ∑ i, e i 1 = 1 := hφ.1 (funext fun j => by
    show φ j _ = φ j 1
    rw [map_sum, Finset.sum_eq_single j (fun i _ hi => h₂ i 1 j hi.symm)
      (fun h => absurd (Finset.mem_univ j) h), h₁, map_one])
  refine ⟨fun m m' h => ?_, fun n => ?_⟩
  · have key : ∀ i, e i 1 • m = e i 1 • m' := fun i => by
      let := (φ i).toAlgebra
      have hh : (1 : S i) ⊗ₜ[R] m = (1 : S i) ⊗ₜ[R] m' :=
        ((isSemilinearBaseChange_iff (g i)).1 (hg i)).1 (by
          rw [tensorLift_tmul, tensorLift_tmul, one_smul, one_smul]
          exact congrFun h i)
      exact congrArg (TensorProduct.lift (LinearMap.mk₂ R (fun s x => e i s • x)
        (fun s t x => by rw [hadd, add_smul]) (fun r s x => by
          rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hmul, mul_smul])
        (fun s x y => smul_add _ x y) (fun r s x => smul_comm _ _ _))) hh
    rw [← one_smul R m, ← one_smul R m', ← hsum, Finset.sum_smul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => key i
  · have hsurj : ∀ i, Function.Surjective (g i) := fun i y => by
      let := (φ i).toAlgebra
      obtain ⟨x, rfl⟩ := ((isSemilinearBaseChange_iff (g i)).1 (hg i)).2 y
      induction x using TensorProduct.induction_on with
      | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
      | tmul s m =>
        obtain ⟨r, rfl⟩ := RingHom.surjective_of_bijective_pi φ hφ i s
        exact ⟨r • m, (g i).map_smulₛₗ r m⟩
      | add x y hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    choose m hm using fun i => hsurj i (n i)
    refine ⟨∑ i, e i 1 • m i, funext fun j => ?_⟩
    show g j _ = n j
    rw [map_sum, Finset.sum_eq_single j (fun i _ hi => by
        rw [map_smulₛₗ, h₂ i 1 j hi.symm, zero_smul])
      (fun h => absurd (Finset.mem_univ j) h), map_smulₛₗ, h₁, one_smul, hm]

end LinearMap
