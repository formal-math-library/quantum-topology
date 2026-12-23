import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# The factors of a finite product of rings and of modules

If ring maps `φᵢ : R → Sᵢ` exhibit `R` as a finite product, each of them is flat and their
spectra cover that of `R`; if moreover semilinear maps exhibit a module as a product over them,
each is a base change.

## Main results

* `RingHom.flat_of_bijective_pi`, `RingHom.exists_mem_range_comap_of_bijective_pi`.
* `LinearMap.isSemilinearBaseChange_of_bijective_pi`.
-/

universe u v

open TensorProduct

namespace RingHom

variable {ι : Type*} {R : Type u} [CommRing R] {S : ι → Type u} [∀ i, CommRing (S i)]
  (φ : ∀ i, R →+* S i) (hφ : Function.Bijective fun r i => φ i r)

include hφ

/-- An idempotent that is one on a factor and zero on the others. -/
theorem exists_apply_eq_one (i : ι) : ∃ e, φ i e = 1 ∧ ∀ j, j ≠ i → φ j e = 0 := by
  classical
  obtain ⟨e, he⟩ := hφ.2 (Pi.single i 1)
  exact ⟨e, (congrFun he i).trans (Pi.single_eq_same i 1),
    fun j hj => (congrFun he j).trans (Pi.single_eq_of_ne hj 1)⟩

/-- The projection to a factor of a product of rings is surjective. -/
theorem surjective_of_bijective_pi (i : ι) : Function.Surjective (φ i) := fun t => by
  classical
  obtain ⟨r, hr⟩ := hφ.2 (Pi.single i t)
  exact ⟨r, (congrFun hr i).trans (Pi.single_eq_same i t)⟩

/-- A factor of a product of rings is flat over it. -/
theorem flat_of_bijective_pi (i : ι) : (φ i).Flat := by
  classical
  let := (φ i).toAlgebra
  show Module.Flat R (S i)
  choose s hs using fun t => hφ.2 (Pi.single i t)
  have hs₁ : ∀ t, φ i (s t) = t := fun t => (congrFun (hs t) i).trans (Pi.single_eq_same i t)
  have hs₀ : ∀ t j, j ≠ i → φ j (s t) = 0 := fun t j hj =>
    (congrFun (hs t) j).trans (Pi.single_eq_of_ne hj t)
  refine Module.Flat.of_retract
    ({ toFun := s, map_add' := fun a b => hφ.1 (funext fun j => ?_),
       map_smul' := fun a b => hφ.1 (funext fun j => ?_) } : S i →ₗ[R] R)
    (Algebra.linearMap R (S i)) (LinearMap.ext hs₁)
  · show φ j (s (a + b)) = φ j (s a + s b)
    obtain rfl | hj := eq_or_ne j i
    · rw [map_add, hs₁, hs₁, hs₁]
    · rw [map_add, hs₀ _ _ hj, hs₀ _ _ hj, hs₀ _ _ hj, add_zero]
  · show φ j (s (φ i a * b)) = φ j (a * s b)
    obtain rfl | hj := eq_or_ne j i
    · rw [map_mul, hs₁, hs₁]
    · rw [map_mul, hs₀ _ _ hj, hs₀ _ _ hj, mul_zero]

/-- The spectra of the factors cover the spectrum of a finite product. -/
theorem exists_mem_range_comap_of_bijective_pi [Fintype ι] (p : PrimeSpectrum R) :
    ∃ i, p ∈ Set.range (PrimeSpectrum.comap (φ i)) := by
  classical
  choose e he he' using exists_apply_eq_one φ hφ
  have h₁ : ∑ i, e i = 1 := hφ.1 (funext fun j => by
    dsimp only
    rw [map_sum, map_one, Finset.sum_eq_single j (fun i _ hi => he' i j hi.symm)
      (fun h => absurd (Finset.mem_univ j) h), he])
  obtain ⟨i, hi⟩ : ∃ i, e i ∉ p.asIdeal := not_forall.1 fun h => p.isPrime.ne_top
    ((Ideal.eq_top_iff_one _).2 (h₁ ▸ sum_mem fun i _ => h i))
  refine ⟨i, ?_⟩
  rw [range_comap_of_surjective _ _ (surjective_of_bijective_pi φ hφ i)]
  refine (PrimeSpectrum.mem_zeroLocus _ _).2 fun x hx => (p.isPrime.mem_or_mem ?_).resolve_left hi
  rw [show e i * x = 0 from hφ.1 (funext fun j => ?_)]
  · exact zero_mem _
  · dsimp only
    rw [map_mul, map_zero]
    obtain rfl | hj := eq_or_ne j i
    · rw [RingHom.mem_ker.1 hx, mul_zero]
    · rw [he' i j hj, zero_mul]

end RingHom

namespace LinearMap

variable {ι : Type*} {R : Type u} [CommRing R] {S : ι → Type u} [∀ i, CommRing (S i)]
  {φ : ∀ i, R →+* S i} {M : Type v} [AddCommGroup M] [Module R M] {N : ι → Type v}
  [∀ i, AddCommGroup (N i)] [∀ i, Module (S i) (N i)]

/-- A module that is the product of modules over the factors of a ring has them as base
changes. -/
theorem isSemilinearBaseChange_of_bijective_pi (hφ : Function.Bijective fun r i => φ i r)
    (g : ∀ i, M →ₛₗ[φ i] N i) (hg : Function.Bijective fun m i => g i m) (i : ι) :
    (g i).IsSemilinearBaseChange := by
  classical
  let := (φ i).toAlgebra
  refine (isSemilinearBaseChange_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_,
    fun y => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, (1 : S i) ⊗ₜ[R] m = z := by
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, tmul_zero _ _⟩
      | tmul s m =>
        obtain ⟨r, rfl⟩ := RingHom.surjective_of_bijective_pi φ hφ i s
        refine ⟨r • m, ?_⟩
        rw [tmul_smul, smul_tmul', Algebra.smul_def, mul_one]
        rfl
      | add a b ha hb =>
        obtain ⟨a, rfl⟩ := ha
        obtain ⟨b, rfl⟩ := hb
        exact ⟨a + b, tmul_add _ _ _⟩
    rw [tensorLift_tmul, one_smul] at hz
    obtain ⟨e, he, he'⟩ := RingHom.exists_apply_eq_one φ hφ i
    have hem : e • m = 0 := hg.1 (funext fun j => by
      dsimp only
      rw [map_smulₛₗ, map_zero]
      obtain rfl | hj := eq_or_ne j i
      · rw [hz, smul_zero]
      · rw [he' j hj, zero_smul])
    calc (1 : S i) ⊗ₜ[R] m = (e • (1 : S i)) ⊗ₜ[R] m := by
          rw [Algebra.smul_def, mul_one]
          exact congrArg (· ⊗ₜ[R] m) he.symm
      _ = 0 := by rw [smul_tmul, hem, tmul_zero]
  · obtain ⟨m, hm⟩ := hg.2 (Pi.single i y)
    refine ⟨1 ⊗ₜ m, ?_⟩
    rw [tensorLift_tmul, one_smul]
    exact (congrFun hm i).trans (Pi.single_eq_same i y)

end LinearMap
