import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyFlatness
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Homology
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Inverting a cycle is a flat map

Inverting a cycle `a` of degree zero in a dg algebra inverts its class in every homology group:
homology in degree zero becomes the localisation at the class, and every homology module is
localised with it.  So the inclusion is a flat map.

## Main results

* `DerivedGeometry.Localisation.isLocalization_homologyZeroMap`;
* `DerivedGeometry.Localisation.isFlatMap_incl`.
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

/-- A semilinear map over a localisation at `r` that is surjective up to powers of `r`, with
kernel killed by powers of `r`, is a base change. -/
theorem LinearMap.isSemilinearBaseChange_of_away {R S M N : Type*} [CommRing R] [CommRing S]
    {φ : R →+* S} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] (g : M →ₛₗ[φ] N)
    (r : R) (hloc : letI := φ.toAlgebra; IsLocalization.Away r S)
    (hsurj : ∀ y : N, ∃ (m : ℕ) (x : M), φ (r ^ m) • y = g x)
    (hker : ∀ x : M, g x = 0 → ∃ m : ℕ, r ^ m • x = 0) : g.IsSemilinearBaseChange := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f : M →ₗ[R] N :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x }
  have : IsLocalizedModule (Submonoid.powers r) f := by
    refine ⟨fun ⟨_, m, hm⟩ => ?_, fun y => ?_, fun {x y} h => ?_⟩
    · subst hm
      have hu : IsUnit (algebraMap R S (r ^ m)) :=
        IsLocalization.map_units S (⟨r ^ m, m, rfl⟩ : Submonoid.powers r)
      refine (Module.End.isUnit_iff _).2 ?_
      exact hu.smul_bijective
    · obtain ⟨m, x, hx⟩ := hsurj y
      exact ⟨⟨x, ⟨_, m, rfl⟩⟩, hx⟩
    · obtain ⟨m, hm⟩ := hker (x - y) ((map_sub g x y).trans (sub_eq_zero.2 h))
      exact ⟨⟨_, m, rfl⟩, sub_eq_zero.1 ((smul_sub _ _ _).symm.trans hm)⟩
  exact IsLocalizedModule.isBaseChange (Submonoid.powers r) S f

namespace DerivedGeometry.Localisation

set_option synthInstance.maxHeartbeats 100000

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (a : A.zeroCycles)

/-- The class of the cycle times that of the adjoined variable is one. -/
theorem homologyZeroMap_mul_inverse :
    homologyZeroMap (incl a) (zeroCycleClass A a) * zeroCycleClass (algebra a) (inverse a) = 1 := by
  rw [homologyZeroMap_zeroCycleClass, ← map_mul, ← map_one (zeroCycleClass (algebra a)),
    ← sub_eq_zero, ← map_sub, zeroCycleClass_eq_zero_iff_mem]
  refine ⟨(inverterCells a).gen PUnit.unit, (inverterCells a).gen_mem PUnit.unit, ?_⟩
  refine (CellExtension.ofCycles_d_gen _ _ _ _ PUnit.unit).trans ?_
  show (inverterCells a).incl.hom.toAlgHom
    ((inverseCells A).incl.hom.toAlgHom a.1 * (inverseCycle A).1 - 1) = _
  rw [map_sub, map_mul, map_one]
  rfl

/-- A power of the class of the cycle, as a scalar on the homology of the localisation. -/
theorem pow_smul_toHomologyModule {q : ℤ} (x : homogeneousCycles (algebra a) q) (m : ℕ) :
    homologyZeroMap (incl a) (zeroCycleClass A a ^ m) • toHomologyModule (algebra a) q x =
      toHomologyModule (algebra a) q ⟨x.1 * (zeroCyclesMap (incl a) (a ^ m)).1,
        mul_zeroCycle_mem_cycles x.2 _⟩ := by
  rw [← map_pow, homologyZeroMap_zeroCycleClass]
  exact (toHomologyModule_mul q x _).symm

/-- Every class of the localisation is an old one over a power of the class of the cycle. -/
theorem exists_pow_smul_eq {q : ℤ} (y : (algebra a).homologyModule q) :
    ∃ (m : ℕ) (x : A.homologyModule q),
      homologyZeroMap (incl a) (zeroCycleClass A a ^ m) • y = homologyModuleMap (incl a) q x := by
  obtain ⟨y, rfl⟩ := toHomologyModule_surjective q y
  obtain ⟨m, z, hz, h⟩ := exists_cycle_eq a y.2
  refine ⟨m, toHomologyModule A q ⟨z, hz⟩, ?_⟩
  rw [pow_smul_toHomologyModule, homologyModuleMap_toHomologyModule, ← sub_eq_zero, ← map_sub,
    toHomologyModule_eq_zero_iff]
  exact h

/-- An old class that dies is killed by a power of the class of the cycle. -/
theorem exists_pow_smul_eq_zero {q : ℤ} (x : A.homologyModule q)
    (hx : homologyModuleMap (incl a) q x = 0) :
    ∃ m : ℕ, zeroCycleClass A a ^ m • x = 0 := by
  obtain ⟨z, rfl⟩ := toHomologyModule_surjective q x
  rw [homologyModuleMap_toHomologyModule, toHomologyModule_eq_zero_iff] at hx
  obtain ⟨m, hm⟩ := exists_pow_mul_mem_boundaries a z.2 hx
  refine ⟨m, ?_⟩
  rw [← map_pow, ← toHomologyModule_mul, toHomologyModule_eq_zero_iff]
  exact hm

/-- `H₀` of the localisation is `H₀` localised at the class of the cycle. -/
theorem isLocalization_homologyZeroMap :
    letI := (homologyZeroMap (incl a)).toAlgebra
    IsLocalization.Away (zeroCycleClass A a) (algebra a).homologyZero := by
  let := (homologyZeroMap (incl a)).toAlgebra
  refine IsLocalization.Away.mk _ (.of_mul_eq_one _ (homologyZeroMap_mul_inverse a))
    (fun h => ?_) fun x y hxy => ?_
  · obtain ⟨m, x, hx⟩ := exists_pow_smul_eq a
      (⟨h.1, h.2⟩ : (algebra a).homologyModule 0)
    refine ⟨m, ⟨x.1, x.2⟩, ?_⟩
    rw [mul_comm, ← map_pow]
    exact Subtype.ext (congrArg Subtype.val hx :)
  · obtain ⟨m, hm⟩ := exists_pow_smul_eq_zero a (⟨(x - y).1, (x - y).2⟩ : A.homologyModule 0)
      (Subtype.ext (congrArg Subtype.val
        (show homologyZeroMap (incl a) (x - y) = 0 from
          (map_sub _ x y).trans (sub_eq_zero.2 hxy)) :))
    refine ⟨m, sub_eq_zero.1 ((mul_sub _ _ _).symm.trans ?_)⟩
    exact Subtype.ext (congrArg Subtype.val hm :)

/-- **Inverting a cycle is a flat map.** -/
theorem isFlatMap_incl : IsFlatMap (incl a) := by
  let := (homologyZeroMap (incl a)).toAlgebra
  have hloc := isLocalization_homologyZeroMap a
  exact ⟨IsLocalization.flat _ (Submonoid.powers (zeroCycleClass A a)), fun n =>
    LinearMap.isSemilinearBaseChange_of_away _ (zeroCycleClass A a) hloc
      (exists_pow_smul_eq a) (exists_pow_smul_eq_zero a)⟩

end DerivedGeometry.Localisation

end
