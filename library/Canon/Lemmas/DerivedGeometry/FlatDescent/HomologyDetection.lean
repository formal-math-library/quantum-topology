import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyBaseChange
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Flat coverings detect the homology of modules

Along a flat map the homology of the base change of a semifree module is the base change of its
homology.  So if the spectra of a family of flat maps cover that of `H₀(A)`, a semifree module
over `A` has no homology in a degree when none of its base changes has.

## Main results

* `LinearMap.IsSemilinearBaseChange.map_eq_top`: elements killed by flat base change.
* `DerivedGeometry.SemifreeModule.homologyVanishes_of_baseChange`: detection along coverings.
-/

universe u

open CategoryTheory TensorProduct

namespace LinearMap

variable {R S M N : Type*} [CommRing R] [CommRing S] {φ : R →+* S} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N]

/-- An element that a flat base change kills has its annihilator generating the unit ideal. -/
theorem IsSemilinearBaseChange.map_eq_top {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange)
    (hφ : φ.Flat) {c : M} (hc : g c = 0) :
    Ideal.map φ (LinearMap.ker (toSpanSingleton R M c)) = ⊤ := by
  let := φ.toAlgebra
  have : Module.Flat R S := hφ
  set I : Ideal R := LinearMap.ker (toSpanSingleton R M c)
  have h₀ : (toSpanSingleton R M c).lTensor S ((1 : S) ⊗ₜ[R] (1 : R)) = 0 := by
    refine ((isSemilinearBaseChange_iff g).1 hg).1 ?_
    rw [lTensor_tmul, toSpanSingleton_apply, one_smul, tensorLift_tmul, hc, smul_zero, map_zero]
  obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact S
    (LinearMap.exact_subtype_ker_map (toSpanSingleton R M c)) _).1 h₀
  have hI : ∀ w : S ⊗[R] I, TensorProduct.rid R S (I.subtype.lTensor S w) ∈ I.map φ := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul s a =>
      show φ a.1 * s ∈ I.map φ
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φ a.2)
    | add a b ha hb => simpa only [map_add] using add_mem ha hb
  refine (Ideal.eq_top_iff_one _).2 ?_
  have := hI z
  rwa [hz, TensorProduct.rid_tmul, one_smul] at this

end LinearMap

namespace DerivedGeometry.SemifreeModule

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k}

/-- A semifree module has no homology in degree `n` if none of its base changes along a family of
flat maps has, the spectra of the family covering that of `H₀(A)`. -/
theorem homologyVanishes_of_baseChange {ι : Sort*} {B : ι → CommDGAlgCat.{u} k} (f : ∀ i, A ⟶ B i)
    (hf : ∀ i, CommDGAlgCat.IsFlatMap (f i))
    (hcover : ∀ p : PrimeSpectrum A.zeroHomology, ∃ i,
      p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap (f i)).toRingHom))
    (M : SemifreeModule A.obj) {n : ℤ}
    (h : ∀ i, (M.baseChange (f i).hom).toDGModule.HomologyVanishes n) :
    M.toDGModule.HomologyVanishes n := by
  intro x hx
  let c : M.toDGModule.homology n := QuotientAddGroup.mk ⟨x, hx⟩
  suffices hc : c = 0 from AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 hc)
  by_contra hne
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal
    (LinearMap.ker (LinearMap.toSpanSingleton A.zeroHomology _ c)) fun htop => hne (by
      have := (Ideal.eq_top_iff_one _).1 htop
      rwa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at this)
  obtain ⟨i, q, hq⟩ := hcover ⟨P, hP.isPrime⟩
  have h₀ : baseChangeHomology (f i) M n c = 0 := by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (baseChangeHomology (f i) M n c)
    rw [← hy]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 (h i y.2))
  have htop := LinearMap.IsSemilinearBaseChange.map_eq_top
    (isSemilinearBaseChange_baseChangeHomology (hf i) M n)
    (hf i).flat_zeroHomologyMap h₀
  refine q.isPrime.ne_top (top_le_iff.1 (htop.symm.le.trans (Ideal.map_le_iff_le_comap.2 ?_)))
  exact hle.trans (congrArg PrimeSpectrum.asIdeal hq).ge

end DerivedGeometry.SemifreeModule
