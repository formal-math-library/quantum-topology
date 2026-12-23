import Canon.Lemmas.DerivedGeometry.EtaleLift.CellProjective
import Canon.Lemmas.DerivedGeometry.EtaleLift.LocalTests
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth

/-!
# Tests of flat extensions that are smooth on `H₀`

A cell extension that is flat and smooth on `H₀` has only null tests in positive degrees: they
are null where it is standard smooth, and the linear complex in degree zero has projective
cokernel.

## Main results

* `CommDGAlgCat.exists_zeroHomologyEquiv`: the two readings of `H₀`.
* `DerivedGeometry.CellExtension.nullTests_of_isFlatMap_of_smooth`: nullity of the tests.
-/

universe u

open CategoryTheory DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k]

/-- `H₀` as a quotient of cycles is `H₀` inside the homology algebra. -/
theorem exists_zeroHomologyEquiv (A : CommDGAlgCat.{u} k) :
    ∃ e : A.zeroHomology ≃+* A.homologyZero,
      ∀ z, e (A.toZeroHomology z) = zeroCycleClass A z := by
  have hker : RingHom.ker (zeroCycleClass A) = A.zeroBoundaries := by
    ext z
    rw [RingHom.mem_ker, zeroCycleClass_eq_zero_iff]
    exact Iff.rfl
  let f : A.zeroHomology →+* A.homologyZero :=
    Ideal.Quotient.lift A.zeroBoundaries (zeroCycleClass A) fun z hz => by
      rwa [← hker, RingHom.mem_ker] at hz
  refine ⟨RingEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun t ht => ?_, fun t => ?_⟩,
    fun z => rfl⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := A.zeroBoundaries) t
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hker ▸ RingHom.mem_ker.2 ht)
  · obtain ⟨z, rfl⟩ := zeroCycleClass_surjective t
    exact ⟨A.toZeroHomology z, rfl⟩

end CommDGAlgCat

namespace DerivedGeometry.CellExtension

open CommDGAlgCat

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} {E : CellExtension R}
  (GA : FreeGenerators E.total)

/-- **Flat extensions that are smooth on `H₀` have null tests in positive degrees.** -/
theorem nullTests_of_isFlatMap_of_smooth (hR : IsSemifree R) (hflat : IsFlatMap E.incl)
    (hs : (mapZeroHomology E.incl).toRingHom.Smooth) {j : ℕ} (hj : 1 ≤ j) :
    NullTests E.incl GA.classZero j := by
  obtain ⟨GR⟩ := FreeGenerators.nonempty_of_isSemifree hR
  obtain ⟨eR, heR⟩ := exists_zeroHomologyEquiv R
  obtain ⟨eB, heB⟩ := exists_zeroHomologyEquiv E.total
  have hmap : homologyZeroMap E.incl =
      eB.toRingHom.comp ((mapZeroHomology E.incl).toRingHom.comp eR.symm.toRingHom) := by
    refine RingHom.ext fun c => ?_
    obtain ⟨c, rfl⟩ := zeroCycleClass_surjective c
    rw [homologyZeroMap_zeroCycleClass, RingHom.comp_apply, RingHom.comp_apply,
      show eR.symm.toRingHom (zeroCycleClass R c) = R.toZeroHomology c from
        eR.symm_apply_eq.2 (heR c).symm]
    exact (heB _).symm
  have hs' : (homologyZeroMap E.incl).Smooth := by
    rw [hmap]
    exact ((RingHom.Smooth.of_bijective (f := eR.symm.toRingHom) eR.symm.bijective).comp hs).comp
      (RingHom.Smooth.of_bijective (f := eB.toRingHom) eB.bijective)
  obtain ⟨s, hs₁, hs₂⟩ := RingHom.Smooth.locally_isStandardSmooth hs'
  refine E.nullTests_of_local GA.classZero (fun _ => GA.classZero_of_ne) GA.classZero_d
    (eB.symm '' s) ?_
    (projective_cokernel GA (fun m hm a ha => GR.eq_zero_of_neg hm ha) hs.formallySmooth) ?_ hj
  · have h := congrArg (Ideal.map eB.symm.toRingHom) hs₁
    rwa [Ideal.map_span, Ideal.map_top] at h
  rintro _ ⟨x, hx, rfl⟩ i hi N _ _ _ _ hN D hD hDd
  obtain ⟨c, rfl⟩ := zeroCycleClass_surjective x
  refine exists_primitive_of_isStandardSmooth hR (CellExtension.isSemifree_total E hR)
    (E.hasSectionLifts fun m hm a ha => GR.eq_zero_of_neg hm ha) hflat c ?_
    (fun _ => GA.classZero_of_ne) GA.classZero_d ?_ (by omega) hD hDd
  · exact hs₂ _ hx
  · rwa [classZero_val, ← eB.symm_apply_apply (E.total.toZeroHomology c), heB]

end DerivedGeometry.CellExtension
