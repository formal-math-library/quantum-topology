import Canon.Lemmas.DerivedGeometry.SingularSupport.AnnihilatesImageAt
import Canon.Lemmas.DerivedGeometry.SingularSupport.HomogeneousLocus
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Scaling points that annihilate images

A sum with coefficients of degree zero of classes of degree two is multiplied by the variable
under scaling, so the generic point of the orbit of a point that annihilates the image of classes
annihilates it too.

## Main results

* `DerivedGeometry.DG.AnnihilatesImageAt.genericScaling`: the theorem.
-/

universe u

open Polynomial CommDGAlgCat

noncomputable section

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
  [Fact (IsSemifree R')] {φ : R ⟶ R'} {p : PrimeSpectrum (SingularityRing R)}
  {q : PrimeSpectrum R'.zeroHomology}

/-- **Scaling a point that annihilates an image.** -/
theorem AnnihilatesImageAt.genericScaling (h : AnnihilatesImageAt φ p q) :
    AnnihilatesImageAt φ (DG.genericScaling R p) q := by
  obtain ⟨K, _, evalP, evalQ, hP, hQ, hcomp, hann⟩ := h
  let i : K[X] →+* FractionRing K[X] := algebraMap _ _
  have hi : Function.Injective i := IsFractionRing.injective _ _
  refine ⟨FractionRing K[X], inferInstance,
    i.comp ((mapRingHom evalP).comp (weightHom R).toRingHom), i.comp (C.comp evalQ), ?_, ?_,
    RingHom.ext fun a => ?_, fun m b ξ ξ' hc => ?_⟩
  · rw [RingHom.ker_comp_of_injective _ hi]
    ext f
    rw [mem_genericScaling_iff, RingHom.mem_ker]
    simp [Polynomial.ext_iff, ← hP]
  · rw [RingHom.ker_comp_of_injective _ hi, RingHom.ker_comp_of_injective _ C_injective, hQ]
  · refine congrArg i ?_
    show (weightHom R (algebraMap _ _ a)).map evalP = C (evalQ _)
    rw [AlgHom.commutes, Polynomial.algebraMap_apply, map_C]
    exact congrArg C (RingHom.congr_fun hcomp a)
  · have hsum := congrArg (fun x : K => C x * X) (hann m b ξ ξ' hc)
    simp only [map_sum, map_mul, Finset.sum_mul, map_zero, zero_mul] at hsum
    have h := congrArg i hsum
    rw [map_sum, map_zero] at h
    refine (Finset.sum_congr rfl fun l _ => ?_).trans h
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, weightHom_ι,
      map_mul, coe_mapRingHom, map_C, map_X]
    ring

end DerivedGeometry.DG

end
