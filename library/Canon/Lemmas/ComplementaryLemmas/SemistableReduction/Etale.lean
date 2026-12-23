import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Jacobian
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Étale maps of planes and of curves in them

## Main results

* `ComplementaryLemmas.SemistableReduction.etale_comp_aeval`: a polynomial map is étale where its Jacobian
  is invertible.
* `ComplementaryLemmas.SemistableReduction.etale_quotientMap`: an étale homomorphism is étale modulo an
  ideal of the source.
-/

open MvPolynomial

namespace ComplementaryLemmas.SemistableReduction

/-- An étale homomorphism is étale modulo an ideal of the source. -/
theorem etale_quotientMap {C T : Type*} [CommRing C] [CommRing T] {f : C →+* T} (hf : f.Etale)
    (I : Ideal C) : (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).Etale := by
  algebraize [f]
  have : Algebra.Etale (C ⧸ I) (T ⧸ I.map (algebraMap C T)) :=
    .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T I).symm
  exact RingHom.etale_algebraMap.2 this

/-- **The Jacobian criterion**: a polynomial map is étale where its Jacobian is invertible. -/
theorem etale_comp_aeval {k ι κ T : Type*} [CommRing k] [Fintype ι] [DecidableEq ι] [Finite κ]
    [CommRing T] [Algebra (MvPolynomial κ k) T] (e : ι ≃ κ) (Φ : ι → MvPolynomial κ k)
    (J : MvPolynomial κ k) [IsLocalization.Away J T]
    (h : (Matrix.of fun j i => pderiv (e j) (Φ i)).det ∣ J) :
    ((algebraMap (MvPolynomial κ k) T).comp (aeval (R := k) Φ).toRingHom).Etale := by
  let : Algebra (MvPolynomial ι k) T :=
    ((algebraMap (MvPolynomial κ k) T).comp (aeval (R := k) Φ).toRingHom).toAlgebra
  let : Algebra k T := ((algebraMap (MvPolynomial κ k) T).comp C).toAlgebra
  have : IsScalarTower k (MvPolynomial κ k) T := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (MvPolynomial ι k) T := .of_algebraMap_eq fun a =>
    congrArg (algebraMap (MvPolynomial κ k) T) ((aeval (R := k) Φ).commutes a).symm
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := T) (Submonoid.powers J)
  have : Algebra.FormallyEtale (MvPolynomial ι k) T := by
    refine FurtherTheory.formallyEtale_of_isUnit_det e (Φ := Φ)
      (fun i => congrArg _ (aeval_X Φ i)) ?_
    have := isUnit_of_dvd_unit (map_dvd (algebraMap (MvPolynomial κ k) T) h)
      (IsLocalization.Away.algebraMap_isUnit J)
    rwa [RingHom.map_det] at this
  have : Algebra.FinitePresentation (MvPolynomial κ k) T :=
    IsLocalization.Away.finitePresentation J
  have : Algebra.FinitePresentation k T := .trans k (MvPolynomial κ k) T
  have : Algebra.FinitePresentation (MvPolynomial ι k) T :=
    .of_restrict_scalars_finitePresentation k _ _
  exact RingHom.etale_algebraMap.2 ⟨inferInstance, inferInstance⟩

end ComplementaryLemmas.SemistableReduction
