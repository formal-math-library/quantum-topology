import Canon.Lemmas.DerivedGeometry.SingularSupport.SingularityMap
import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.RingHom.Etale

/-!
# The points at which an affine is ramified over the ground ring

Along étale maps the singularities over the points of `Spec H₀(A)` at which `H₀(A)` is ramified over
the ground ring correspond.  Along smooth maps they do not: the affine line is ramified everywhere
over the point.

## Main definitions

* `DerivedGeometry.DG.ramifiedLocus A`

## Main results

* `Module.mem_support_tensorProduct_iff`: the support of a base change.
* `DerivedGeometry.DG.mem_ramifiedLocus_iff_of_etale`
* `DerivedGeometry.DG.ramifiedLocus_eq_empty_iff`
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat TensorProduct

/-- The support of the base change of a finite module is the preimage of its support. -/
theorem Module.mem_support_tensorProduct_iff {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module.Finite A M] (q : PrimeSpectrum B) :
    q ∈ Module.support B (B ⊗[A] M) ↔
      PrimeSpectrum.comap (algebraMap A B) q ∈ Module.support A M := by
  let p := PrimeSpectrum.comap (algebraMap A B) q
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct]
  let K := p.asIdeal.ResidueField
  let L := q.asIdeal.ResidueField
  let e₁ : L ⊗[B] (B ⊗[A] M) ≃ₗ[L] L ⊗[A] M := AlgebraTensorModule.cancelBaseChange A B L L M
  algebraize [Ideal.ResidueField.map p.asIdeal q.asIdeal (algebraMap A B) rfl]
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun a =>
    (Ideal.ResidueField.map_algebraMap _ _ _ _ a).symm
  let e₂ : L ⊗[K] (K ⊗[A] M) ≃ₗ[L] L ⊗[A] M := AlgebraTensorModule.cancelBaseChange A K L L M
  rw [e₁.nontrivial_congr, ← e₂.nontrivial_congr]
  exact Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right K L

namespace DerivedGeometry

noncomputable section

namespace DG

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

/-- The points of the singularities of `A` over the points of `Spec H₀(A)` at which it is ramified
over the ground ring: the differentials of `H₀(A)` do not vanish there. -/
def ramifiedLocus (A : CommDGAlgCat.{u} k) [Fact (IsSemifree A)] :
    Set (PrimeSpectrum (SingularityRing A)) :=
  PrimeSpectrum.comap (algebraMap (zeroHomology A) (SingularityRing A)) ⁻¹'
    Module.support (zeroHomology A) Ω[zeroHomology A⁄k]

/-- There are none exactly when `H₀(A)` is unramified over the ground ring. -/
theorem ramifiedLocus_eq_empty_iff [Fact (IsSemifree A)] :
    ramifiedLocus A = ∅ ↔ Algebra.FormallyUnramified k (zeroHomology A) := by
  have h : Function.Surjective
      (PrimeSpectrum.comap (algebraMap (zeroHomology A) (SingularityRing A))) := fun p =>
    ⟨PrimeSpectrum.comap (SymmetricAlgebra.algebraMapInv :
      SingularityRing A →ₐ[zeroHomology A] zeroHomology A).toRingHom p,
      PrimeSpectrum.ext (Ideal.ext fun x => by
        show SymmetricAlgebra.algebraMapInv
          (algebraMap (zeroHomology A) (SingularityRing A) x) ∈ p.asIdeal ↔ _
        rw [SymmetricAlgebra.algebraMap_leftInverse])⟩
  rw [ramifiedLocus, Set.preimage_eq_empty_iff, h.range_eq, Set.disjoint_univ,
    Module.support_eq_empty_iff, Algebra.formallyUnramified_iff]

/-- A point over another lies over the same point of the spectrum of `H₀`. -/
theorem comap_zeroHomologyMap_of_liesOver [Fact (IsSemifree A)] [Fact (IsSemifree B)] {φ : A ⟶ B}
    {q : PrimeSpectrum (SingularityRing B)} {p : PrimeSpectrum (SingularityRing A)}
    (h : LiesOver φ q p) :
    PrimeSpectrum.comap (zeroHomologyMap φ).toRingHom
        (PrimeSpectrum.comap (algebraMap _ (SingularityRing B)) q) =
      PrimeSpectrum.comap (algebraMap _ (SingularityRing A)) p :=
  PrimeSpectrum.ext (Ideal.ext fun c => (mem_iff_of_liesOver h
    (((singularCodifferential φ).commutes _).trans
      (singularityProjection_algebraMap φ c).symm)).symm)

/-- Along a map that is étale on `H₀` these points correspond. -/
theorem mem_ramifiedLocus_iff_of_etale [Fact (IsSemifree A)] [Fact (IsSemifree B)]
    [Algebra.FiniteType k (zeroHomology A)] {φ : A ⟶ B} (hφ : (zeroHomologyMap φ).toRingHom.Etale)
    {q : PrimeSpectrum (SingularityRing B)} {p : PrimeSpectrum (SingularityRing A)}
    (h : LiesOver φ q p) :
    q ∈ ramifiedLocus B ↔ p ∈ ramifiedLocus A := by
  algebraize [(zeroHomologyMap φ).toRingHom]
  have : IsScalarTower k (zeroHomology A) (zeroHomology B) :=
    IsScalarTower.of_algebraMap_eq fun c => ((zeroHomologyMap φ).commutes c).symm
  have e := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (zeroHomology A)
    (zeroHomology B)).support_eq
  rw [ramifiedLocus, ramifiedLocus, Set.mem_preimage, Set.mem_preimage, ← e,
    Module.mem_support_tensorProduct_iff, ← comap_zeroHomologyMap_of_liesOver h]
  rfl

end DG

end

end DerivedGeometry
