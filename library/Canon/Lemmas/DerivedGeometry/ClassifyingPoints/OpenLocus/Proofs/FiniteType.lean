import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.FiniteType
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.TorsorSliceAffine

/-!
# The trivial torsor is affine over the classifying stack of an affine algebraic group

Over a field of characteristic zero the classifying stack of an affine group of finite type has
loops the group, so the trivial torsor is an affine map to it.

## Main result

* `DerivedGeometry.isAffineMorphism_forget_trivialTorsor_of_finiteType`
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- **The trivial torsor is affine over a classifying stack of an affine algebraic group**, given
effective étale descent of affines. -/
theorem isAffineMorphism_forget_trivialTorsor_of_finiteType
    (hdesc : ∀ {T L : SSet.{u + 1}} (p : T ⟶ L) (r : L ⟶ animatedAlgebras k),
      leftFibrations p → leftFibrations r → IsDerivedStack (Over.mk (p ≫ r)) →
      ∀ (l₀ b : L _⦋0⦌) (e : SSet.Edge l₀ b), IsStronglyInitial l₀ →
        r.app _ e.edge ∈ etaleCoverings k →
        (∃ u : (pullback (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) p : SSet.{u + 1}) _⦋0⦌,
          IsStronglyInitial u) →
        ∃ t : T _⦋0⦌, IsStronglyInitial t)
    (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj) (hη : IsClassifyingStack k H η) :
    IsAffineMorphism (altSlice.forget
      (SSet.const (η.left.app _ (trivialTorsor k H)) : Δ[0] ⟶ BG.obj.left)) :=
  isAffineMorphism_forget_trivialTorsor η hdesc hη
    (isInitialOver_torsorArrows_of_finiteType hη _)

end DerivedGeometry
