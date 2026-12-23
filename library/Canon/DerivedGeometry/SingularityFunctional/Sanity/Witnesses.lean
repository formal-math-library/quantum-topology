import Canon.DerivedGeometry.SingularityFunctional

/-!
# Functionals as maps to the ring of values

For the tests of the points of the singularities: the algebra of an affine over a prestack, and the
map from the functions on the singularities to `K` that a functional gives.

## Main definitions

* `DerivedGeometry.SingularityFunctionalSanity.algebraAt`
* `DerivedGeometry.SingularityFunctionalSanity.ringPoint`
-/

namespace DerivedGeometry.SingularityFunctionalSanity

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat DG Prestack

noncomputable section

variable {k : Type u} [CommRing k]

/-- The algebra of a dg point. -/
abbrev algebraAt {Y : Prestack k} (x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) : CommDGAlgCat.{u} k :=
  (algebraOf ((dgPoints.algebra Y).app _ x)).1

variable {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)] {K K' : Type u} [CommRing K] [CommRing K']

/-- The map from the functions on the singularities to `K` which a functional gives. -/
def ringPoint (ev : zeroHomology R →+* K) (A : singularityFunctionals ev) :
    SingularityRing R →+* K :=
  letI : Algebra (zeroHomology R) K := ev.toAlgebra
  (SymmetricAlgebra.lift ({ toFun := A.1, map_add' := map_add A.1, map_smul' := A.2 } :
    DegreeTwoClass R →ₗ[zeroHomology R] K)).toRingHom

/-- On functions on the affine it is evaluation. -/
theorem ringPoint_algebraMap (ev : zeroHomology R →+* K) (A : singularityFunctionals ev)
    (r : zeroHomology R) : ringPoint ev A (algebraMap _ (SingularityRing R) r) = ev r :=
  letI : Algebra (zeroHomology R) K := ev.toAlgebra
  AlgHom.commutes _ r

/-- On the classes of degree two it is the functional. -/
theorem ringPoint_ι (ev : zeroHomology R →+* K) (A : singularityFunctionals ev)
    (ξ : DegreeTwoClass R) : ringPoint ev A (SymmetricAlgebra.ι _ _ ξ) = A.1 ξ :=
  letI : Algebra (zeroHomology R) K := ev.toAlgebra
  SymmetricAlgebra.lift_ι_apply _ ξ

/-- The map of one functional is that of another followed by a map of values if their values on
classes correspond. -/
theorem ringPoint_eq_comp_iff {ev : zeroHomology R →+* K} {ev' : zeroHomology R →+* K'}
    {γ : K →+* K'} (hγ : ∀ r, γ (ev r) = ev' r) (A : singularityFunctionals ev)
    (A' : singularityFunctionals ev') :
    ringPoint ev' A' = γ.comp (ringPoint ev A) ↔ ∀ ξ, A'.1 ξ = γ (A.1 ξ) := by
  refine ⟨fun h ξ => ?_, fun h => RingHom.ext fun x => ?_⟩
  · rw [← ringPoint_ι, h, RingHom.comp_apply, ringPoint_ι]
  · rw [RingHom.comp_apply]
    induction x using SymmetricAlgebra.induction with
    | algebraMap r => rw [ringPoint_algebraMap, ringPoint_algebraMap, hγ]
    | ι ξ => rw [ringPoint_ι, ringPoint_ι, h]
    | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

end

end DerivedGeometry.SingularityFunctionalSanity
