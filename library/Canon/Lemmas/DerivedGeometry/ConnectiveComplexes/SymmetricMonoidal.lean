import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.Pushforward
import Canon.Lemmas.InfinityCat.FullSubfamilySegal

/-!
# The connective complexes are a symmetric monoidal infinity-category

The connective tuples of `Vect` are closed under pushforward, and a tuple is connective as soon
as its members are, so they span a symmetric monoidal full subcategory.

## Main results

* `DerivedGeometry.isSymmetricMonoidal_connectiveVectProj`.
* `DerivedGeometry.isSymMonFunctor_connectiveVect_ι`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

namespace DerivedGeometry

variable (k : Type u) [Field k] [CharZero k]

/-- **The connective complexes are symmetric monoidal under the tensor product.** -/
theorem isSymmetricMonoidal_connectiveVectProj : IsSymmetricMonoidal (connectiveVectProj k) := by
  let R := groundSemifree k
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  refine isSymmetricMonoidal_fullSubfamily
    (isSymmetricMonoidal_modProj R).isCoCartesianFibration isPushforwardClosed_connectiveVect
    fun n => ⟨memberMap R n, fun i => isAssociatedFunctor_memberMap R n i,
      isIso_pi_lift_memberMap R n, fun x hx => ?_⟩
  intro a l hl
  revert a
  rw [tupleOf_fibre_pt x]
  intro b
  have h := hx b
  change ∀ a, ∀ i : ℤ, i < 0 → ((tupleOf ((moduleCategoryIncl R).app _
    ((memberMap R n b).app _ x))).obj a).toDGModule.HomologyVanishes i at h
  rw [tupleOf_moduleCategoryIncl R] at h
  exact h (⟨0, Nat.one_pos⟩ : Fin 1) l hl

/-- The inclusion of the connective complexes in all complexes is symmetric monoidal. -/
theorem isSymMonFunctor_connectiveVect_ι :
    IsSymMonFunctor (connectiveVectProj k) (vectProj k) (connectiveVect k).ι :=
  isSymMonFunctor_fullSubfamily_ι
    (let : Algebra ℚ k := DivisionRing.toRatAlgebra
     (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration)
    isPushforwardClosed_connectiveVect

end DerivedGeometry
