/-
The integral classes of infinite complex projective space and of its square.
-/
import Canon.Lemmas.ComplementaryLemmas.ProjectiveSpace.Addition
import Canon.Lemmas.ComplementaryLemmas.ProjectiveSpace.Integral

/-!
# The integral classes of infinite complex projective space and of its square

The cohomology ring of the square of infinite complex projective space with coefficients in a
commutative ring `R` is the polynomial ring over `R` on the images of two integral classes.

## Main definitions and results

* `ComplementaryLemmas.ProjectiveSpace.squareClasses`: the integral classes.
* `ComplementaryLemmas.ProjectiveSpace.bijective_evenEval_squareClasses`: the cohomology ring.
* `ComplementaryLemmas.ProjectiveSpace.pathConnectedSpace_point`: projective space is path connected.
-/

open AlgebraicTopology OpenCochains

noncomputable section

namespace ComplementaryLemmas.ProjectiveSpace

variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)

/-- The image of `x` under a homomorphism of the coefficients. -/
theorem coefficientClassMap_x : coefficientClassMap σ 2 (x R) = x S :=
  coefficientClassMap_euler σ _

/-- Homomorphisms of the coefficients commute with pull-backs. -/
theorem coefficientClassMap_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ)
    (f : C(X, Y)) (a : singularCohomologyB R Y R n) :
    coefficientClassMap σ n (singularCohomologyB.map R R n f a) =
      singularCohomologyB.map S S n f (coefficientClassMap σ n a) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rfl

/-- The pull-backs of the integral class `x` along the projections of the square. -/
def squareClasses : ∀ i : Fin 2, singularCohomologyB ℤ (Point × Point) ℤ (![2, 2] i) :=
  classPair ℤ (singularCohomologyB.map ℤ ℤ 2 ContinuousMap.fst (x ℤ))
    (singularCohomologyB.map ℤ ℤ 2 ContinuousMap.snd (x ℤ))

variable (R) in
/-- **The cohomology ring of the square** is the polynomial ring on the images of two integral
classes. -/
theorem bijective_evenEval_squareClasses : Function.Bijective (evenEval R ![2, 2]
    (even_pair even_two even_two) fun i =>
      coefficientClassMap (Int.castRingHom R) (![2, 2] i) (squareClasses i)) := by
  convert bijective_evenEval_square R with i
  match i with
  | 0 => exact (coefficientClassMap_map _ 2 _ _).trans (congrArg _ (coefficientClassMap_x _))
  | 1 => exact (coefficientClassMap_map _ 2 _ _).trans (congrArg _ (coefficientClassMap_x _))

/-- Infinite complex projective space is path connected. -/
theorem pathConnectedSpace_point : PathConnectedSpace Point := by
  have := contractibleSpace_ne_zero
  exact Function.Surjective.pathConnectedSpace exists_line isOpenQuotientMap_line.continuous

end ComplementaryLemmas.ProjectiveSpace
