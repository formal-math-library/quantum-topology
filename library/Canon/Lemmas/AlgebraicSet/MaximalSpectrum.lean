/-
The Zariski topology of an affine algebraic set and the maximal spectrum of its algebra.
-/
import Canon.Lemmas.AlgebraicSet.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Maximal.Topology

/-!
# An affine algebraic set and the maximal spectrum

A point of an algebraic set gives a maximal ideal of the algebra of regular functions, the vanishing
ideal of the point.  The Zariski topology of the set is induced from the maximal spectrum by this
map.  If the set consists of all points of a finitely generated algebra over an algebraically closed
field, it is the maximal spectrum.

## Main results

* `AlgebraicSet.zariskiTopology_eq_induced_maximalSpectrum`
* `AlgebraicSet.isHomeomorph_pointIdeal`

This file contains lemmas and auxiliary definitions only.
-/

open Topology

namespace AlgebraicSet

variable {k : Type*} [Field k] {V : Type*} (A : Subalgebra k (V → k))

/-- The maximal ideal of a point: the regular functions that vanish there. -/
def pointIdeal (x : V) : MaximalSpectrum A :=
  ⟨vanishingIdeal A {x}, vanishingIdeal_singleton_isMaximal A x⟩

/-- **The Zariski topology comes from the maximal spectrum**: it is induced by the map that sends a
point to the maximal ideal of the regular functions that vanish there. -/
theorem zariskiTopology_eq_induced_maximalSpectrum :
    zariskiTopology A = MaximalSpectrum.zariskiTopology.induced (pointIdeal A) := by
  refine TopologicalSpace.ext_isClosed fun Z => ?_
  rw [isClosed_iff, MaximalSpectrum.zariskiTopology, induced_compose, isClosed_induced_iff]
  have h (S : Set A) :
      MaximalSpectrum.toPrimeSpectrum ∘ pointIdeal A ⁻¹' PrimeSpectrum.zeroLocus S =
        zeroLocus A S := by
    ext x
    exact forall₂_congr fun f _ => mem_vanishingIdeal_singleton A
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨_, PrimeSpectrum.isClosed_zeroLocus S, h S⟩
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus C).1 hC
    exact ⟨S, h S⟩

/-- **An affine algebraic set is the maximal spectrum of its algebra**: if the field is
algebraically closed, the algebra is finitely generated and separates the points, and each of its
homomorphisms to the field is the evaluation at a point, then the map to the maximal spectrum is a
homeomorphism. -/
theorem isHomeomorph_pointIdeal [IsAlgClosed k] [Algebra.FiniteType k A]
    (hsep : ∀ x y : V, (∀ f : A, (f : V → k) x = (f : V → k) y) → x = y)
    (hsurj : ∀ φ : A →ₐ[k] k, ∃ x : V, ∀ f : A, φ f = (f : V → k) x) :
    @IsHomeomorph _ _ (zariskiTopology A) _ (pointIdeal A) := by
  let _ := zariskiTopology A
  refine isHomeomorph_iff_isEmbedding_surjective.2
    ⟨⟨⟨zariskiTopology_eq_induced_maximalSpectrum A⟩, fun x y h => ?_⟩, fun m => ?_⟩
  · exact vanishingIdeal_singleton_injective A hsep (congrArg MaximalSpectrum.asIdeal h)
  · have := m.isMaximal
    obtain ⟨x, hx⟩ := exists_vanishingIdeal_singleton_eq A hsurj m.asIdeal
    exact ⟨x, MaximalSpectrum.ext hx⟩

end AlgebraicSet
