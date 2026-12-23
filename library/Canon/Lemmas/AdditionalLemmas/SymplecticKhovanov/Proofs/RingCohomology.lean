import Canon.Lemmas.Supplements.SymplecticKhovanov.CochainCohomology
import Canon.Lemmas.FurtherProofs.SeidelSmith.Proofs.SignedInvariance

/-!
# Symplectic Khovanov cohomology over a commutative ring is a link invariant

Every data for a braid have a symplectic Khovanov cohomology over every commutative ring, such as
the integers, and this graded module depends only on the oriented link that the closed braid is.

## Main results

* `AdditionalLemmas.SymplecticKhovanov.exists_isCohomologyOver`
* `AdditionalLemmas.SymplecticKhovanov.nonempty_equiv_of_isCohomologyOver`
-/

open Braid Supplements SymplecticKhovanov
open scoped Manifold

namespace AdditionalLemmas.SymplecticKhovanov

variable {n n' : ℕ} {β : BraidGroup n} {β' : BraidGroup n'}

/-- **The cohomology exists** over every commutative ring, for all data of a braid. -/
theorem exists_isCohomologyOver (hn : 1 ≤ n) (D : InvariantData n β) (R : Type) [CommRing R] :
    ∃ V : ℤ → ModuleCat.{0} R, D.IsCohomologyOver R V := by
  obtain ⟨o⟩ := SeidelSmith.nonempty_orientations hn D
  exact ⟨fun k => .of R (D.cohomologyOver R o k), (isCohomologyOver_iff D o).2 fun _ => ⟨.refl R _⟩⟩

/-- **The cohomology over a commutative ring is a link invariant**: braids whose closures are
isotopic as oriented links have isomorphic cohomology in each degree, whatever the data. -/
theorem nonempty_equiv_of_isCohomologyOver (hn : 1 ≤ n) (hn' : 1 ≤ n') {c : ℕ}
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c}
    (hK : IsClosure β K) (hK' : IsClosure β' K') (h : K.Equivalent K') {R : Type} [CommRing R]
    {D : InvariantData n β} {D' : InvariantData n' β'} {V V' : ℤ → ModuleCat.{0} R}
    (hV : D.IsCohomologyOver R V) (hV' : D'.IsCohomologyOver R V') (k : ℤ) :
    Nonempty (V k ≃ₗ[R] V' k) := by
  have ⟨o, _⟩ := hV
  have ⟨o', _⟩ := hV'
  obtain ⟨e⟩ := (isCohomologyOver_iff D o).1 hV k
  obtain ⟨e'⟩ := (isCohomologyOver_iff D' o').1 hV' k
  obtain ⟨f⟩ := SeidelSmith.nonempty_cohomologyOver_equiv hn hn' hK hK' h R D D' o o' k
  exact ⟨e.symm.trans (f.trans e')⟩

end AdditionalLemmas.SymplecticKhovanov
