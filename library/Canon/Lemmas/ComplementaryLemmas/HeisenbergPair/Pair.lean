/-
The Harish-Chandra pair of the Heisenberg algebra and its Fock module.
-/
import Canon.Lemmas.ComplementaryLemmas.HeisenbergPair.Fock
import Canon.RepresentationTheory.Lie.HarishChandraPair

/-!
# The Harish-Chandra pair of the Heisenberg algebra

The Heisenberg algebra `k((t)) ⊕ k` and the group of invertible power series form a Harish-Chandra
pair: that of the loops and the arcs of the multiplicative group.  The Fock space is a module over
the pair, and the central element acts on it as the identity (`one_lie`).

## Main definitions

All names are in `ComplementaryLemmas.HeisenbergPair`.

* `pair`: the Harish-Chandra pair.
* `fock`: the Fock space as a module over the pair.
-/

noncomputable section

open HopfAlgebra LieAlgebra PowerSeries

namespace ComplementaryLemmas.HeisenbergPair

open RegularFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A commutative group acts trivially on its Lie algebra. -/
theorem adjoint_eq_self {k K : Type*} [Field k] [CommGroup K] (S : RegularFunctions k K) (x : K)
    (ξ : PointDerivation k S.Ring) : PointDerivation.adjoint (S.eval x) ξ = ξ :=
  PointDerivation.ext fun f ↦ by
    have h : pointConjugation (S.eval x) f = f := Ring.ext fun y ↦ by
      rw [eval_pointConjugation, mul_comm x, mul_inv_cancel_right]
    rw [PointDerivation.adjoint_apply, h]

variable (k : Type*) [Field k] [CharZero k]

/-- Different power series are different elements of the Heisenberg algebra. -/
theorem inclusion_injective : Function.Injective (inclusion k) := fun p q h ↦
  HahnSeries.ofPowerSeries_injective <| by
    simpa only [coords_inclusion] using congrArg (fun x ↦ (coords k x).1) h

/-- The Harish-Chandra pair of the Heisenberg algebra `k((t)) ⊕ k` and the group of invertible power
series. -/
def pair : HarishChandraPair k (Heisenberg k) k⟦X⟧ˣ where
  regular := powerSeriesUnits k
  Ad := (adjoint k).toHomUnits
  map_lie := adjoint_lie
  lieAlgebra := (inclusion k).range
  lieEquiv := powerSeriesUnitsLieEquiv.trans (LieEquiv.ofInjective (inclusion k)
    (inclusion_injective k))
  lieEquiv_adjoint u ξ := by
    rw [adjoint_eq_self]
    exact (adjoint_inclusion u _).symm
  exists_hasDerivative x hx := by
    obtain ⟨ℓ, hℓ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k x).1 hx)
    exact ⟨ℓ, hℓ, isAlgebraic_adjoint.hasDerivative ℓ⟩

/-- The Fock space as a module over the Harish-Chandra pair of the Heisenberg algebra. -/
def fock : (pair k).GKModule (FockSpace k) where
  rep := fockRepresentation k
  locallyFinite := isAlgebraic_fockRepresentation.locallyFinite
  hasDerivative := isAlgebraic_fockRepresentation.hasDerivative
  rep_lie := fockRepresentation_lie

end ComplementaryLemmas.HeisenbergPair
