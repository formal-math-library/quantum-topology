/-
Change of coefficients in the cellular chain complex of a space over a CW complex.
-/
import Canon.Lemmas.CWComplex.FilteredMap
import Canon.Lemmas.SingularHomology.CoefficientChange

/-!
# Change of coefficients in cellular chain complexes

A ring homomorphism `ρ : R → S` of commutative rings induces additive maps from the cellular
chains with coefficients in `R` of a space over a CW complex to those with coefficients in `S`
(see `AlgebraicTopology.relativeHomology.changeCoeff`).  They commute with the cellular
differentials and with the maps induced by filtered maps, and for injective `ρ` they send the
chain of a lifted cell to the chain of the same cell.  With `ρ` the homomorphism from the
integers this compares the integral cellular chains with the real ones.

## Main results

* `Topology.RelCWComplex.changeCoeff_cellularDifferential`: the cellular differential.
* `Topology.RelCWComplex.changeCoeff_cellClass`: the chain of a lifted cell.
* `Topology.RelCWComplex.changeCoeff_filteredChainMap`: the map of a filtered map.
-/

open CategoryTheory AlgebraicTopology Set

universe u u' v w

namespace Topology.RelCWComplex

variable {R : Type v} {S : Type w} [CommRing R] [CommRing S] (ρ : R →+* S) {E E' : Type u}
  {X Y : Type u'} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y] (p : E → X) (p' : E' → Y) (C : Set X) {D : Set X}
  [RelCWComplex C D] (C' : Set Y) {D' : Set Y} [RelCWComplex C' D'] (n : ℕ)

/-- Change of coefficients commutes with the cellular differential. -/
theorem changeCoeff_cellularDifferential (x : cellularChainGroup R p C (n + 1)) :
    relativeHomology.changeCoeff ρ (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
        (liftedSkeletonLT_subset_succ p C n) n ((cellularDifferential R p C n).hom x) =
      (cellularDifferential S p C n).hom
        (relativeHomology.changeCoeff ρ (liftedSkeletonLT p C (n + 2))
          (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT_subset_succ p C (n + 1)) (n + 1) x) :=
  relativeHomology.changeCoeff_boundary_fromAbsolute ρ _ _ x

/-- Change of coefficients along an injective ring homomorphism sends the cellular chain of a
lifted cell to the cellular chain of the same cell. -/
theorem changeCoeff_cellClass (hρ : Function.Injective ρ)
    (f : C(Metric.closedBall (0 : Fin n → ℝ) 1, E)) :
    relativeHomology.changeCoeff ρ (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
        (liftedSkeletonLT_subset_succ p C n) n (cellClass R p C n f) =
      cellClass S p C n f :=
  relativeHomology.changeCoeff_ofSimplex ρ _ hρ _

/-- Change of coefficients commutes with the map induced on cellular chains by a filtered
map. -/
theorem changeCoeff_filteredChainMap (θ : C(E, E'))
    (hθ : ∀ n, MapsTo θ (liftedSkeletonLT p C n) (liftedSkeletonLT p' C' n))
    (x : cellularChainGroup R p C n) :
    relativeHomology.changeCoeff ρ (liftedSkeletonLT p' C' (n + 1)) (liftedSkeletonLT p' C' n)
        (liftedSkeletonLT_subset_succ p' C' n) n ((filteredChainMap R p p' C C' θ hθ n).hom x) =
      (filteredChainMap S p p' C C' θ hθ n).hom
        (relativeHomology.changeCoeff ρ (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
          (liftedSkeletonLT_subset_succ p C n) n x) :=
  relativeHomology.changeCoeff_map ρ _ θ _ (hθ (n + 1)) (hθ n) x

end Topology.RelCWComplex
