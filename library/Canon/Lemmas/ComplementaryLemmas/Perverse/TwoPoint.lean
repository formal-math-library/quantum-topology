import Canon.Lemmas.ComplementaryLemmas.Perverse.OpenStrata

/-!
# The two-point space, stratified by its points

The derived category of the discrete space with two points has a t-structure for every perversity of
the two points.

## Main definitions and results

* `ComplementaryLemmas.twoPointFunctors`: the functors of the two strata.
* `ComplementaryLemmas.exists_tStructure_twoPoint`
-/

universe w

open CategoryTheory Triangulated

noncomputable section

namespace ComplementaryLemmas

/-- The discrete space with two points, stratified by its points. -/
def twoPointStratification : (TopCat.of Bool).Stratification where
  ι := Bool
  stratum x := {x}
  isLocallyClosed _ := (isOpen_discrete _).isLocallyClosed
  pairwise_disjoint _ _ h := Set.disjoint_singleton.2 h
  iUnion_eq := Set.iUnion_of_singleton Bool
  locallyFinite := locallyFinite_of_finite _

variable (R : Type) [Ring R] [HasDerivedCategory.{w} ((TopCat.of Bool).Sheaf (ModuleCat.{0} R))]
  [∀ S, HasDerivedCategory.{w}
    ((TopCat.of (twoPointStratification.stratum S)).Sheaf (ModuleCat.{0} R))]

/-- The functors `i_S^*`, `i_{S!}` and `i_S^!` of the two points. -/
def twoPointFunctors : twoPointStratification.StrataFunctors R :=
  openStrataFunctors R fun _ ↦ isOpen_discrete (α := Bool) _

variable {R} in
/-- Every perversity of the two points has its t-structure. -/
theorem exists_tStructure_twoPoint (F : twoPointStratification.StrataFunctors R)
    (p : twoPointStratification.ι → ℤ) :
    ∃ t : TStructure (DerivedCategory ((TopCat.of Bool).Sheaf (ModuleCat.{0} R))),
      t.le 0 = F.perverseLE p ∧ t.ge 0 = F.perverseGE p :=
  have : Finite twoPointStratification.ι := inferInstanceAs (Finite Bool)
  exists_tStructure_of_isOpen R (fun _ ↦ isOpen_discrete (α := Bool) _) F p

end ComplementaryLemmas
