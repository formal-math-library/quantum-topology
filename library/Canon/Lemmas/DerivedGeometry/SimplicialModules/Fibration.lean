import Canon.Lemmas.DerivedGeometry.SimplicialModules.Lifts
import Canon.Lemmas.InfinityCat.RelativeLocalization.ToBase

/-!
# The family of modules over simplicial algebras from stable total quasi-isomorphisms

If transport keeps the total quasi-isomorphisms over identities then the family of modules over
simplicial commutative algebras is a coCartesian fibration.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.verticalQuasiIso k`: the vertical total
  quasi-isomorphisms.
* `DerivedGeometry.SimplicialModuleTuple.isCoCartesianFibration_of_isStableVertical`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.RelativeLocalization

namespace DerivedGeometry.SimplicialModuleTuple

variable (k : Type u) [CommRing k]

/-- The total quasi-isomorphisms over identities of algebras and positions. -/
def verticalQuasiIso : MorphismProperty (SimplicialModuleTuple k) := fun X _ f =>
  (base k).IsHomLift (𝟙 ((base k).obj X)) f ∧ IsTotalQuasiIso f

/-- The pair of the nerves, as the nerve of the product of the bases. -/
noncomputable abbrev nerveBase :
    nerve (SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}) ⟶
      (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1} :=
  lift (nerveMap (CategoryTheory.Prod.fst _ _)) (nerveSnd (SimplicialObject (CommAlgCat.{u} k)) FinPtd.{u + 1})

theorem nerveMap_base_comp : nerveMap (base k) ≫ nerveBase k = proj k := rfl

/-- **The family is a coCartesian fibration** when transport keeps total quasi-isomorphisms. -/
theorem isCoCartesianFibration_of_isStableVertical
    (hW : IsStableVertical (base k) (verticalQuasiIso k)) :
    IsCoCartesianFibration (simplicialModuleFamilyProj k) := by
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  refine isCoCartesianFibration_relativeLocalization_toBase
    (fun X {i} f => X.exists_isStronglyCocartesian f) hW (nerveBase k) (proj k)
    (nerveMap_base_comp k) (quasiIsoEdges k) fun x => ?_
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective x
  rw [← nerveMap_base_comp]
  exact and_comm.trans (and_congr Iff.rfl (app_mk₁_eq_σ_iff (nerveBase k) f).symm)

end DerivedGeometry.SimplicialModuleTuple
