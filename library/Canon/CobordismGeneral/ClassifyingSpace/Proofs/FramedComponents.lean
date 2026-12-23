import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Components
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.EquivalentObjects
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Special

/-!
# The first half of the statement on the classifying space of framed bordisms

The diagonals of tuples of framed bordisms have tuples of components as their components, and
equivalent bordisms lie in one component. So the theories with values in commutative monoids give
the components of the classifying space.

## Main results

* `CobordismGeneral.exists_components_equiv_int`: the components are the integers.
-/

open CategoryTheory Simplicial Opposite

namespace CobordismGeneral

open HigherCat HigherBord

/-- The components of the classifying diagonals of framed bordisms form a special `Γ`-set. -/
theorem bijective_components_bordism (n m : ℕ) :
    Function.Bijective (GammaSetMonoid.components (componentSet (PBordFrGamma n n)) m) :=
  bijective_mapπ₀_bordismDiagonal n m

/-- **The components of the classifying space of framed bordisms.** They are the integers: the
empty manifold goes to zero, the standard point to one and disjoint union to the sum. -/
theorem exists_components_equiv_int (n : ℕ) (hn : 1 ≤ n) :
    ∃ e : SSet.π₀ (classifyingDiagonal ((PBordFrGamma n n).obj (1 : ℕ))) ≃ ℤ,
      e (SSet.π₀.mk (emptyFramedObject n)) = 0 ∧
        e (SSet.π₀.mk (PBordFrGamma.point n)) = 1 ∧
          ∀ x y z : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ)),
            TensorCat.IsTensorObj (PBordFrGamma n n) x y z →
              e (SSet.π₀.mk z) = e (SSet.π₀.mk x) + e (SSet.π₀.mk y) :=
  exists_components_equiv_int_of_componentSet hn (bijective_components_bordism n)
    fun _ _ h => π₀_mk_eq_of_isEquivalentObj h

end CobordismGeneral
