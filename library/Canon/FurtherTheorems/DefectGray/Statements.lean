/-
The Gray category with duals of a defect theory of dimension three is linear.
-/
import Canon.DefectTQFT.Gray.DualEvaluation
import Canon.FurtherTheorems.DefectGray

/-!
# Statement: linearity of the Gray category with duals of a defect theory

The 3-morphisms of the Gray category with duals `T_Z` of a defect theory `Z` are the vector spaces
that `Z` assigns to decorated spheres, and all compositions of 3-morphisms are linear.
-/

namespace FurtherTheorems.DefectGray

open CategoryTheory DefectTQFT

universe v u

/-- Let `Z` be a defect theory of dimension three with values in vector spaces over a field `k`. The
structure `T_Z` of the diagrams with lines and folds is a `k`-linear Gray category: the 3-morphisms
from `X` to `Y` are the vector space that `Z` assigns to a decorated sphere isomorphic to that of
`X` and `Y`, and all their compositions are linear. With its duals it is a `k`-linear Gray category
with duals.

Source, target and folding maps are read off the spheres of the defect data `D`. A reading `A`
exists, and the claim holds for all of them.

Catalogue: qt-thm-w-part-defect-tqft-gray-category-1
Convention: strata are piecewise linear; bends are steps of a diagram and do not cancel; point labels play no part, so `D` may be enlarged by the vectors. -/
theorem tZ_isLinear (k : Type v) [Field k] (D : DefectTQFT.DefectData.{u} 3) :
    Nonempty (AdjacencyReading D) ∧ ∀ A : AdjacencyReading D,
      Nonempty (DualPresentation A) ∧
        ∀ (P : DualPresentation A) (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided],
          (∀ {a b} {f g : (P.dualOperations Z).Hom₁ a b} (X Y : (P.dualOperations Z).Hom₂ f g),
            ∃ S : DefectObj D, Nonempty (S ≅ decoratedSphere X Y) ∧
              ModuleCat.of k ((P.dualOperations Z).Hom₃ X Y) = Z.obj S) ∧
          (P.dualOperations Z).IsLinearGrayCategory ∧
            (P.dualOperations Z).IsLinearGrayCategoryWithDuals := sorry

end FurtherTheorems.DefectGray
