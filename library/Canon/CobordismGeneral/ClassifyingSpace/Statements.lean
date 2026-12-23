import Canon.Bordism.Higher.Framed
import Canon.Bordism.Higher.FramedPoint
import Canon.CobordismGeneral.ClassifyingSpace
import Canon.TensorCat.TC.Presentation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# The classifying space of framed bordisms in degrees zero and one

The cobordism hypothesis identifies the realisation of the framed bordisms with the stable
sphere. Here are the first two homotopy invariants that this predicts.
-/

namespace CobordismGeneral

open CategoryTheory HigherCat HigherBord TensorCat

/-- **The classifying space of framed bordisms in degrees zero and one.** Let `n ≥ 1` and let
`B` be the geometric realisation of the `n`-framed fully extended bordisms. There is a bijection
from the components of `B` to the integers sending the empty manifold to `0`, the standard
framed point to `1` and a disjoint union of objects to the sum; and the fundamental group of `B`
at the empty manifold has exactly two elements.

Catalogue: qt-thm-w-classifying-space-of-framed-bordisms-in-low-degrees

See more: lurie-classification-tft-cobordism-hypothesis p.51
Convention: bordisms as in Calaque–Scheimbauer, uncompleted; disjoint union is the monoidal product of the Γ-object, up to equivalence of objects; components are those of the diagonal, the loops are continuous loops in its realisation. -/
theorem classifyingSpace_framedBordism_low_degrees (n : ℕ) (hn : 1 ≤ n) :
    (∃ e : SSet.π₀ (classifyingDiagonal ((PBordFrGamma n n).obj (1 : ℕ))) ≃ ℤ,
      e (SSet.π₀.mk (emptyFramedObject n)) = 0 ∧
        e (SSet.π₀.mk (PBordFrGamma.point n)) = 1 ∧
          ∀ x y z : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ)),
            IsTensorObj (PBordFrGamma n n) x y z →
              e (SSet.π₀.mk z) = e (SSet.π₀.mk x) + e (SSet.π₀.mk y)) ∧
    Nat.card (FundamentalGroup
      (SSet.toTop.obj (classifyingDiagonal ((PBordFrGamma n n).obj (1 : ℕ))))
      (classifyingPoint ((PBordFrGamma n n).obj (1 : ℕ)) (emptyFramedObject n))) = 2 :=
  sorry

end CobordismGeneral
