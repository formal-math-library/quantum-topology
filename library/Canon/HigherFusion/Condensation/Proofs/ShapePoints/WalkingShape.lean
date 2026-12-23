import Canon.HigherFusion.Condensation.Proofs.ShapePoints.FreeModel

/-!
# Functors out of the walking condensation are condensations

## Main result

* `HigherFusion.Condensation.exists_functor_condensationShape_iff_condenses`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- **The walking condensation `♠_n` classifies condensations.**  In a complete n-fold Segal space
`C` an object `x` condenses onto an object `y` exactly when some functor `♠_n ⟶ C` carries the
object `X` of `♠_n` to the path component of `x` and its object `Y` to that of `y`. -/
theorem exists_functor_condensationShape_iff_condenses {C : NUpleSimplicialSpace.{u} n}
    (hC : IsCompleteNFoldSegal C) (x y : C.Obj) :
    (∃ ψ : (coherentNat (condensationShape.{u} n) C) _⦋0⦌,
      SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex n)) (condensationShapeX n)).app (op ⦋0⦌) ψ) =
          SSet.π₀.mk x ∧
        SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex n)) (condensationShapeY n)).app (op ⦋0⦌)
          ψ) = SSet.π₀.mk y) ↔ Condenses C x y :=
  exists_functor_iff_condenses (isFreeOn_freeReplacementUnit (condensationPresentation n)) hC x y

end HigherFusion.Condensation
