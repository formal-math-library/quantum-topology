import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.GammaHomotopyColimit

/-!
# The spaces of framed bordisms as homotopy colimits

Calaque and Scheimbauer form the category of framed bordisms from the framed bordisms embedded in
`V × ℝ^n`, by the homotopy colimit over the finite-dimensional subspaces `V` of `ℝ^∞`.  The spaces
of framed bordisms of this library are the unions of these parts, and they are that homotopy
colimit.

## Main results

* `HigherBord.PBordFr.isWeakEquivalence_homotopyColimit`
* `HigherBord.PBordFrGamma.isWeakEquivalence_homotopyColimit`
-/

open CategoryTheory HigherCat Bundle

namespace HigherBord

variable (n d : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ)

/-- **The space of framed bordisms is the homotopy colimit** of the spaces of those embedded in
`V × ℝ^d` over the finite-dimensional subspaces `V` of `ℝ^∞`. -/
theorem PBordFr.isWeakEquivalence_homotopyColimit :
    IsWeakEquivalence ((homotopyColimit _).map
      (((evaluation _ _).obj K).mapCocone (PBordStr.withinCocone (EuclideanSpace ℝ (Fin n))
        (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d)).ι ≫
        homotopyColimit.toConst ((PBordFr n d).obj K)) :=
  PBordStr.isWeakEquivalence_homotopyColimit_withinCocone _ _ n d K

/-- **The space of `m`-tuples of disjoint framed bordisms is the homotopy colimit** of the spaces of
those embedded in `V × ℝ^d` over the finite-dimensional subspaces `V` of `ℝ^∞`. -/
theorem PBordFrGamma.isWeakEquivalence_homotopyColimit (m : ℕ) :
    IsWeakEquivalence ((homotopyColimit _).map
      (((evaluation _ _).obj K).mapCocone (PBordStrGamma.withinCocone (EuclideanSpace ℝ (Fin n))
        (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m)).ι ≫
        homotopyColimit.toConst (((PBordFrGamma n d).obj m).obj K)) :=
  PBordStrGamma.isWeakEquivalence_homotopyColimit_withinCocone _ _ n d m K

end HigherBord
