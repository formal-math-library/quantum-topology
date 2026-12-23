import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeTarget

/-!
# Every map out of the diagram of lists gives a nondegenerate pairing

Every map from the diagram of families of lists to a symmetric monoidal Segal space makes the
cap the evaluation of an exact pairing of the negative and the positive point, by the two
snakes.

## Main results

* `CobordismLow.DimensionOne.exists_exactPairing_cap`
-/

open CategoryTheory MonoidalCategory HigherCat Simplicial Opposite

namespace CobordismLow.DimensionOne

open Lists

variable {G : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}
  [MonoidalCategory (hoCat (G.obj (1 : ℕ)))] [SymmetricCategory (hoCat (G.obj (1 : ℕ)))]

/-- In a symmetric monoidal Segal space every map from the diagram of lists makes the cap the
evaluation of an exact pairing, for every symmetric monoidal structure read off it. -/
theorem exists_exactPairing_cap (hG : IsSymmetricMonoidal G) (h : InducedComparisons G)
    (z : listsGamma ⟶ G)
    (υ : 𝟙_ (hoCat (G.obj (1 : ℕ))) ≅ pointClass z (Family.empty 1 0)) :
    ∃ p : ExactPairing (pointClass z (singlePoint false negName))
        (pointClass z (singlePoint true posName)),
      p.evaluation' = capPairing z h posName_ne_negName υ :=
  exists_exactPairing_capPairing z hG h posName_ne_negName posName_ne_strandName
    negName_ne_strandName υ

end CobordismLow.DimensionOne
