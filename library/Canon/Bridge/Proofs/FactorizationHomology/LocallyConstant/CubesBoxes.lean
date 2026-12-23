import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.TargetCubes
import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.CubesEquivalence
import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.InertEdges

/-!
# Restriction from little cubes to families of boxes

The reading of families of boxes in little cubes is a weak equivalence at every level of the
classification diagrams and inert edges correspond, so restriction along it is an equivalence from
`E_n`-algebras to the algebras over families of boxes that invert the renumberings.

See more: Lurie, *Higher algebra*, Theorem 5.4.5.9.

## Main results

* `FactorizationHomology.exists_isEquivalence_restriction_littleCubes`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory MonoidalClosed Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

/-- Every level of the reading of boxes in little cubes is a weak equivalence. -/
theorem isWeakEquivalence_classificationMap_boxReading (n : ℕ) (m : SimplexCategoryᵒᵖ) :
    Canon.IsWeakEquivalence
      ((classificationMap (boxReading n) isInvertibleEdge_boxReading).app m) :=
  ChainLevels.isWeakEquivalence_classificationMap_app
    (ChainLevels.isWeakEquivalence_overPointLift_ofCarriers n) (k := m.unop.len)

/-- **Restriction to families of boxes is an equivalence of algebras.** -/
theorem exists_isEquivalence_restriction_littleCubes (n : ℕ)
    (C : SymmetricMonoidalInfinityCategory.{u}) :
    ∃ R : (littleCubesAlgebras n C : SSet.{u}) ⟶ (boxTupleAlgebras n C : SSet.{u}),
      R ≫ (boxTupleAlgebras n C).ι =
        (littleCubesAlgebras n C).ι ≫ (pre (boxTupleToCubes.{u} n)).app C.total ∧
      IsEquivalence R :=
  exists_isEquivalence_littleCubes_boxTupleAlgebras C
    (isWeakEquivalence_classificationMap_boxReading n)
    (fun _ hd => isInertEdgeOver_boxTupleToCubes hd) fun _ he => by
      obtain ⟨d, t, hd, h₀, h₁, h₂⟩ := exists_inert_boxTuplesEdge he
      exact ⟨d, t, hd, h₂, h₁, _, h₀⟩

end FactorizationHomology

end
