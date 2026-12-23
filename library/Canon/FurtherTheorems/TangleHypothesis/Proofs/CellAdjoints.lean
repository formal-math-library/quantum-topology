import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.Directions
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.MappingSpaces
import Canon.TangleGeneral.Free.Proofs.Adjoints.CellAdjoints
import Canon.TangleGeneral.Free.Proofs.Segal.SegalSpace

/-!
# Adjoints of the images of tangles

The cells of tangles have adjoints, and so do their images in every injectively fibrant space to
which the tangles map: the map factors through an injectively fibrant replacement of the tangles.

## Main results

* `FurtherTheorems.TangleHypothesis.hasAdjointCells_map_diagram`
-/

open CategoryTheory Simplicial Opposite

namespace FurtherTheorems.TangleHypothesis

open Canon TangleGeneral HigherCat HigherCat.Bridge
open TangleGeneral.Labels (labelModel baseMap)

/-- The injectively fibrant replacement of an `n`-fold Segal space is one. -/
theorem isNFoldSegalSpace_injectiveReplacement {n : ℕ} {X : MultiSimplicialSpace.{0} n}
    (hX : X.IsNFoldSegalSpace) :
    MultiSimplicialSpace.IsNFoldSegalSpace (InjectiveReplacement.obj X) where
  toIsNUpleSegalSpace := isNUpleSegalSpace_of_levelwise hX.toIsNUpleSegalSpace
    (isLevelwiseWeakEquivalence_unit X)
      (kanComplex_obj (isInjectivelyFibrant_injectiveReplacement hX.isKan))
  essentiallyConstant i k hk := by
    refine (canon_isWeakEquivalence_comp_iff_right (isLevelwiseWeakEquivalence_unit X _)).1 ?_
    rw [← (InjectiveReplacement.unit X).naturality]
    exact canon_isWeakEquivalence_comp (hX.essentiallyConstant i k hk)
      (isLevelwiseWeakEquivalence_unit X _)

variable {m k : ℕ}

/-- In an injectively fibrant space the image of every cell of tangles has adjoints. -/
theorem hasAdjointCells_map_diagram {j : ℕ} (hj : 0 < j) (hjn : j < m + k)
    {Y : MultiSimplicialSpace.{0} (m + k)} (hY : IsInjectivelyFibrant Y)
    (u : (labelModel (baseMap 0 m k)).diagram ⟶ Y)
    (c : ((labelModel (baseMap 0 m k)).diagram.obj (op (MultiSimplex.cell j (m + k)))) _⦋0⦌) :
    HasAdjointCells (NUpleSimplicialSpace.cells j Y)
      (cellPoint ((u.app (op (MultiSimplex.cell j (m + k)))).app (op ⦋0⦌) c)) := by
  have hX := canon_isNFoldSegalSpace (Segal.isNFoldSegal_diagram m k) (Segal.kanComplex_diagram _)
  have hR := isInjectivelyFibrant_injectiveReplacement hX.isKan
  have hS := isNFoldSegalSpace_injectiveReplacement hX
  obtain ⟨v, rfl⟩ := hY _ (mono_unit _) (isLevelwiseWeakEquivalence_unit _) u
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h := hasAdjointCells_of_hasAdjointsAt hR (fun i _ => hS.isSegal i) (fun _ => hS) hjn
    (Free.hasAdjointsAt_map_labelDiagram hj hjn hR (InjectiveReplacement.unit _) c)
  exact (h.map (cellsMap (j + 1) v)).congr (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom
    (NatTrans.congr_app (v.naturality (cellMor (j + 1) (m + k)).op) (op ⦋0⦌)) _))

end FurtherTheorems.TangleHypothesis
