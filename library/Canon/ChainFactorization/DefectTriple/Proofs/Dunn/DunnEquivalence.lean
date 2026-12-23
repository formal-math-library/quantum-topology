import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.GridBifunctors
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.IntervalAlgebras
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.RestrictionEquivalence
import Canon.Lemmas.ChainFactorization.GridModulesInert
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.FieldTheoryResults.DefectTriple.AlgebraCubes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.WhiskerEquivalence

/-!
# Associative algebras in algebras over little cubes

Restriction along the product of algebra colours with unions of `d`-cubes is an equivalence from
algebras over little `(d + 1)`-cubes to bifunctors on algebra colours and little `d`-cubes, which
on grids is restriction along the product of intervals with cubes (Lurie, *Higher algebra*,
Theorem 5.1.2.2).  The case of positive dimension; in general it follows from the uniqueness of
bifunctors with given values on the boxes of grids in the second variable.

## Main results

* `FieldTheoryResults.DefectTriple.exists_isEquivalence_restrict_algebraCubes_of`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The source of the envelope of the algebra colours is one of categories. -/
instance innerFibration_algebraEnvelope : InnerFibration algebraEnvelope.{1} :=
  innerFibration_nerveMap _

/-- The intervals of a grid lie over its cells. -/
theorem gridAlgebraModules_algebraEnvelope :
    gridAlgebraModules ≫ algebraEnvelope = nerveMap (Grid.cells : CubeGrid.{1} 1 ⥤ _) :=
  rfl

/-- A morphism of grids with one interval in each interval of its target goes to a coCartesian
edge of families of algebra colours. -/
theorem isCoCartesianEdge_gridAlgebraModules {g g' : CubeGrid.{1} 1} (f : g ⟶ g')
    (hf : ∀ a, ∃! i, Grid.cells.map f i = some a) :
    IsCoCartesianEdge algebraEnvelope
      (gridAlgebraModules.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  let L := hasNoModulePoint.{1}.lift gridModulesFunctor.{1} fun _ => rfl
  refine (congrArg (IsCoCartesianEdge algebraEnvelope) (CategoryTheory.nerveMap_app_mk₁ L f)).mpr ?_
  refine (isCoCartesianEdge_algebraEnvelope_iff (L.map f)).2 ?_
  refine (congrArg (IsCoCartesianEdge moduleEnvelope)
    (CategoryTheory.nerveMap_app_mk₁ gridModulesFunctor f)).mp ?_
  exact isCoCartesianEdge_gridModules_of_existsUnique f hf

variable {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q] {d : ℕ}

/-- **Restriction along the product is an equivalence** where bifunctors with equivalent values
on grids of boxes in the second variable are equivalent. -/
theorem exists_isEquivalence_restrict_algebraCubes_of
    (Pr : nerve hasNoModulePoint.{1}.FullSubcategory ⊗ (cubeFamilies.{1} d : SSet.{1}) ⟶
      (cubeFamilies.{1} (d + 1) : SSet.{1}))
    (hPr : Pr ≫ cubeFamilies.proj.{1} (d + 1) =
      smashProj algebraEnvelope (cubeFamilies.proj.{1} d))
    (hPrc : ∀ e e', IsCoCartesianEdge algebraEnvelope e →
      IsCoCartesianEdge (cubeFamilies.proj.{1} d) e' →
      IsCoCartesianEdge (cubeFamilies.proj.{1} (d + 1)) (Pr.app (op ⦋1⦌) (e, e')))
    (hPrj : AreNaturallyEquivalentOver (cubeFamilies.proj.{1} (d + 1))
      (gridAlgebraModules ▷ (cubeFamilies.{1} d : SSet.{1}) ≫ Pr) (gridProduct d))
    (huniq : ∀ {W : SSet.{1}} (q' : W ⟶ NFin.{1}) [IsSymmetricMonoidal q']
      (b b' : nerve hasNoModulePoint.{1}.FullSubcategory ⊗ (cubeFamilies.{1} d : SSet.{1}) ⟶ W),
      b ≫ q' = smashProj algebraEnvelope (cubeFamilies.proj d) →
      b' ≫ q' = smashProj algebraEnvelope (cubeFamilies.proj d) →
      (∀ e e', IsCoCartesianEdge algebraEnvelope e → IsCoCartesianEdge (cubeFamilies.proj d) e' →
        IsCoCartesianEdge q' (b.app (op ⦋1⦌) (e, e'))) →
      (∀ e e', IsCoCartesianEdge algebraEnvelope e → IsCoCartesianEdge (cubeFamilies.proj d) e' →
        IsCoCartesianEdge q' (b'.app (op ⦋1⦌) (e, e'))) →
      AreNaturallyEquivalentOver q'
        (nerve hasNoModulePoint.{1}.FullSubcategory ◁ CubeGrid.toCubeFamilies d ≫ b)
        (nerve hasNoModulePoint.{1}.FullSubcategory ◁ CubeGrid.toCubeFamilies d ≫ b') →
      AreNaturallyEquivalentOver q' b b') :
    ∃ E : (FunTensor (cubeFamilies.proj.{1} (d + 1)) q : SSet.{1}) ⟶
        FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q,
      IsEquivalence E ∧ E ≫ (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q).ι =
        (FunTensor (cubeFamilies.proj.{1} (d + 1)) q).ι ≫ (MonoidalClosed.pre Pr).app V := by
  obtain ⟨π, σ, hπ, -, hσπ, hπj⟩ := exists_intervalsAlgebraFamilies
  exact exists_isEquivalence_restrict Pr hPr hPrc
    (fun q' _ b hb hbc => exists_isSymMonFunctor_of_bifunctor hPr hPrc hPrj
      gridAlgebraModules_algebraEnvelope isCoCartesianEdge_gridAlgebraModules hπ hσπ hπj b hb hbc
      fun b' hb' hbc' => huniq q' b' b hb' hb hbc' hbc)
    fun _ _ _ _ hF hF' => areNaturallyEquivalentOver_of_restrict hPrj hF hF'

/-- On grids restriction along the product is restriction along the product of intervals with
cubes. -/
theorem areNaturallyEquivalentOver_restrict_grid
    {Pr : nerve hasNoModulePoint.{1}.FullSubcategory ⊗ (cubeFamilies.{1} d : SSet.{1}) ⟶
      (cubeFamilies.{1} (d + 1) : SSet.{1})}
    (hPrj : AreNaturallyEquivalentOver (cubeFamilies.proj.{1} (d + 1))
      (gridAlgebraModules ▷ (cubeFamilies.{1} d : SSet.{1}) ≫ Pr) (gridProduct d))
    {E : (FunTensor (cubeFamilies.proj.{1} (d + 1)) q : SSet.{1}) ⟶
      FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q}
    (hE : E ≫ (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q).ι =
      (FunTensor (cubeFamilies.proj.{1} (d + 1)) q).ι ≫ (MonoidalClosed.pre Pr).app V) :
    AreNaturallyEquivalentOver q
      (MonoidalClosed.uncurry (E ≫ (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q).ι ≫
        (MonoidalClosed.pre (gridAlgebraModules ▷ (cubeFamilies.{1} d : SSet.{1}))).app V))
      (MonoidalClosed.uncurry ((FunTensor (cubeFamilies.proj.{1} (d + 1)) q).ι ≫
        (MonoidalClosed.pre (gridProduct d)).app V)) := by
  have := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have h := hPrj.whiskerRight_comp
    (MonoidalClosed.uncurry (FunTensor (cubeFamilies.proj.{1} (d + 1)) q).ι) (fst _ _)
    ((uncurry_ι_functorsOver_comp (cubeFamilies.proj.{1} (d + 1))
      (IsSymMonFunctor (cubeFamilies.proj.{1} (d + 1)) q)).trans (whiskerRight_fst _ _).symm)
  rw [← Category.assoc E, hE, Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
    MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app]
  exact h

end FieldTheoryResults.DefectTriple

end
