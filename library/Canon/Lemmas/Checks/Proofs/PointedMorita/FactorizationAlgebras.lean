import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.DeltaExistence
import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.Comparison
import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.CubesBoxes
import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.OpensEquivalence
import Canon.Lemmas.ChainFactorization.InertCubes
import Canon.Lemmas.Checks.Proofs.PointedMorita.GridBoxes
import Canon.Lemmas.FurtherTheory.SetCentres.TwoCentres
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Published5.DiscAlgebra

/-!
# Algebras with compatible multiplications and locally constant factorization algebras

A grid in the standard cube is a sequence of boxes in `ℝⁿ`. An algebra with `n` compatible
multiplications has a value on each grid, which depends on the shape of the grid only, and a
factorization algebra on `ℝⁿ` has one, its value on the boxes. For `n ≥ 1` every algebra has a
locally constant factorization algebra with the same values on all grids.

## Main results

* `Checks.PointedMorita.exists_factorizationAlgebra_of_isDeltaAlg`
-/

universe u w

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial InfinityCat
open FactorizationHomology FieldTheoryResults.DefectTriple

noncomputable section

namespace Checks.PointedMorita

variable {n : ℕ}

/-- The boxes of grids as families of open subsets of `ℝⁿ`. -/
def gridOpens (n : ℕ) : nerve (CubeGrid.{w} n) ⟶ nerve (OpenFam (ULift.{w} (Fin n → ℝ))) :=
  gridTuples n ≫ boxTupleToOpens n

/-- The shapes of grids. -/
def gridShapes (n : ℕ) : nerve (CubeGrid.{w} n) ⟶ NDelta.{w} n :=
  nerveMap ((Grid.toOver : CubeGrid.{w} n ⥤ _) ⋙ (Over.forget _).op)

/-- A symmetric monoidal functor on families of unions of cubes is an algebra over the little
cubes. -/
theorem isOperadMap_littleToFamilies {V : SSet.{w}} {q : V ⟶ NFin.{w}}
    {𝔸 : (cubeFamilies.{w} n : SSet.{w}) ⟶ V} (h𝔸 : IsSymMonFunctor (cubeFamilies.proj n) q 𝔸) :
    IsOperadMap (LittleCubesOperad.liftProj n) q (littleToFamilies n ≫ 𝔸) := by
  have := isIso_littleToSingles.{w} (n := n)
  have h : ((singleCubes.{w} n).ι ≫ 𝔸) ≫ q = (singleCubes.{w} n).ι ≫ cubeFamilies.proj.{w} n :=
    (Category.assoc _ _ _).trans (congrArg (fun φ => (singleCubes.{w} n).ι ≫ φ) h𝔸.1)
  have hS : IsOperadMap ((singleCubes.{w} n).ι ≫ cubeFamilies.proj.{w} n) q
      ((singleCubes.{w} n).ι ≫ 𝔸) :=
    ⟨h, fun e he => ⟨(congrArg (fun φ : (singleCubes.{w} n : SSet.{w}) ⟶ NFin.{w} =>
      NFin.IsInertEdge (φ.app _ e)) h).mpr he.1,
      h𝔸.2 _ (isCoCartesianEdge_proj_of_singleCubes e he.2 he.1)⟩⟩
  exact Published5.isOperadMap_iso_hom_comp (asIso (littleToSingles.{w} n)) littleToSingles_proj hS

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- Algebras over families of boxes joined by an invertible edge are naturally equivalent. -/
theorem areNaturallyEquivalentOver_boxTupleAlgebras {x y : (boxTupleAlgebras n C : SSet.{u}) _⦋0⦌}
    {e : SSet.Edge x y} (he : IsInvertibleEdge e) :
    AreNaturallyEquivalentOver C.proj ((homVertexEquiv _ _).symm x.1)
      ((homVertexEquiv _ _).symm y.1) := by
  have : SSet.InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  exact FurtherTheory.SetCentres.areNaturallyEquivalentOver_of_isInvertibleEdge
    (boxTupleAlgebras n C).ι (homVertexEquiv _ NFin.{u} (boxTuplesProj n))
    ((congrArg (SSet.Subcomplex.homOfLE (inf_le_left.trans inf_le_left :
      boxTupleAlgebras n C ≤ _) ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _)) he

/-- The restriction of a vertex of a part of the maps out of `X` along `f`. -/
theorem homVertexEquiv_symm_restriction {X Y V : SSet.{u}} {S : ((ihom X).obj V).Subcomplex}
    {T : ((ihom Y).obj V).Subcomplex} {f : Y ⟶ X} {R : (S : SSet.{u}) ⟶ T}
    (hR : R ≫ T.ι = S.ι ≫ (pre f).app V) (x : (S : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv Y V).symm (R.app _ x).1 = f ≫ (homVertexEquiv X V).symm x.1 := by
  have h := congrArg (fun φ : (S : SSet.{u}) ⟶ (ihom Y).obj V => φ.app (op ⦋0⦌) x) hR
  exact (congrArg (homVertexEquiv Y V).symm h).trans (HigherCat.homVertexEquiv_symm_pre_app f V x.1)

/-- An operad map as a vertex of the algebras. -/
theorem exists_operadAlgebra {O P : SSet.{u}} {p : O ⟶ NFin.{u}} {q : P ⟶ NFin.{u}} {F : O ⟶ P}
    (hF : IsOperadMap p q F) :
    ∃ x : (operadAlgebras p q : SSet.{u}) _⦋0⦌, (homVertexEquiv _ _).symm x.1 = F :=
  ⟨⟨homVertexEquiv _ _ F, (vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _) hF.1),
    (vertex_mem_fullSubcomplex_iff _).2 (by
      change IsOperadMap _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ F))
      rwa [Equiv.symm_apply_apply])⟩, (homVertexEquiv _ _).symm_apply_apply F⟩

end Checks.PointedMorita

namespace Checks.PointedMorita

variable {n : ℕ} {C : SymmetricMonoidalInfinityCategory.{u + 1}}

/-- An algebra over the little cubes comes from a locally constant factorization algebra. -/
theorem exists_factorizationAlgebra_of_littleCubes (hC : IsGood C.proj)
    {𝔞 : LittleCubesOperad.lift.{u + 1} n ⟶ C.total}
    (h𝔞 : IsOperadMap (LittleCubesOperad.liftProj n) C.proj 𝔞) :
    ∃ F, IsLocallyConstantFactorizationAlgebra (X := ULift.{u + 1} (Fin n → ℝ)) n C F ∧
      AreNaturallyEquivalentOver C.proj (boxTupleToOpens n ≫ F) (boxTupleToCubes n ≫ 𝔞) := by
  obtain ⟨R, hR, -, -, G, -, h⟩ := exists_isEquivalence_restriction_opens n C hC
  obtain ⟨R', hR', -⟩ := exists_isEquivalence_restriction_littleCubes n C
  obtain ⟨a, rfl⟩ := exists_operadAlgebra h𝔞
  obtain ⟨e, he⟩ := h.exists_edge (R'.app _ a)
  exact ⟨(homVertexEquiv _ _).symm (G.app _ (R'.app _ a)).1,
    (vertex_mem_fullSubcomplex_iff _).1 (G.app _ (R'.app _ a)).2.2,
    (congrArg₂ (AreNaturallyEquivalentOver C.proj) (homVertexEquiv_symm_restriction hR _)
      (homVertexEquiv_symm_restriction hR' a)).mp (areNaturallyEquivalentOver_boxTupleAlgebras he)⟩

/-- A locally constant factorization algebra gives an algebra over the little cubes. -/
theorem exists_littleCubes_of_factorizationAlgebra (hC : IsGood C.proj)
    {F : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total}
    (hF : IsLocallyConstantFactorizationAlgebra n C F) :
    ∃ 𝔞, IsOperadMap (LittleCubesOperad.liftProj n) C.proj 𝔞 ∧
      AreNaturallyEquivalentOver C.proj (boxTupleToCubes n ≫ 𝔞) (boxTupleToOpens n ≫ F) := by
  obtain ⟨R, hR, -⟩ := exists_isEquivalence_restriction_opens n C hC
  obtain ⟨R', hR', -, -, G, -, h⟩ := exists_isEquivalence_restriction_littleCubes n C
  obtain ⟨a, rfl⟩ := exists_operadAlgebra hF.1.1
  let b : (locallyConstantFactorizationAlgebras (ULift.{u + 1} (Fin n → ℝ)) n C :
    SSet.{u + 1}) _⦋0⦌ := ⟨a.1, a.2, (vertex_mem_fullSubcomplex_iff _).2 hF⟩
  obtain ⟨e, he⟩ := h.exists_edge (R.app _ b)
  exact ⟨(homVertexEquiv _ _).symm (G.app _ (R.app _ b)).1,
    (vertex_mem_fullSubcomplex_iff _).1 (G.app _ (R.app _ b)).2.2,
    (congrArg₂ (AreNaturallyEquivalentOver C.proj) (homVertexEquiv_symm_restriction hR' _)
      (homVertexEquiv_symm_restriction hR b)).mp (areNaturallyEquivalentOver_boxTupleAlgebras he)⟩

/-- Every algebra with `n` compatible multiplications is, on grids of boxes, a locally constant
factorization algebra on `ℝⁿ`. -/
theorem exists_factorizationAlgebra_of_isDeltaAlg (hn : 0 < n) (hC : IsGood C.proj)
    {D : SSet.{u + 1}} {p : D ⟶ NDelta.{u + 1} n} {t : D ⟶ C.total}
    (ht : IsCutPullback C.proj p t) {A : NDelta.{u + 1} n ⟶ D}
    (hA : IsDeltaAlg (𝟙 (NDelta.{u + 1} n)) p A) :
    ∃ F, IsLocallyConstantFactorizationAlgebra (X := ULift.{u + 1} (Fin n → ℝ)) n C F ∧
      AreNaturallyEquivalentOver C.proj (gridShapes n ≫ A ≫ t) (gridOpens n ≫ F) := by
  have := quasicategory_total C
  obtain ⟨𝔸, h𝔸⟩ := Iterated.exists_isIteratedAlgebraOf_of_isDeltaAlg
    hC ht hn hA
  obtain ⟨F, hF, e⟩ := exists_factorizationAlgebra_of_littleCubes hC
    (isOperadMap_littleToFamilies h𝔸.2.2.2.1)
  have e₁ := e.precomp_of_quasicategory (gridTuples.{u + 1} n)
  have e₂ : gridTuples.{u + 1} n ≫ boxTupleToCubes n ≫ littleToFamilies n ≫ 𝔸 =
      CubeGrid.toCubeFamilies n ≫ 𝔸 := by
    rw [← gridTuples_comp_cubes, Category.assoc, Category.assoc]
  rw [e₂] at e₁
  exact ⟨F, hF, h𝔸.2.2.2.2.2.trans_of_nerve (e₁.symm_of_nerve)⟩

end Checks.PointedMorita
