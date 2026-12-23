import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.ClassifyingAlgebra
import Canon.Bridge.Proofs.IntegralTransform.Surface.OperadInstance
import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.ClosedValue
import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.Glue
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.FoldModel
import Canon.DerivedGeometry.SurfaceTFT.Proofs.PerfectBase
import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.Assembly
import Canon.DerivedGeometry.SurfaceTFT.Statements
import Canon.Lemmas.FurtherTheory.InfinityCat.ScalarRestriction

/-!
# The two-dimensional field theory of a perfect stack

The correspondences of mapping stacks of surfaces over the base, read in presentable
infinity-categories by pulling forward and pushing backward sheaves, descend to the bordisms and
give the field theory of a perfect stack.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.1.

## Main results

* `DerivedGeometry.Prestack.exists_surfaceFieldTheory_proved`: the theorem.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat HigherCat Bundle
open DerivedGeometry.SurfaceTFT FieldTheoryResults.SurfaceTFT

namespace DerivedGeometry.Prestack

/-- **The two-dimensional field theory of a perfect stack.**

Route: what the published proof cites:
* Corollary 3.25, used for the stacks of surfaces: the mapping stacks out of the pieces of the
  surfaces are perfect, `isPerfectQC_chainStacks`; that the base is perfect: `isPerfectQC_spec`;
* base change for correspondences of perfect stacks: along iterated fibre products it is
  `TupleComparison.keepsHomUniversal_mapFunctor`, which makes the correspondences of chains
  admissible (`DerivedGeometry.SurfaceTFT.isAdmissible_elementsDiagram`);
  `DerivedGeometry.SurfaceTFT.exists_sheafOperadLift` reads admissible correspondences as pulling
  and pushing sheaves, and `FieldTheoryResults.SurfaceTFT.exists_descended` takes them to the bordisms;
* Theorem 4.7, that sheaves on a product over the base are the tensor product of sheaves:
  `FieldTheoryResults.SurfaceTFT.exists_isExteriorProduct_isStableRelativeTensor`, giving
  `FieldTheoryResults.SurfaceTFT.sendsProductsToCoCartesian`.
Departures: the surfaces are simplices of a diagonal simplicial set, so the functor is defined on
chains of these simplices and descended along first vertices; as the target is modules over any
algebra classifying the sheaves on the base, it is built for the algebra of the units and
transported (`FieldTheoryResults.SurfaceTFT.exists_transportedTheory`); the values are computed by
`FieldTheoryResults.SurfaceTFT.exists_circleValue` at the circle and by
`FieldTheoryResults.SurfaceTFT.exists_actsAs_closed` at a closed surface. -/
theorem exists_surfaceFieldTheory_proved {k : Type u} [CommRing k] (B : (animatedAlgebras k) _⦋0⦌)
    {X : Prestack k} (f : X ⟶ Spec B) (hX : IsDerivedStack X.obj ∧ IsPerfectQC X)
    {T : Type} [TopologicalSpace T] (E : T → Type)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
    (_hE : HigherBord.IsOrientationBundle 2 E) :
    (∃ (A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
          SSet.{u + 2}) _⦋0⦌)
        (c : catElements (PrLTensor.algebraDiagram A) ⟶ (QCTensor (Spec B) : SSet.{u + 1})),
        IsClassifyingEquivalence (PrLTensor.algebraDiagram A) (qcProj (Spec B)) c) ∧
      ∀ (A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
          SSet.{u + 2}) _⦋0⦌)
        (c : catElements (PrLTensor.algebraDiagram A) ⟶ (QCTensor (Spec B) : SSet.{u + 1})),
        IsClassifyingEquivalence (PrLTensor.algebraDiagram A) (qcProj (Spec B)) c →
        let q := commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A
        let φ := gammaClassifyingDiagram.toUnderlying q
        ∃ Z : (symmMonoidalFun (CobordismLurie.liftGamma.{u + 2}
            (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E (1 + 1) (0 + 1)))
            (gammaClassifyingDiagram q)).Obj,
          (∀ p : NUpleSimplicialSpace.Obj
              ((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E (1 + 1) (0 + 1)).obj
                (1 : ℕ)), HigherBord.IsCircleObject p →
            ∃ (A' : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
                  SSet.{u + 2}) _⦋0⦌)
              (c' : catElements (PrLTensor.algebraDiagram A') ⟶
                  (QCTensor (loopStackOver f) : SSet.{u + 1}))
              (h : SSet.Edge A A')
              (R : (InfinityCat.underlying (commutativeModulesOver.proj
                    PrLTensor.proj.{u, u + 1} A') : SSet.{u + 2}) ⟶
                  InfinityCat.underlying q),
              IsClassifyingEquivalence (PrLTensor.algebraDiagram A')
                  (qcProj (loopStackOver f)) c' ∧
                AreNaturallyEquivalentOver (qcProj (loopStackOver f))
                  (PrLTensor.algebraFunctor h ≫ PrLTensor.regularComparison A' c')
                  (PrLTensor.regularComparison A c ≫ qcPullback (loopStackOver.proj f)) ∧
                FurtherTheory.IsScalarRestriction PrLTensor.proj.{u, u + 1} h R ∧
                SSet.VertexIso (InfinityCat.underlying q : SSet.{u + 2})
                  (classifyingSegalSpace.vertexOf φ
                    ((symmMonoidalFun.evalObj (gammaClassifyingDiagram q)
                      (ULift.up.{u + 2} (α := NUpleSimplicialSpace.Obj
                        ((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E (1 + 1)
                          (0 + 1)).obj (1 : ℕ))) p)).app (op ⦋0⦌) Z))
                  (R.app _ (regularModule PrLTensor.proj.{u, u + 1} A'))) ∧
          ∀ p : HigherBord.PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E,
            HigherBord.PBordStrGamma.IsClosedMorphism p →
            ∀ o : NUpleSimplicialSpace.Obj ((gammaClassifyingDiagram q).obj (0 : ℕ)),
              ∃ (m : (InfinityCat.underlying q : SSet.{u + 2}) _⦋0⦌) (e : SSet.Edge m m),
                classifyingSegalSpace.IsEdgeValue φ Z
                  (ULift.up.{u + 2} (α := HigherBord.PBordStrGamma.Morphism (1 + 1)
                    (EuclideanSpace ℝ (Fin 2)) E) p) o e ∧
                    ∃ s : (QC (Spec B) : SSet.{u + 1}) _⦋0⦌,
                      IsUnitAdjointValue
                        (qcPullback (mappingStackOver.proj (SSet.uliftFunctor.{u + 1, 0}.obj
                          (TopCat.toSSet.obj (HigherBord.PBordStrGamma.morphismSpace p))) f))
                        (qcPullback_proj _) s ∧
                      ∃ x y : (PrLTensor.moduleCategory A
                          (regularModule PrLTensor.proj.{u, u + 1} A)) _⦋0⦌,
                        IsUnitVertex (qcProj (Spec B))
                            ((PrLTensor.regularComparison A c).app _ x) ∧
                          PrLTensor.ActsAs A e x y ∧
                          SSet.VertexIso (QCTensor (Spec B) : SSet.{u + 1})
                            ((PrLTensor.regularComparison A c).app _ y) s.1 := by
  have hS : IsPerfectQC (Spec B) := isPerfectQC_spec B
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  refine ⟨exists_classifyingAlgebra_qc hq (fun A K hK =>
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj A K hK) hS.compact.1,
    fun A c hA => ?_⟩
  obtain ⟨Φ₀, Φ, hΦ₀, hΦ, -, hΦF, hpure⟩ :=
    exists_sheafOperadLift (U := PerfectOver.forget (Spec B)) PerfectOver.isPerfectQC
  have htr := hasTransports_prLTensor.{u}
  obtain ⟨H, η, η₀, η₁, hH, hηq, hη, hcc, hinv⟩ := exists_descended hS Φ hΦ hpure htr hΦ₀ hΦF f
    hX.2 E (sendsProductsToCoCartesian hS Φ hΦ hpure hΦ₀ hΦF)
  obtain ⟨v, -, -, c₀, hc₀, -, hfwd⟩ := exists_forwardAlgebraComparison hS Φ hΦ hpure hΦ₀ hΦF
  have : IsSymmetricMonoidal PrLTensor.proj.{u, u + 1} :=
    PrLTensor.isSymmetricMonoidal_proj hasUniversalBilinearMaps.{u, u + 1} hasUniversalObject.{u}
  obtain ⟨Z, hcircle, hclosed⟩ := exists_transportedTheory hS Φ hΦ hpure hΦ₀ hΦF htr f hX.2 E η₀ η₁
    hH hηq hη hcc hinv hc₀ hfwd (fun p hp m x y e a a₀ l r ha ha₀ hl _ heq heq₀ =>
      exists_actsAs_closed hS f hX.2 Φ hΦ hpure hp htr hΦ₀ hΦF hc₀ hfwd η₀ η₁ hη hH hηq
        hl heq heq₀ ha ha₀) A c hA
  refine ⟨Z, fun p hp => ?_, hclosed⟩
  obtain ⟨A', c', h, R, hA', hh, hR, hv⟩ := hcircle p hp
  exact ⟨A', c', h, R, hA', hh, FurtherTheory.isScalarRestriction_iff_isModuleRestriction.2 hR, hv⟩

end DerivedGeometry.Prestack
