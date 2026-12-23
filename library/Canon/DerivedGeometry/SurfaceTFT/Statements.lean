import Canon.Bordism.Higher.CircleObject
import Canon.Bordism.Higher.ClosedTopMorphism
import Canon.Bordism.Higher.CobordismCategory
import Canon.CobordismLurie.AnyUniverse
import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.RelativeMappingStack
import Canon.DerivedGeometry.SimplicialPerfectStack
import Canon.DerivedGeometry.SimplicialQCoh
import Canon.HigherCat.ClosedValue
import Canon.HigherCat.HoCat
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.ClassifyingArrows
import Canon.InfinityCat.GammaClassifyingDiagram
import Canon.InfinityCat.PrLModules
import Canon.InfinityCat.ScalarRestriction
import Canon.InfinityCat.UnitAdjointValue

/-!
# The two-dimensional field theory of a perfect stack

A perfect stack gives a field theory of oriented surfaces in the stable presentable linear
infinity-categories, with sheaves on the loop stack at the circle and the functions on the
mapping stack at a closed surface.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat HigherCat Bundle

namespace DerivedGeometry.Prestack

/-- The two-dimensional field theory of a perfect stack.  Let `B` be a derived ring and `X` a
perfect stack over it.  The symmetric monoidal infinity-category of modules over `B` is classified
by a commutative algebra among presentable infinity-categories.  For every such algebra `A` with
classifying equivalence `c` there is a symmetric monoidal functor `Z` from the oriented surfaces
to the modules over `A`, which are the stable presentable `B`-linear infinity-categories, such
that:

* at a circle the value is, as a linear infinity-category, sheaves on the loop stack of `X` over
  `B`: their symmetric monoidal infinity-category is classified by an algebra `A'` under `A`, by
  a map `h` with pullback for underlying functor, and the value is `A'` restricted along `h`;
* at a closed surface the value, as a loop at any unit of the target, is the class of an
  endomorphism `e` of a module that carries a unit `x` of `B`-modules to an object equivalent to
  the global sections of the structure sheaf of the mapping stack out of the surface: `e` is
  tensoring with them, under an identification of its module with `A`.

The algebra map `h` of the circle is compared with the pullback as a functor of the underlying
categories, not as a symmetric monoidal one.

Catalogue: qt-thm-w-two-dimensional-topological-field-theory-attache
Convention: derived rings are animated algebras, stacks over B map to Spec B; perfectness is asked of X; BSO(2) is any universal oriented plane bundle; the target is the (∞,1)-category under the (∞,2)-one, all a functor from surfaces sees; stability is automatic.
First proved or stated (we believe): Ben-Zvi, Francis, Nadler (2010), Integral transforms and Drinfeld centers in derived algebraic geometry. -/
theorem exists_surfaceFieldTheory {k : Type u} [CommRing k] (B : (animatedAlgebras k) _⦋0⦌)
    {X : Prestack k} (f : X ⟶ Spec B) (hX : IsDerivedStack X.obj ∧ IsPerfectQC X)
    {T : Type} [TopologicalSpace T] (E : T → Type)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
    (hE : HigherBord.IsOrientationBundle 2 E) :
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
                            ((PrLTensor.regularComparison A c).app _ y) s.1 :=
  sorry

end DerivedGeometry.Prestack
