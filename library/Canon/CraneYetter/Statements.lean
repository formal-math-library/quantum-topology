/-
The oriented four-dimensional field theory of a pre-modular category and the Crane–Yetter
invariant: statement.
-/
import Canon.Bordism.Higher.ClosedManifold
import Canon.Bordism.Higher.FixedPointTheory
import Canon.Bordism.Higher.Framed
import Canon.Bordism.Higher.PointEvaluation
import Canon.Bordism.Higher.Structured
import Canon.CraneYetter.Invariant
import Canon.EulerStructure.Canonical
import Canon.HigherCat.Equivariant
import Canon.HigherCat.ExtendedSingular
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.SingularCompHom
import Canon.PrTensor.Scalar
import Canon.Topology.ClassifyingReduction
import Canon.Topology.OrthonormalFrameBundle
import Canon.Topology.RotationGroup
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Category.TopCat.Yoneda

/-!
# The oriented field theory of a pre-modular category

A braided fusion category is an object of the Morita 4-category `BrFus` of braided fusion
categories, which is fully dualizable, so by the cobordism hypothesis it is the value at the
point of a 4-framed fully extended field theory, the framed field theory of the category, and
the value at the point determines that theory. An oriented upgrade of it is a fully extended
field theory on the bordisms with an orientation whose restriction to the framed bordisms is
the framed field theory, up to a path in the space of framed field theories. Such a theory
sends a closed oriented 4-manifold to a 4-dimensional endomorphism of the unit of `BrFus`, a
scalar.

* `CraneYetter.exists_symmMonoidalFun_isScalarValue_isManifoldInvariant`: the conjecture of
  Brochier, Jordan and Snyder that the framed field theory of a pre-modular category has an
  oriented upgrade whose values on closed oriented 4-manifolds are the state sum invariants
  of Crane, Kauffman and Yetter.

The rotation group is `Matrix.rotationGroup 4`, with its inclusion
`Matrix.rotationGroup.inclusion 4` in Mathlib's `Matrix.orthogonalGroup`, and the bordisms
with an orientation are the bordisms with a `(Y, ζ)`-structure for a classifying pair of
the inclusion; the statement says that such a pair exists and makes its claim for every one.
The restriction of a field theory on these to the framed bordisms enters through
`HigherBord.PBordStrGamma.IsTheoryOfFixedPoint`: a field theory `Z` on the bordisms with an
orientation is a field theory of a homotopy fixed point `h` of the rotation group on the framed
field theories when the map of the cobordism hypothesis for manifolds with a structure group, the
restriction along the frames of the principal bundle of the classifying pair, sends `Z` into the
path component of `h`. The map `HigherCat.homotopyFixedPoints.forget` gives the framed field
theory underlying `h`, which is then, up to a path, the restriction of `Z` along one frame of the
bundle.

The 4-category `BrFus` enters as a sub-4-category `PrTensor.SubBrTens` of `BrTens` with
`PrTensor.SubBrTens.IsBrFus`, through its presentations `PrTensor.BrTensPresentation`: a model
is a symmetric monoidal complete 4-fold Segal space with a presentation that is strict at the
unit (`PrTensor.BrTensPresentation.IsStrictAtUnit`) as that sub-4-category. A presentation
names the cells of the model by those of `BrFus`, the objects and the scalars alike. The
statement says that there is a model and that every model has one such identification with
`BrFus` through which the conjecture holds for all pre-modular categories at once; it does not
say this of every labelling of the cells, as a change of the labels by an automorphism of `k`
changes the numbers. A pre-modular category enters through its ind-completion, whose existence
is part of the statement, as is that every closed oriented 4-manifold is a 4-morphism of the
bordism category (`HigherBord.PBordStrGamma.IsClosedOrientedManifold`). The value of a field
theory at a closed 4-manifold is a scalar in the sense of
`PrTensor.BrTensPresentation.IsScalarValue`, which reads the scalars as the 4-fold loops at the
unit object of the model, by the same presentation as the objects. The Crane–Yetter invariant of
a closed smooth 4-manifold is the state sum (`CraneYetter.IsStateSum`) of a triangulation of
class `C¹` (`TriangulationB.IsOfClass`); that all these state sums have the same value is part
of what is asserted.
-/

namespace CraneYetter

open CategoryTheory Simplicial Opposite HigherCat
open scoped Manifold ContDiff

/-- **Conjecture of Brochier, Jordan and Snyder**: the oriented field theory of a pre-modular
category is the Crane–Yetter state sum. Let `k` be an algebraically closed field of
characteristic zero. Then:

* the Morita 4-category `BrFus` of braided fusion categories exists as a sub-4-category `S` of
  `BrTens`;
* the inclusion of `SO(4)` in `O(4)` has a classifying pair: a CW complex `Y` with a vector
  bundle of rank 4 with inner product and a weakly contractible principal `SO(4)`-bundle `P`
  over `Y` mapping equivariantly to its orthonormal frames;
* every pre-modular category `C` over `k`, that is a braided fusion category with a ribbon
  structure `θ`, has an ind-completion: a braided tensor category `X` in the presentable
  setting with a braided `k`-linear functor from `C` that exhibits it as the ind-completion;
* every such `S` has a model, a symmetric monoidal complete 4-fold Segal space `B` with a
  presentation as `S` that is strict at the unit; and every such `B` has a presentation `Q`
  as `S`, strict at the unit, that identifies it with `BrFus` in the following sense, one `Q`
  for all pre-modular categories.

For every pre-modular `C` with ribbon structure `θ` and every ind-completion `X` of `C`, the
category `X` is an object of `S`, and there is a 4-framed fully extended field theory `Z₀`
with values in `B` whose value at the point is equivalent to the object that `Q` assigns to
`X`, the framed field theory of `C`, with this property. For every classifying pair `Y`, `P`
of the inclusion of `SO(4)` in `O(4)` there is a field theory `Z` on the bordisms with an
orientation, in the form of a `(Y, ζ)`-structure, with values in `B`, such that:

* `Z` is an oriented upgrade of `Z₀`: the restriction of `Z` to the framed bordisms lies in
  the path component of `Z₀` in the space of 4-framed field theories with values in `B`.
  Here `SO(4)` acts on that space through its inclusion in `O(4)`, and `Z` is a field theory
  of a homotopy fixed point `h` of this action: the map of the cobordism hypothesis for
  oriented manifolds, the restriction along the frames of `P`, sends `Z` into the path
  component of `h`. The restriction of `Z` to the framed bordisms is the framed field theory
  underlying `h`: up to a path it is `Z` on the framed bordisms with the `(Y, ζ)`-structure of
  the frame of a point of `P`;
* its value on every closed oriented 4-manifold is its Crane–Yetter invariant. Let `M` be a
  closed 4-manifold with an orientation `o`. Then `M` with `o` is a 4-morphism of the
  bordism category; `M` has a triangulation of class `C¹`; and for every triangulation `T₀`
  of `M` of class `C¹` the state sum of Crane, Kauffman and Yetter of `T₀` for `C`, `θ` and
  `o` has a value, and every value `z` of it is the value of `Z` at every 4-morphism `p` of
  the bordism category that is `M` with `o`: the 4-morphism `p` is closed, and `Z` sends it
  to the 4-dimensional endomorphism of the unit object of `B` that is the scalar `z` under
  the identification `Q`.

Catalogue: qt-prop-crane-yetter-invariant

Convention: a model of BrFus is a space identified with it by a presentation strict at the unit, one for all pre-modular categories, objects and scalars, as relabelling cells by a field automorphism changes the numbers; the classifying pair of SO(4) in O(4) is arbitrary and claimed to exist.
First proved or stated (we believe): Brochier, Jordan, Snyder (2021), On dualizability of braided tensor categories. -/
theorem exists_symmMonoidalFun_isScalarValue_isManifoldInvariant (k : Type) [Field k]
    [IsAlgClosed k] [CharZero k] :
    (∃ S : PrTensor.SubBrTens k, S.IsBrFus) ∧
      (∃ (Y P : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
          (_ : Topology.CWComplex (Set.univ : Set Y)) (_ : TopologicalSpace P)
          (_ : MulAction (Matrix.rotationGroup 4) P)
          (_ : ContinuousSMul (Matrix.rotationGroup 4) P)
          (E : Y → Type) (_ : ∀ y, NormedAddCommGroup (E y))
          (_ : ∀ y, InnerProductSpace ℝ (E y))
          (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) E))
          (_ : FiberBundle (EuclideanSpace ℝ (Fin 4)) E)
          (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E)
          (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E)
          (pr : P → Y) (φ : P → (Bundle.orthonormalFrameBundle 4 E).TotalSpace),
          Bundle.IsClassifyingReduction
            (Matrix.rotationGroup.inclusion 4 :
              Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ) ∧
      (∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
          [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C),
        TensorCat.IsPremodular k θ →
          ∃ (X : PrTensor.BrTensCat k) (I : C ⥤ X.carrier) (_ : I.Braided) (_ : I.Additive)
            (_ : I.Linear k), PrTensor.IsIndCompletion I) ∧
      ∀ S : PrTensor.SubBrTens k, S.IsBrFus →
        (∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4,
          IsSymmetricMonoidalComplete B ∧
            ∃ Q : PrTensor.BrTensPresentation S B,
              PrTensor.BrTensPresentation.IsStrictAtUnit Q) ∧
        ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4, IsSymmetricMonoidalComplete B →
          (∃ Q : PrTensor.BrTensPresentation S B,
            PrTensor.BrTensPresentation.IsStrictAtUnit Q) →
          ∃ (Q : PrTensor.BrTensPresentation S B)
            (hQ : PrTensor.BrTensPresentation.IsStrictAtUnit Q),
          ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
            [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C),
            TensorCat.IsPremodular k θ →
          ∀ (X : PrTensor.BrTensCat k) (I : C ⥤ X.carrier) [I.Braided] [I.Additive]
            [I.Linear k], PrTensor.IsIndCompletion I →
          ∃ (hX : S.obj X) (Z₀ : (symmMonoidalFun (HigherBord.PBordFrGamma 4 4) B).Obj),
            IsEquivalentObj (B.obj (1 : ℕ))
              ((HigherBord.PBordFrGamma.evalPoint 4 B).app (op ⦋0⦌) Z₀) (Q.obj ⟨X, hX⟩) ∧
            ∀ {Y P : Type} [TopologicalSpace Y] [T2Space Y]
              [Topology.CWComplex (Set.univ : Set Y)] [TopologicalSpace P]
              [MulAction (Matrix.rotationGroup 4) P]
              [ContinuousSMul (Matrix.rotationGroup 4) P]
              (E : Y → Type) [∀ y, NormedAddCommGroup (E y)]
              [∀ y, InnerProductSpace ℝ (E y)]
              [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
              [FiberBundle (EuclideanSpace ℝ (Fin 4)) E]
              [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
              [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E]
              (pr : P → Y) (φ : P → (Bundle.orthonormalFrameBundle 4 E).TotalSpace)
              (hφ : Bundle.IsClassifyingReduction
                (Matrix.rotationGroup.inclusion 4 :
                  Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ),
                letI := HigherBord.PBordFrGamma.symmMonoidalFunModObj.compHom 4 B
                  (Matrix.rotationGroup.inclusion 4)
                ∃ Z : (symmMonoidalFun
                    (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) B).Obj,
                  (∃ h : (homotopyFixedPoints
                        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 4))
                        (symmMonoidalFun (HigherBord.PBordFrGamma 4 4) B).core) _⦋0⦌,
                      HigherBord.PBordStrGamma.IsTheoryOfFixedPoint
                          (Matrix.rotationGroup.inclusion 4) E hφ Z h ∧
                        SSet.π₀.mk ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h) =
                          SSet.π₀.mk
                            (X := (symmMonoidalFun (HigherBord.PBordFrGamma 4 4) B).core) Z₀) ∧
                    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
                      [SecondCountableTopology M]
                      [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
                      [CompactSpace M] [BoundarylessManifold (𝓡∂ 4) M]
                      (o : Manifold.Orientation (𝓡∂ 4) M),
                      (∃ p : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4
                          4).obj (1 : ℕ)).obj
                            (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌,
                          HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o) ∧
                        (∃ T₀ : TriangulationB M, T₀.IsOfClass (𝓡∂ 4) 1) ∧
                          ∀ T₀ : TriangulationB M, T₀.IsOfClass (𝓡∂ 4) 1 →
                            (∃ z : k, IsStateSum k θ M o T₀ z) ∧
                              ∀ z : k, IsStateSum k θ M o T₀ z →
                                ∀ p : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4))
                                    E 4 4).obj (1 : ℕ)).obj
                                      (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌,
                                  HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M
                                      o →
                                    PrTensor.BrTensPresentation.IsScalarValue Q hQ Z p z :=
  sorry

end CraneYetter
