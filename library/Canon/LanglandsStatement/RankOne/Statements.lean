import Canon.ClassicalLanglands.Curve
import Canon.DerivedGeometry.ClassifyingStack
import Canon.ClassicalLanglands.Picard.AbelJacobi
import Canon.ClassicalLanglands.Picard.TensorMap
import Canon.InfinityCat.TStructure
import Canon.LanglandsStatement.RankOne.Transform
import Canon.SatakeTheory.CanonicalSquareRoot
import Canon.SatakeTheory.DualObject
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The Fourier transform in rank one

For the multiplicative group the sheaves on the stack of local systems of rank one are the
crystals on the Picard stack, by the transform with the Poincaré bundle as kernel.
-/

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat

namespace LanglandsStatement

open ClassicalLanglands

/-- **Crystals on the Picard stack.**  Let `X` be a smooth projective connected curve over an
algebraically closed field `k` of characteristic zero with a square root `θ` of its canonical
bundle, `LS = Maps(X_dR, pt/𝔾_m)` and `D(Pic) = QCoh(Pic_dR)`; for `G = 𝔾_m` one has `Bun_G = Pic`,
and the adjoint bundle being trivial so is the gerbe of square roots, so `D(Pic)` is the category
of crystals.  A classifying stack `pt/𝔾_m` with a generating line bundle exists, and for any such:

* the transform of a Poincaré line bundle on `LS × Pic_dR` exists, as a functor
  `QCoh(LS) ⟶ D(Pic)` linear over `QCoh(pt)`;
* every such transform is an equivalence of DG categories;
* it sends the skyscraper at a point `σ` of `LS` to a shift of a line bundle with connection on
  `Pic` whose pullback along the Abel–Jacobi map is `σ` or its dual.

First proved or stated (we believe): Laumon (1996), Transformation de Fourier généralisée; Rothstein (1996), Sheaves with connection on abelian varieties.
See more: glc-i-construction-functor p.13
Catalogue: qt-thm-w-gl-fourier-transform-for-rank-one
Convention: the square root θ of the common setting is bound and does not enter the conclusion. -/
theorem fourierTransform_rankOne (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (θ : SatakeTheory.CanonicalSquareRoot X.hom) :
    (∃ (Z : Prestack k) (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) η ∧
        ∃ L, Prestack.IsGeneratingLineBundle Z L) ∧
    ∀ (Z : Prestack k) (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) η →
    ∀ L, Prestack.IsGeneratingLineBundle Z L →
      (∃ F, IsFourierTransform L (FurtherTheory.abelJacobi X) (FurtherTheory.picardTensor X) F) ∧
      ∀ F, IsFourierTransform L (FurtherTheory.abelJacobi X) (FurtherTheory.picardTensor X) F →
        ∃ hF : IsLinearFunctor (Prestack.pointMonoidal k)
            (Prestack.tensoredQCohAlgebra (localSystems X Z))
            (Prestack.tensoredQCohAlgebra (picardPrestack X).deRham) F,
          InfinityCat.IsEquivalence hF.underlying ∧
          ∀ σ : Prestack.point k ⟶ localSystems X Z,
            (∃ s, Prestack.IsSkyscraper σ s) ∧
            ∀ s, Prestack.IsSkyscraper σ s →
              (∃ d, Prestack.IsImageOf F s d) ∧
              ∀ d, Prestack.IsImageOf F s d →
                ∃ (n : ℤ) (d' : (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}) _⦋0⦌),
                  InfinityCat.IsShift _ n d' d ∧ Prestack.IsLineBundle _ d' ∧
                  let r : (Prestack.QCoh (schemeDeRham X) : SSet.{u + 1}) _⦋0⦌ :=
                    (Prestack.underlyingPullback
                      (ClassicalPrestack.deRhamMap (FurtherTheory.abelJacobi X))).app _ d'
                  Nonempty (hoObj r ≅ hoObj (bundleOfPoint L σ)) ∨
                    SatakeTheory.IsDualObject (Prestack.qcohProj (schemeDeRham X))
                      (bundleOfPoint L σ) r := sorry

end LanglandsStatement
