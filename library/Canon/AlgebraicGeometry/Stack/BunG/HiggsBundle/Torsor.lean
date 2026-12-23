import Canon.AlgebraicGeometry.Stack.BunG.HiggsBundle
import Canon.AlgebraicGeometry.Stack.BunG.HiggsBundle.TensorCategory
import Canon.AlgebraicGeometry.Stack.ClassifyingStack
import Canon.CategoryTheory.Monoidal.Tannakian.FiberFunctor

universe u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry

/-- A Higgs `G`-torsor on `X`, in Tannakian form: a tensor functor from the finite-dimensional
algebraic representations of `G = Spec A` to the Higgs sheaves on `X`, linear over the base field,
faithful and exact, whose values are Higgs bundles and which takes all morphisms to strict ones. A
map of vector bundles is strict if locally it is the projection to a direct summand followed by the
inclusion of one; that is, if its cokernel is locally free.
See more: simpson-1992-higgs-local-systems, printed p. 86 (pdf p. 83), with the tensor functors of
printed p. 41 (pdf p. 38) and the strict morphisms of printed p. 84 (pdf p. 81).
Catalogue: rt-def-higgs-g-torsor. -/
structure HiggsTorsor {X : Scheme.{u}} (H : X.HilbertPolynomialData) (A : Type u) [CommRing A]
    [HopfAlgebra H.baseField A] extends
    FiberFunctorWithValues H.baseField (AffineGroupScheme.Rep H.baseField A)
      (ComplementaryLemmas.HiggsSheafCategory H) where
  /-- The value `P ×^G V` at a representation `V` is a Higgs bundle. -/
  isHiggsBundle : ∀ V, ∃ E : X.HiggsBundle H,
    E.toHiggsSheaf = ComplementaryLemmas.HiggsSheafCategory.equiv H (toFunctor.obj V)
  strict : ∀ {V W : AffineGroupScheme.Rep H.baseField A} (f : V ⟶ W),
    SheafOfModules.IsLocallyFree (R := X.ringCatSheaf)
      (cokernel ((ComplementaryLemmas.HiggsSheafCategory.forget H).map (toFunctor.map f)))

end AlgebraicGeometry
