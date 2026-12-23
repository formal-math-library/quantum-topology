import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.FibreProductMap
import Canon.DerivedGeometry.IntegralTransform
import Canon.DerivedGeometry.IntegralTransforms
import Canon.DerivedGeometry.MappingStack
import Canon.DerivedGeometry.SimplicialMonoidalPullback
import Canon.DerivedGeometry.SimplicialPerfectStack
import Canon.InfinityCat.CommutativeModules
import Canon.InfinityCat.EnvelopingAlgebra.Commutative
import Canon.InfinityCat.EnvelopingAlgebra.TraceFunctor
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.ExteriorProduct
import Canon.InfinityCat.InducedModuleMap
import Canon.InfinityCat.IntegralTransform
import Canon.InfinityCat.StableRelativeTensor

/-!
# Integral transforms and Drinfeld centres of perfect stacks

Over any commutative ring, sheaves on a fibre product of perfect stacks are the relative tensor
product of the sheaves on the factors and are the linear functors between them; in particular
sheaves on the loop space `X ×_{X × X} X` give the centre and the trace of sheaves on `X`.
-/

universe u

open CategoryTheory Simplicial SSet MonoidalCategory InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Sheaves on a fibre product of perfect stacks.  For maps `f : X ⟶ Y` and `g : Z ⟶ Y` of
perfect stacks the exterior product `(F, G) ↦ p^* F ⊗ q^* G` exists and exhibits sheaves on the
derived fibre product as the tensor product of sheaves on `X` and on `Z` over sheaves on `Y`.
Here `Z` is written as the path replacement of `g`, which pullback along constant paths
identifies with `Z` over `Y`.

Catalogue: qt-thm-w-quasi-coherent-sheaves-on-a-fibre-product-of-per
Convention: Z enters through the path replacement of g; small means u-small.
First proved or stated (we believe): Ben-Zvi, Francis, Nadler (2010), Integral transforms and Drinfeld centers in derived algebraic geometry. -/
theorem qc_fibreProduct_relativeTensor {X Y Z : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) (hY : IsDerivedStack Y.obj ∧ IsPerfectQC Y)
    (hZ : IsDerivedStack Z.obj ∧ IsPerfectQC Z) (f : X ⟶ Y) (g : Z ⟶ Y) :
    (pathReplacement.incl g ≫ pathReplacement.proj g = g ∧
        InfinityCat.IsEquivalence (qcMonoidalPullback (pathReplacement.incl g))) ∧
      (∃ P, IsExteriorProduct (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement g)))
          (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
          (qcMonoidalPullback (pathReplacement.proj g))
          (qcMonoidalPullback (fibreProduct.fst f g))
          (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
          (associativeMonoidal (qcProj Y)) P) ∧
      ∀ P, IsExteriorProduct (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement g)))
            (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
            (qcMonoidalPullback (pathReplacement.proj g))
            (qcMonoidalPullback (fibreProduct.fst f g))
            (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
            (associativeMonoidal (qcProj Y)) P →
          IsStableRelativeTensor.{u} (associativeMonoidal (qcProj Y))
            (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
            (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
              (qcMonoidalPullback (pathReplacement.proj g))) P := sorry

/-- Integral kernels are linear functors.  For maps `f : X ⟶ Y` and `g : X' ⟶ Y` of perfect
stacks the integral transform exists and is an equivalence from sheaves on the fibre product to
the colimit-preserving linear functors over sheaves on `Y`.  It is natural in all three stacks.
For a map `v : X'' ⟶ X'` of perfect stacks over `Y`, following the functor of a kernel by pullback
along `v` gives the functor of the pulled back kernel.  For maps `u : X ⟶ X₂` and `w : Y ⟶ Y₂` of
perfect stacks commuting with `f` and `f₂ : X₂ ⟶ Y₂`, restricting the linearity of the functor of a
kernel along pullback by `w` and composing it with pullback along `u` gives, across the
equivalence between the two replacements of `X'`, the functor of the pushed forward kernel.

Catalogue: qt-thm-w-integral-kernels-on-a-fibre-product-of-perfect-s
Convention: natural: compatible up to natural equivalence in the kernel with maps over Y of X′ by pullback of kernels, with maps of the source factor and base by pushforward (any right adjoint of pullback), the other variances following by adjunction; X′ enters through path replacements; small means u-small.
First proved or stated (we believe): Ben-Zvi, Francis, Nadler (2010), Integral transforms and Drinfeld centers in derived algebraic geometry. -/
theorem qc_fibreProduct_linearFunctors {X Y X' : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) (hY : IsDerivedStack Y.obj ∧ IsPerfectQC Y)
    (hX' : IsDerivedStack X'.obj ∧ IsPerfectQC X') (f : X ⟶ Y) (g : X' ⟶ Y) :
    (pathReplacement.incl g ≫ pathReplacement.proj g = g ∧
        InfinityCat.IsEquivalence (qcMonoidalPullback (pathReplacement.incl g))) ∧
      (∃ Φ, IntegralKernel.IsKernelTransform f g Φ) ∧
      ∀ Φ, IntegralKernel.IsKernelTransform f g Φ →
        InfinityCat.IsEquivalence Φ ∧
          (∀ (X'' : Prestack k) (g' : X'' ⟶ Y) (v : X'' ⟶ X') (h : v ≫ g = g'),
            IsDerivedStack X''.obj ∧ IsPerfectQC X'' →
            ∀ Φ', IntegralKernel.IsKernelTransform f g' Φ' →
              ∃ S, IsInducedModuleMap _ _ _ _
                    (qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h)) S ∧
                  CommutesWithPostcomposition S
                    (IntegralKernel.kernelPullback (fibreProduct.mapRight f v h)) Φ Φ') ∧
          ∀ (X₂ Y₂ : Prestack k) (f₂ : X₂ ⟶ Y₂) (u : X ⟶ X₂) (w : Y ⟶ Y₂) (h : u ≫ f₂ = f ≫ w),
            IsDerivedStack X₂.obj ∧ IsPerfectQC X₂ → IsDerivedStack Y₂.obj ∧ IsPerfectQC Y₂ →
            let d : fibreProduct f g ⟶ fibreProduct f₂ (g ≫ w) :=
              IntegralKernel.fibreProductMap u (𝟙 X') w h (Category.id_comp _)
            let p : pathReplacement g ⟶ pathReplacement (g ≫ w) :=
              IntegralKernel.fibreProductMap w (𝟙 X') w
                ((Category.comp_id w).trans (Category.id_comp w).symm) (Category.id_comp _)
            InfinityCat.IsEquivalence (qcMonoidalPullback p) ∧
            ∀ Φ₂, IntegralKernel.IsKernelTransform f₂ (g ≫ w) Φ₂ →
              ∃ G S R, ∃ Ψ : _ ⟶ (IntegralKernel.linearQC f₂ (pathReplacement.proj g ≫ w) :
                  SSet.{u + 1}), IntegralKernel.IsPushforward d G ∧
                  IsInducedModuleMap _ _ _ _ (qcMonoidalPullback u) S ∧
                  IsInducedModuleMap _ _ _ _ (qcMonoidalPullback p) R ∧
                  IntegralKernel.IsRestrictedFamily (S ≫ IntegralKernel.qcRestriction f w)
                    (IntegralKernel.qcRestriction (pathReplacement.proj g) w) Φ Ψ ∧
                  CommutesWithPostcomposition R (𝟙 _) (G ≫ Φ₂) Ψ := sorry

/-- The trace of sheaves on a perfect stack is sheaves on its loop space.  Let `B` be the sheaves on
the point `Spec k`, that is, the `k`-modules, as a commutative algebra among the presentable
infinity-categories.  For a perfect stack `X` the sheaves on it, with pullback from the point, are a
commutative algebra `H` among the presentable infinity-categories that are linear over `B`, and the
sheaves on the loop stack are another one, `L`.  Sheaves on `X ×_k X` are the enveloping algebra
`H ⊗ H^op`: by pullback along the diagonal they act on those on `X` as it acts on `H` from both
sides.  The trace `H ⊗_{H ⊗ H^op} H`, with tensor products over `B`, is `L`.  The exterior product
of sheaves along the two projections of the loop stack to `X`, with the second factor read on the
path replacement of the diagonal, exhibits the sheaves on the loop stack as the tensor product of
those on `X` with themselves over those on `X ×_k X`.

Catalogue: qt-thm-w-hochschild-homology-category-of-qc-x-is-sheaves
Convention: QC(X) ⊗ QC(X)^rev acts through sheaves on X ×_k X; small means u-small.
First proved or stated (we believe): Ben-Zvi, Francis, Nadler (2010), Integral transforms and Drinfeld centers in derived algebraic geometry. -/
theorem qc_trace_eq_loops {X : Prestack k} (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) :
    let δ := diagonalOverGround X
    ∃ B b H L, IsClassifyingEquivalence (PrLTensor.algebraDiagram B) (qcProj (point k)) b ∧
      FurtherTheory.IsAlgebraOver B H (qcProj X) (b ≫ qcPullback (toPoint X)) ∧
      FurtherTheory.IsAlgebraOver B L (qcProj (loopStack X))
        (b ≫ qcPullback (toPoint (loopStack X))) ∧
      FurtherTheory.IsSelfBimodule.{u} (commutativeModulesOver.proj PrLTensor.proj B)
        (FurtherTheory.forgetLinear B) (underlyingAssociative _ H)
        (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement δ)))
          (qcMonoidalPullback (pathReplacement.proj δ))) ∧
      (∃ c, IsHochschildTrace (commutativeModulesOver.proj PrLTensor.proj B)
          (underlyingAssociative _ H) c ∧
        c.app _ barConeApex = ((commutativeAlgebraForget _).app _ L).1) ∧
      (∃ P, IsExteriorProduct (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement δ)))
          (associativeMonoidal (qcProj (loopStack X))) (qcMonoidalPullback δ)
          (qcMonoidalPullback (pathReplacement.proj δ)) (qcMonoidalPullback (fibreProduct.fst δ δ))
          (qcMonoidalPullback (fibreProduct.toPathReplacement δ δ))
          (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X)))) P) ∧
      ∀ P, IsExteriorProduct (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement δ)))
          (associativeMonoidal (qcProj (loopStack X))) (qcMonoidalPullback δ)
          (qcMonoidalPullback (pathReplacement.proj δ)) (qcMonoidalPullback (fibreProduct.fst δ δ))
          (qcMonoidalPullback (fibreProduct.toPathReplacement δ δ))
          (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X)))) P →
        IsStableRelativeTensor.{u}
          (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
          (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback δ))
          (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement δ)))
            (qcMonoidalPullback (pathReplacement.proj δ))) P := sorry

/-- The centre of sheaves on a perfect stack is sheaves on its loop space.  Let `B` be the sheaves
on the point `Spec k`, that is, the `k`-modules, as a commutative algebra among the presentable
infinity-categories.  For a perfect stack `X` the sheaves on it, with pullback from the point, are a
commutative algebra `H` among the presentable infinity-categories that are linear over `B`.  Sheaves
on `X ×_k X`, acting on those on `X` by pullback along the diagonal, are `H ⊗ H^op` acting on `H`
from both sides.  Sheaves on the loop stack are the centre of `H`: a sheaf gives its integral
transform, an endofunctor of sheaves on `X`.

Catalogue: qt-thm-w-derived-drinfeld-centre-of-quasi-coherent-sheave
Convention: the bimodule endomorphisms are taken k-linearly, over sheaves on the point; the integral transform has values on the path replacement of the diagonal and is restricted to constant paths; small means u-small.
First proved or stated (we believe): Ben-Zvi, Francis, Nadler (2010), Integral transforms and Drinfeld centers in derived algebraic geometry. -/
theorem qc_centre_eq_loops {X : Prestack k} (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) :
    let δ := diagonalOverGround X
    ∃ (B : (commutativeAlgebras PrLTensor.proj.{u, u + 1}) _⦋0⦌) (b : _) (H : _) (Φ : _) (S : _),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram B) (qcProj (point k)) b ∧
        FurtherTheory.IsAlgebraOver B H (qcProj X) (b ≫ qcPullback (toPoint X)) ∧
        IntegralKernel.IsKernelTransform δ δ Φ ∧
        IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (pathReplacement.incl δ)) S ∧
        FurtherTheory.IsHochschildCentre (commutativeModulesOver.proj PrLTensor.proj B)
          ((commutativeModulesOver PrLTensor.proj B).ι ≫ commutativeModules.forget PrLTensor.proj)
          (underlyingAssociative _ H)
          (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
          (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback δ))
          (Φ ≫ Subcomplex.ι _ ≫ (ihom _).map S) := sorry

end DerivedGeometry.Prestack
