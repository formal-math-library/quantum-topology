import Canon.ClassicalLanglands.Representation.Character
import Canon.Comodule.Forgetful
import Canon.LanglandsSatake.Torus.PointDivisor
import Canon.LanglandsStatement.SatakeTorus.Curve
import Canon.LanglandsStatement.SatakeTorus.Fusion
import Canon.LanglandsStatement.TorusFibre
import Canon.LanglandsStatement.TorusGrassmannian
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# The geometric Satake equivalence for a torus
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace LanglandsStatement

open scoped Classical
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsSatake.Torus RefinedNotions
open StatementNotions.SatakeTorus

/-- **Geometric Satake for a torus.**  Let `k` be algebraically closed of characteristic zero and
let `T = Spec k[M]` be a torus, `M` free of finite rank, with cocharacters `Λ = Hom(M, ℤ)`, so
that `k[Λ]` is the coordinate ring of the dual torus.

* The reduced ind-scheme of `Gr_T = LT/L⁺T` is the discrete set of the points `t^λ`: for a
  reduced `k`-algebra `R` the points of `Gr_T` with values in `R` correspond one to one to the
  locally constant maps from `Spec R` to `Λ`, a point being `t^λ` wherever its map is `λ`.
* The `L⁺T`-equivariant holonomic D-modules with finite support on `Gr_T` are a monoidal category
  under convolution `A ⋆ B = m_!(A ⊠̃ B)`, and a symmetric one with the commutativity constraint
  given by fusion over the pairs of points of any smooth connected curve.  It is equivalent as such
  to the finite-dimensional `Λ`-graded vector spaces with the plain symmetry.  The delta module at
  `t^λ` goes to the line in degree `λ`, and de Rham cohomology to the functor that forgets the
  grading.
* These graded vector spaces are, as a symmetric monoidal category, the finite-dimensional
  representations of the dual torus with the plain exchange of tensor factors, the line in degree
  `λ` being the character `λ`.
* For a tuple `x` of rational points of a smooth connected curve the points over `x` of the
  Beilinson–Drinfeld Grassmannian with values in `k` correspond one to one, by taking the
  divisor, to the `Λ`-valued divisors supported on the entries of `x`.

First proved or stated (we believe): Standard.
See more: zhu-intro-affine-grassmannians p.64
Catalogue: qt-thm-w-gl-satake-for-a-torus -/
theorem satake_for_a_torus (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    (∀ R : CommAlgCat.{u} k, IsReduced R →
      (∀ y : TorusGrassmannianAt k M R, ∃! l, IsCocharacterValued y l) ∧
        ∀ l : LocallyConstant (PrimeSpectrum R) (M →+ ℤ),
          ∃! y : TorusGrassmannianAt k M R, IsCocharacterValued y l) ∧
    (letI := TorusDModule.convolutionMonoidal k M;
      (∀ A B : TorusDModule k M, Nonempty (ConvolutionProduct A B (A ⊗ B))) ∧
      ∃ _ : SymmetricCategory (TorusDModule k M),
        (∀ (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom]
          [IsSeparated X.hom] [ConnectedSpace X.left] (A B : TorusDModule k M),
          β_ A B = TorusDModule.fusionConstraint X A B) ∧
        ∃ e : TorusDModule k M ≌ FinGradedVec k (M →+ ℤ),
          Nonempty e.functor.Braided ∧
          (∀ lam : M →+ ℤ, Nonempty
            (e.functor.obj (TorusDModule.delta (cocharacterPoint k lam)) ≅
              FinGradedVec.character lam)) ∧
          Nonempty (TorusDModule.deRhamCohomology k M ≅
            e.functor ⋙ FinGradedVec.forgetGrading (k := k) (Λ := M →+ ℤ))) ∧
    (∃ g : FinGradedVec k (M →+ ℤ) ≌ FDComod k (AddMonoidAlgebra k (M →+ ℤ)),
      Nonempty g.functor.Braided ∧
      (∀ lam : M →+ ℤ, Nonempty
        (g.functor.obj (FinGradedVec.character lam) ≅ FDComod.character k lam)) ∧
      Nonempty (FinGradedVec.forgetGrading (k := k) (Λ := M →+ ℤ) ≅
        g.functor ⋙ FDComod.forgetModule)) ∧
    ∀ (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom]
      [IsSeparated X.hom] [ConnectedSpace X.left] (I : Type u) [Finite I]
      (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I),
      haveI := isIntegral_of_smoothCurve X
      haveI := isLocallyNoetherian_of_smoothCurve X
      (∀ a : {a : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k) //
          ((proj X (torusScheme k M) I).app (CommAlgCat.of k k) a).down = toUnit _ ≫ x},
        (∃! D, IsPointDivisor a.1 D) ∧ ∀ D, IsPointDivisor a.1 D → D ∈ entryDivisors M x) ∧
      ∀ D ∈ entryDivisors M x,
        ∃! a : {a : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k) //
            ((proj X (torusScheme k M) I).app (CommAlgCat.of k k) a).down = toUnit _ ≫ x},
          IsPointDivisor a.1 D := sorry

end LanglandsStatement

end
