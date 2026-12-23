import Canon.AlgebraicTopology.HomotopyColimit.Cofinality
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.InfinityCat.AlgebraUnit
import Canon.InfinityCat.EssentialImage
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.IdempotentPresentable
import Canon.InfinityCat.ModuleForget
import Canon.InfinityCat.PresentableOperations
import Canon.InfinityCat.PresentablyMonoidal
import Canon.InfinityCat.UnitTransformation
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityFoundations.Spectra

/-!
# Stable presentable infinity-categories are modules over spectra

Small means `w`-small and large infinity-categories are the quasicategories of `SSet.{w + 1}`.
The sphere spectrum is the value at the point of a left adjoint of `Ω^∞`.
-/

universe w

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

/-- **Stable presentable infinity-categories are modules over spectra.**  Spectra form a
presentable infinity-category and `Ω^∞` has a left adjoint; for such a left adjoint `L`, with
`S` its value at the point, `L` preserves small colimits and the pair `(Sp, S)` is idempotent;
spectra have a symmetric monoidal structure with unit `S` whose tensor product preserves colimits
in each variable; the space of commutative algebras in the operad of presentable
infinity-categories with unit the object `S` of `Sp` is contractible; and for each such algebra
the forgetful functor from modules over it is fully faithful, an object being in its essential
image exactly when it is stable.

Catalogue: qt-thm-w-gl-stable-presentable-categories-are-spectrum-modules
First proved or stated (we believe): Lurie (2007), Derived Algebraic Geometry II: Noncommutative Algebra; Lurie (2007), Derived Algebraic Geometry III: Commutative Algebra.
See more: lurie-ha p.722 ; lurie-ha p.720 -/
theorem stablePresentableCategories_spectrumModules :
    ∃ (_ : SSet.Quasicategory InfinityFoundations.spectra.{w})
      (hSp : IsPresentable.{w} InfinityFoundations.spectra.{w}),
      (∃ L, IsLeftAdjoint L InfinityFoundations.omegaInfinity.{w}) ∧
      ∀ L, IsLeftAdjoint L InfinityFoundations.omegaInfinity.{w} →
        SSet.PreservesSmallColimits.{w} L ∧
        IsIdempotentPresentable.{w} InfinityFoundations.spectra.{w}
          (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w}) ∧
        (∃ (D : SymmetricMonoidalInfinityCategory.{w + 1})
          (e : (underlying D.proj : SSet.{w + 1}) ⟶ InfinityFoundations.spectra.{w})
          (x : (underlying D.proj : SSet.{w + 1}) _⦋0⦌),
          IsEquivalence e ∧ D.IsPresentablySymmetricMonoidal.{w} ∧ D.IsUnitObject x ∧
            SSet.VertexIso _ (e.app (op ⦋0⦌) x)
              (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w})) ∧
        SSet.IsContractible (algebrasWithUnit PrLTensor.proj.{w, w + 1}
          (PrLTensor.objectOperation hSp (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w}))) ∧
        ∀ A : (operadAlgebras (𝟙 NFin.{w + 2}) PrLTensor.proj.{w, w + 1} :
            SSet.{w + 2}) _⦋0⦌,
          HasUnit PrLTensor.proj.{w, w + 1} A
            (PrLTensor.objectOperation hSp (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w})) →
          IsFullyFaithful (moduleForget PrLTensor.proj.{w, w + 1} A) ∧
            ∀ (C : SSet.{w + 1}) [C.Quasicategory] (hC : IsPresentable.{w} C),
              PrLTensor.underlyingObject hC ∈
                  (essentialImage (moduleForget PrLTensor.proj.{w, w + 1} A)).obj (op ⦋0⦌) ↔
                SSet.IsStableCategory C :=
  sorry

end InfinityCat
