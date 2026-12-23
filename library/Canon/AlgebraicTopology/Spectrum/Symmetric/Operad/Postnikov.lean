import Canon.AlgebraicTopology.Spectrum.Symmetric.Connective
import Canon.AlgebraicTopology.Spectrum.Symmetric.Operad
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant

universe w v u

open CategoryTheory MonoidalCategory Limits HomotopicalAlgebra

namespace CategoryTheory.MonoidalOperad.MonadStructure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {O : MonoidalOperad C} [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]

/-- The *`n`-th Postnikov section* of connective `O`-algebras (`O` an operad of symmetric spectra,
`T = O[-]` its monad, `S` the homotopy setting giving the true homotopy groups `πₖ`, the
cofibrations of `O`-algebras given by the `CategoryWithCofibrations` instance): a functor
`Pₙ : O-alg → O-alg` with a natural morphism of `O`-algebras `A → Pₙ A` such that, for every
connective cofibrant `O`-algebra `A`, `πₖ(Pₙ A) = 0` for `k > n` and `A → Pₙ A` induces an
isomorphism on `πₖ` for every `k ≤ n`.
See more: Schwede, Symmetric spectra, Theorem 7.8(ii).
Catalogue: ht-con-postnikov-section-2. -/
structure PostnikovSection (S : SymmetricSpectrum.HomotopySetting.{w} C) (T : O.MonadStructure)
    [CategoryWithCofibrations T.Algebra] [HasInitial T.Algebra] (n : ℕ) where
  /-- The functor `Pₙ : O-alg → O-alg`. -/
  functor : T.Algebra ⥤ T.Algebra
  /-- The natural morphism of `O`-algebras `A → Pₙ A`. -/
  toSection : 𝟭 T.Algebra ⟶ functor
  /-- For connective cofibrant `A`, `πₖ(Pₙ A) = 0` for every `k > n`. -/
  isZero_trueHomotopy (A : T.Algebra) : S.IsNConnected (-1) A.A → IsCofibrant A →
    ∀ k : ℤ, (n : ℤ) < k → IsZero ((S.trueHomotopy k).obj (functor.obj A).A)
  /-- For connective cofibrant `A`, `A → Pₙ A` is an isomorphism on `πₖ` for every `k ≤ n`. -/
  isIso_trueHomotopy_map (A : T.Algebra) : S.IsNConnected (-1) A.A → IsCofibrant A →
    ∀ k : ℤ, k ≤ n → IsIso ((S.trueHomotopy k).map (toSection.app A).f)

end CategoryTheory.MonoidalOperad.MonadStructure
