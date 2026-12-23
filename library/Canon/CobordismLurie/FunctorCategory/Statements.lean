import Canon.Bordism.Higher.Framed
import Canon.Bordism.Higher.Structured
import Canon.CobordismLurie.InvertibleMorphisms
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Canon.StandardForms.AnySize.RestrictionZigzag
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The functor category out of the bordisms and its universal property
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits HigherCat HigherBord
open StandardForms.AnySize (restrictionZigzag)

namespace CobordismLurie

/-- **The functor category out of the bordisms is a complete Segal space.** Let `n ≥ 1` and let
`C` be a symmetric monoidal `(∞, n)`-category. The functor category from the framed bordisms to
`C` is a complete n-fold Segal space that is essentially constant and in which all morphisms of
every positive dimension are invertible. The same holds, when `C` has duals, for the functor
category from the bordisms with an `(X, ζ)`-structure, for a CW complex `X` and a vector bundle
`ζ` of rank `n` on it.

Catalogue: qt-thm-w-bridge-functor-category-complete

First proved or stated (we believe): Lurie (2009), On the Classification of Topological Field Theories.
See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: categories are small symmetric monoidal complete n-fold Segal spaces; the bordisms are Calaque–Scheimbauer's, not completed; the source writes Bord_n for the completion, which has the same functors into a complete C; no inner product on ζ is asked. -/
theorem symmMonoidalFun_bordism_isCompleteNFoldSegal (n : ℕ) (hn : 1 ≤ n) :
    (∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete C →
      IsCompleteNFoldSegal (symmMonoidalFun (PBordFrGamma n n) C) ∧
        IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) C) ∧
        HasInvertibleMorphisms (symmMonoidalFun (PBordFrGamma n n) C)) ∧
    ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete C → HasDuals C →
      ∀ {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
        (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
        [∀ x, TopologicalSpace (E x)]
        [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
        [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E],
        IsCompleteNFoldSegal
            (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
          IsEssentiallyConstant
            (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
          HasInvertibleMorphisms
            (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) :=
  sorry

/-- **The universal property of the functor category.** Let `n ≥ 1`, let `C` be a symmetric
monoidal `(∞, n)`-category in an arbitrary universe `u` and let `A` be a `Γ`-object in the same
universe whose values are levelwise weakly equivalent to n-fold Segal spaces. Then the functor
category from `A` to `C` is a complete n-fold Segal space. For every n-fold Segal space `E` in
that universe the natural map from the space of homotopy coherent transformations of `Γ`-objects
`A × E → C`, with `E` constant in `Γ`, to the space of homotopy coherent maps from `E` to the
functor category is a weak homotopy equivalence: it is the zigzag `restrictionZigzag A C E` of the
restriction along the maps `Δ(k) → E` and the comparison along the quotient maps `Δ(k) → Θ(k)`,
and both are weak homotopy equivalences.

Catalogue: qt-thm-w-bridge-functor-category-universal

First proved or stated (we believe): Standard.
See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: categories are u-small symmetric monoidal complete n-fold Segal spaces; levelwise weakly equivalent means by a zigzag of levelwise weak equivalences natural in the multi-index; the natural map is such a zigzag, since a point of E_k extends to Δ(k) → E and need not factor strictly through Θ(k). -/
theorem symmMonoidalFun_universalProperty (n : ℕ) (hn : 1 ≤ n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (hC : IsSymmetricMonoidalComplete C)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hA : ∀ m : SegalGamma, ∃ S : NUpleSimplicialSpace.{u} n,
      IsNFoldSegal S ∧ CobordismProgram.AreWeaklyEquivalent (A.obj m) S) :
    IsCompleteNFoldSegal (symmMonoidalFun A C) ∧
      ∀ E : NUpleSimplicialSpace.{u} n, IsNFoldSegal E →
        IsWeakEquivalence ((restrictionZigzag A C E).map WalkingCospan.Hom.inl) ∧
          IsWeakEquivalence ((restrictionZigzag A C E).map WalkingCospan.Hom.inr) :=
  sorry

end CobordismLurie
