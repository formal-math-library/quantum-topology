import Canon.HigherCat.WeakEquivalence
import Canon.InfinityCat.Colimit
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Homotopy final functors and colimits in quasicategories
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace Export

/-- Restriction of cocones along the nerve of a functor whose comma categories `l ↓ Φ` have
weakly contractible nerves preserves and reflects colimit cocones in a quasicategory.

Catalogue: qt-thm-w-export-iscolimitcocone-reindex-final -/
theorem isColimitCocone_reindex_final {K L : Type u} [SmallCategory K] [SmallCategory L]
    (Φ : K ⥤ L)
    (hΦ : ∀ l : L, HigherCat.IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from (nerve (StructuredArrow l Φ))))
    {X : SSet.{u}} [SSet.Quasicategory X] (F : nerve L ⟶ X) (z : X _⦋0⦌)
    (H : nerve L ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = F) (h₁ : ι₁ ≫ H = const z) :
    InfinityCat.IsColimitCocone (nerveMap Φ ▷ Δ[1] ≫ H) z ↔ InfinityCat.IsColimitCocone H z :=
  sorry

end Export
