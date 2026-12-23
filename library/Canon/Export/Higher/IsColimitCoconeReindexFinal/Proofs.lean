import Canon.Bridge.Proofs.Export.Higher.FinalFactorisation
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Export.Higher.IsColimitCoconeReindexFinal.Statements

/-!
# Homotopy final functors and colimits in quasicategories: proof
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits

namespace Export

-- the instance paths of the statements file
attribute [local instance 10000] CategoryTheory.CategoryStruct.toQuiver

/-- Restriction along the nerve of a homotopy final functor keeps and detects colimit cocones.

Route: the nerve is a right anodyne map followed by a map with a right anodyne section
(`Export.exists_finalFactorisation`, for small
categories of any universe, after Theorem 4.1.3.1 of *Higher topos theory*), and colimit cylinders
restrict along right anodyne maps (`SSet.IsColimitCylinder.precomp_iff_rightAnodyne`). -/
theorem isColimitCocone_reindex_final_proved {K L : Type u} [SmallCategory K] [SmallCategory L]
    (Φ : K ⥤ L)
    (hΦ : ∀ l : L, HigherCat.IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from (nerve (StructuredArrow l Φ))))
    {X : SSet.{u}} [SSet.Quasicategory X] (F : nerve L ⟶ X) (z : X _⦋0⦌)
    (H : nerve L ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = F) (h₁ : ι₁ ≫ H = const z) :
    InfinityCat.IsColimitCocone (nerveMap Φ ▷ Δ[1] ≫ H) z ↔ InfinityCat.IsColimitCocone H z := by
  refine isColimitCocone_nerveMap_iff Φ (fun l ↦ ?_) h₁
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  rw [← terminal.comp_from (stdSimplex.isTerminalObj₀.from (nerve (StructuredArrow l Φ)))]
  exact ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (hΦ l)).comp (.of_isIso _)

end Export
