/-
Handles in one component and between two components are not translated into each other.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Join

/-!
# Genus cells and joins are not translates

The feet of a handle inserted lie in one component, those of a join in two.

## Main results

* `BordismPresentation.StandardPiece.not_isTranslate_join_genus`: the statement.
-/

open scoped Manifold ContDiff
open Set CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation Surgery
open BordismPresentation.Model
open StandardAction (IsComponentAction componentMod)

variable {I : BuildInput} (hI : I.IsCircleInput)
  {ι : I.mul.carrier → ℂ}
  (hι : IsStandardPants (I.mul : BordismB (circle.sum circle) circle) ι)

include hI in
/-- **A join is not a translate of a handle inserted**, also with both given as reversed pieces of
index two. -/
theorem not_isTranslate_join_genus {a b c : ℕ} {hs hs' : List ℕ}
    {x : standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs) ⟶
      standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)}
    {x' : standardSurface (builtModel hI.isAnomalyFree_data) (c :: hs') ⟶
      standardSurface (builtModel hI.isAnomalyFree_data) ((c + 1) :: hs')}
    (hxj : x = Cell.cls (builtModel hI.isAnomalyFree_data) (.join a b hs))
    (hxg : x' = Cell.cls (builtModel hI.isAnomalyFree_data) (.genus c hs'))
    {hp : IsBelt x (joinBelt hI hI.isAnomalyFree_data a b hs)}
    {hq : IsBelt x' (genusBelt hI hI.isAnomalyFree_data hι c hs')}
    {f : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) (c :: hs')).carrier}
    {hf : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) (c :: hs')).orientation f}
    {g : (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) ((c + 1) :: hs')).carrier}
    {hg : (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) ((c + 1) :: hs')).orientation g}
    (ht : (Piece.one _ hp).IsTranslate f hf g hg (Piece.one _ hq)) : False := by
  obtain ⟨W, d, hxW, -, hW, -, ⟨w, hw⟩, ⟨w', hw'⟩, -⟩ :=
    joinBelt_spec hI hI.isAnomalyFree_data a b hs
  obtain ⟨W', d', hxW', -, hW', -, hd, -⟩ := genusBelt_spec hI hI.isAnomalyFree_data hι c hs'
  refine ht.false_of_feet_apart (hxj.trans hxW) hW (hxg.trans hxW') hW'
    (fun h => second_notMem_component w w' (hw' ▸ hw ▸ h)) fun i => ?_
  obtain ⟨v, hv⟩ := hd i
  obtain ⟨v', hv'⟩ := hd (!i)
  have : PreconnectedSpace (componentValue (builtModel hI.isAnomalyFree_data) c).carrier :=
    preconnectedSpace_componentValue hI hI.isAnomalyFree_data c
  rw [hv, hv']
  exact (isPreconnected_range (inFirst (componentValue (builtModel hI.isAnomalyFree_data) c)
    (closedValue (builtModel hI.isAnomalyFree_data) hs')).continuous).subset_connectedComponent
      ⟨v, rfl⟩ ⟨v', rfl⟩

include hI hι in
/-- A lowered handle read backwards is a handle inserted. -/
theorem reverse_cls_lower (a : ℕ) (hs : List ℕ) :
    (Hom.reverse (Cell.cls (builtModel hI.isAnomalyFree_data) (.lower a hs)) :
      standardSurface (builtModel hI.isAnomalyFree_data) (a :: hs) ⟶
        standardSurface (builtModel hI.isAnomalyFree_data) ((a + 1) :: hs)) =
      Cell.cls (builtModel hI.isAnomalyFree_data) (.genus a hs) :=
  let ⟨_, _, h, h', _⟩ := genusBelt_spec hI hI.isAnomalyFree_data hι a hs
  h'.trans h.symm

end BordismPresentation.StandardPiece
