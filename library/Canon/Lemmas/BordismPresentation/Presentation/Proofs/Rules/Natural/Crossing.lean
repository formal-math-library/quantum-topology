/-
One translation between joins, and one between splits, which exchanges the summands.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.RowExchange
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.SplitNatural
import Canon.Lemmas.BordismPresentation.Presentation.Rules.Opposite

/-!
# Crossed translations

The exchange of two components and that of their rows once joined form a translation from a join
to the join in the other order, with equal values, as soon as the second carries the belt to the
belt; and read backwards they form one of the splits.

## Main results

* `BordismPresentation.StandardPiece.exists_crossed_join`, `exists_crossed_split`.
-/

open scoped Manifold ContDiff
open Set CategoryTheory Bicategory BordismB
open Lyubashenko.MappingClass

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation MappingClass Surgery
open BordismPresentation.Model
open StandardAction (IsComponentAction componentMod)

variable {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {I : BuildInput} (hI : I.IsCircleInput)
  {b : Aut (torus (dataOfModel φ))} (hb : b.hom = (dataOfModel φ).dehnTwistA)
  {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
  (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
    g).toHandleData.IsClosedHandleTwists g)
  {ι : I.mul.carrier → ℂ}
  (hι : IsStandardPants (I.mul : BordismB (circle.sum circle) circle) ι)
  {ρ : ∀ g, componentMod (builtModel hI.isAnomalyFree_data) g →*
    Aut (φ.sentence (closedComponentSentence g))}
  (H : IsComponentAction (builtModel hI.isAnomalyFree_data) φ ρ)
  (hrow : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ u, HEq (ρ g u).hom
    ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.chainTwist i).hom)
  (hbelt : ∀ (m n : ℕ) (hs : List ℕ)
    (s : (standardSurface (builtModel hI.isAnomalyFree_data) (m :: n :: hs)).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) (n :: m :: hs)).carrier)
    (hs₁ : (standardSurface (builtModel hI.isAnomalyFree_data) (m :: n :: hs)).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) (n :: m :: hs)).orientation s)
    (t : (standardSurface (builtModel hI.isAnomalyFree_data) ((n + m) :: hs)).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface (builtModel hI.isAnomalyFree_data) ((m + n) :: hs)).carrier)
    (ht₁ : (standardSurface (builtModel hI.isAnomalyFree_data)
      ((n + m) :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) ((m + n) :: hs)).orientation t),
    Cell.cls (builtModel hI.isAnomalyFree_data) (.join m n hs) ≫ Hom.ofDiffeo t ht₁ =
        Hom.ofDiffeo s hs₁ ≫ Cell.cls (builtModel hI.isAnomalyFree_data) (.join n m hs) →
      SameCircle ((t.toHomeomorph : C(_, _)).comp (joinBelt hI hI.isAnomalyFree_data m n hs))
        (joinBelt hI hI.isAnomalyFree_data n m hs))

include hb hT hrow hbelt in
/-- **A translation of joins which exchanges the summands**, with equal values. -/
theorem exists_crossed_join (m n : ℕ) (hs : List ℕ) :
    ∃ (s : (standardSurface (builtModel hI.isAnomalyFree_data) (m :: n :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) (n :: m :: hs)).carrier)
      (hs₁ : (standardSurface (builtModel hI.isAnomalyFree_data)
        (m :: n :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) (n :: m :: hs)).orientation s)
      (t : (standardSurface (builtModel hI.isAnomalyFree_data) ((n + m) :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (standardSurface (builtModel hI.isAnomalyFree_data) ((m + n) :: hs)).carrier)
      (ht₁ : (standardSurface (builtModel hI.isAnomalyFree_data)
        ((n + m) :: hs)).orientation.Preserves
          (standardSurface (builtModel hI.isAnomalyFree_data) ((m + n) :: hs)).orientation t),
      (pieceOf hI hI.isAnomalyFree_data hι (.join m n hs)).IsTranslate s hs₁ t ht₁
          (pieceOf hI hI.isAnomalyFree_data hι (.join n m hs)) ∧
        φ.paragraph (joinPara m n hs) ≫ mapValue H t ht₁ =
          mapValue H s hs₁ ≫ φ.paragraph (joinPara n m hs) := by
  obtain ⟨s, hs₁, t, ht₁, -, -, h, -⟩ := exists_mapValue_exchange H hb hT hrow m n hs
  have hc := comm_of_value H (Cell.toClass_cls _ (.join m n hs))
    (Cell.toClass_cls _ (.join n m hs)) h
  exact ⟨s, hs₁, t, ht₁, ⟨hc, rfl, .none, .some (hbelt m n hs s hs₁ t ht₁ hc)⟩, h⟩

include hb hT hrow hbelt in
/-- **A translation of splits which exchanges the summands**, with equal values. -/
theorem exists_crossed_split (m n : ℕ) (hs : List ℕ) :
    ∃ (s : (standardSurface (builtModel hI.isAnomalyFree_data) (m :: n :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) (n :: m :: hs)).carrier)
      (hs₁ : (standardSurface (builtModel hI.isAnomalyFree_data)
        (m :: n :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) (n :: m :: hs)).orientation s)
      (t : (standardSurface (builtModel hI.isAnomalyFree_data) ((n + m) :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (standardSurface (builtModel hI.isAnomalyFree_data) ((m + n) :: hs)).carrier)
      (ht₁ : (standardSurface (builtModel hI.isAnomalyFree_data)
        ((n + m) :: hs)).orientation.Preserves
          (standardSurface (builtModel hI.isAnomalyFree_data) ((m + n) :: hs)).orientation t),
      (pieceOf hI hI.isAnomalyFree_data hι (.split m n hs)).IsTranslate t ht₁ s hs₁
          (pieceOf hI hI.isAnomalyFree_data hι (.split n m hs)) ∧
        φ.paragraph (splitPara m n hs) ≫ mapValue H s hs₁ =
          mapValue H t ht₁ ≫ φ.paragraph (splitPara n m hs) := by
  obtain ⟨s, hs₁, t, ht₁, -, -, -, h⟩ := exists_mapValue_exchange H hb hT hrow m n hs
  have hc := comm_of_value H (Cell.toClass_cls _ (.split m n hs))
    (Cell.toClass_cls _ (.split n m hs)) h
  have hc' := (congrArg (fun z : standardSurface (builtModel hI.isAnomalyFree_data) (m :: n :: hs) ⟶
      standardSurface (builtModel hI.isAnomalyFree_data) ((n + m) :: hs) =>
      z ≫ Hom.ofDiffeo t ht₁) (reverse_cls_split hI m n hs)).symm.trans ((comm_reverse hc).trans
    (congrArg (fun z : standardSurface (builtModel hI.isAnomalyFree_data) (n :: m :: hs) ⟶
      standardSurface (builtModel hI.isAnomalyFree_data) ((m + n) :: hs) =>
      CategoryStruct.comp (X := standardSurface (builtModel hI.isAnomalyFree_data) (m :: n :: hs))
        (Hom.ofDiffeo s hs₁) z) (reverse_cls_split hI n m hs)))
  exact ⟨s, hs₁, t, ht₁, ⟨hc, rfl, .some (hbelt m n hs s hs₁ t ht₁ hc'), .none⟩, h⟩

end BordismPresentation.StandardPiece
