/-
The square of a loop and an edge which meet.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.HandleSquare
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquareCells
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquareLoopEdge
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquarePatterns
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardExchange

/-!
# A loop and an edge which meet

A handle inserted in the first component and the first two components joined, in the two orders,
are a square over a loop at the first component and an edge between the first two: the cells
satisfy the four equations of a square.

## Main results

* `BordismPresentation.StandardSquare.lower_join`, `genus_split`, `split_lower`: the equations of
  cells besides `loop_edge`.
* `BordismPresentation.StandardPiece.hasLeadingSquares_meet`: the squares.
-/

open CategoryTheory Bicategory

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardSquare

open BordismPresentation.StandardHandle

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (a b : ℕ) (hs : List ℕ)

/-- A handle removed in the first of two components which are joined. -/
theorem lower_join :
    joinFirst D (a + 1) b hs ≫ lower D (b + a) ▷ closed D hs =
      lower D a ▷ closed D (b :: hs) ≫ joinFirst D a b hs := by
  dsimp only [joinFirst, closed]
  rw [Category.assoc, ← comp_whiskerRight, ← lower_join_first, comp_whiskerRight]
  simp

/-- A handle inserted in a component which is split. -/
theorem genus_split :
    genus D (b + a) ▷ closed D hs ≫ splitFirst D (a + 1) b hs =
      splitFirst D a b hs ≫ genus D a ▷ closed D (b :: hs) := by
  dsimp only [splitFirst, closed]
  refine (Category.assoc _ _ _).symm.trans (((congrArg (fun z => z ≫ (α_ _ _ _).hom)
    ((comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ closed D hs)
      (genus_split_first D a b)).trans (comp_whiskerRight _ _ _)))).trans
        (Category.assoc _ _ _)).trans ?_)
  simp

/-- A handle removed in a component which is split. -/
theorem split_lower :
    splitFirst D (a + 1) b hs ≫ lower D a ▷ closed D (b :: hs) =
      lower D (b + a) ▷ closed D hs ≫ splitFirst D a b hs := by
  dsimp only [splitFirst, closed]
  refine Eq.trans ?_ (((congrArg (fun z => z ≫ (α_ _ _ _).hom)
    ((comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ closed D hs)
      (lower_split_first D a b).symm).trans (comp_whiskerRight _ _ _)))).trans
        (Category.assoc _ _ _)))
  simp

end BordismPresentation.StandardSquare

namespace BordismPresentation.StandardPiece

open scoped Manifold ContDiff
open BordismB Generation Surgery Model
open StandardAction (IsComponentAction componentMod)

variable {J : BuildInput} {hI : J.IsCircleInput} {hA : J.data.IsAnomalyFree}
  {ι : J.mul.carrier → ℂ}
  {hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ h, componentMod (builtModel hA) h →* Aut (φ.sentence (closedComponentSentence h))}
  {H : IsComponentAction (builtModel hA) φ ρ} {cover exists_translate natural}

/-- **Squares over a loop and an edge which meet.** -/
theorem hasLeadingSquares_meet :
    HasLeadingSquares (builtModel hA) (builtPieces hI hι H cover exists_translate natural) 2
      (fun _ => 0) fun i => if i then 1 else 0 := by
  intro hs hl P Q hP hQ
  obtain ⟨a, hs, rfl⟩ : ∃ a l, hs = a :: l := by
    cases hs with
    | nil => simp at hl
    | cons a l => exact ⟨a, l, rfl⟩
  obtain ⟨b, hs, rfl⟩ : ∃ b l, hs = b :: l := by
    cases hs with
    | nil => simp at hl
    | cons b l => exact ⟨b, l, rfl⟩
  obtain ⟨v, hv⟩ := hP false
  obtain ⟨w, hw⟩ := hQ false
  obtain ⟨y, ⟨w', hy⟩, hw'⟩ := hQ true
  subst hy
  refine hasSquareOver_of_cells (.genus a (b :: hs)) (.join (a + 1) b hs) (.join a b hs)
    (.genus (b + a) hs) (StandardSquare.loop_edge _ a b hs) (StandardSquare.split_lower _ a b hs)
    (StandardSquare.lower_join _ a b hs) (StandardSquare.genus_split _ a b hs)
    (loopEdgeSide hI hA hι a b hs rfl).sameCircle (edgeLoopSide hI hA hι a b hs rfl).sameCircle
    (loopEdgeSide hI hA hι a b hs rfl).carried (edgeLoopSide hI hA hι a b hs rfl).carried
    (apart_loopEdge hA hι a b hs) ?_ ?_
  · refine fun z => (standsOn_genusBelt hA hι (b :: hs) hI a v z).trans (exists_congr fun i => ?_)
    obtain ⟨u, hu⟩ := hP i
    show z ∈ connectedComponent (inFirst (componentValue (builtModel hA) a) _ v) ↔
      z ∈ connectedComponent (surfaceEquiv _ (P i))
    rw [← hu, connectedComponent_eq (mem_connectedComponent_inFirst hA (b :: hs) hI u v)]
    rfl
  · refine fun z => (standsOn_joinBelt hA hs hI a b w w' z).trans (exists_congr fun i => ?_)
    cases i
    · show z ∈ connectedComponent _ ↔ z ∈ connectedComponent (surfaceEquiv _ (Q false))
      rw [← hw]
      rfl
    · show z ∈ connectedComponent _ ↔ z ∈ connectedComponent (surfaceEquiv _ (Q true))
      rw [← hw']
      rfl

end BordismPresentation.StandardPiece
