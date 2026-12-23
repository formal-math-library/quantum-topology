/-
The square of two edges apart.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.HandleSquare
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquareCells
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.BehindHandle
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquarePatterns

/-!
# Two edges apart

The first two components joined or split pass every cell of the later components.  So the first two
components joined and the next two joined, in either order, are a square over two edges apart.

## Main results

* `BordismPresentation.StandardSquare.joinFirst_natural`, `splitFirst_natural`: the equations.
* `BordismPresentation.StandardPiece.hasLeadingSquares_edgesApart`: the squares.
-/

open CategoryTheory Bicategory

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardSquare

open BordismPresentation.MappingClass BordismPresentation.StandardHandle

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (a b : ℕ) {hs hs' : List ℕ}

/-- Two components joined in front of a cell of the later ones. -/
theorem joinFirst_natural (z : closed D hs ⟶ closed D hs') :
    joinFirst D a b hs ≫ surface D (b + a) ◁ z =
      surface D a ◁ (surface D b ◁ z) ≫ joinFirst D a b hs' := by
  dsimp only [joinFirst, closed]
  rw [Category.assoc, ← whisker_exchange]
  simp

/-- A component split in front of a cell of the later ones. -/
theorem splitFirst_natural (z : closed D hs ⟶ closed D hs') :
    surface D (b + a) ◁ z ≫ splitFirst D a b hs' =
      splitFirst D a b hs ≫ surface D a ◁ (surface D b ◁ z) := by
  dsimp only [splitFirst, closed]
  rw [← Category.assoc, whisker_exchange]
  simp

end BordismPresentation.StandardSquare

namespace BordismPresentation.StandardPiece

open scoped Manifold ContDiff
open Set Function Topology BordismB Generation Surgery Model
open StandardAction (IsComponentAction componentMod)

variable {J : BuildInput} {hI : J.IsCircleInput} {hA : J.data.IsAnomalyFree}
  {ι : J.mul.carrier → ℂ}
  {hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ h, componentMod (builtModel hA) h →* Aut (φ.sentence (closedComponentSentence h))}
  {H : IsComponentAction (builtModel hA) φ ρ} {cover exists_translate natural}

/-- **Squares over two edges apart.** -/
theorem hasLeadingSquares_edgesApart :
    HasLeadingSquares (builtModel hA) (builtPieces hI hι H cover exists_translate natural) 4
      (fun i => if i then 1 else 0) fun i => if i then 3 else 2 := by
  intro hs hl P Q hP hQ
  obtain ⟨a, b, c, d, hs, rfl⟩ : ∃ a b c d l, hs = a :: b :: c :: d :: l := by
    match hs, hl with
    | a :: b :: c :: d :: l, _ => exact ⟨a, b, c, d, l, rfl⟩
  obtain ⟨v, hv⟩ := hP false
  obtain ⟨_, ⟨v', rfl⟩, hv'⟩ := hP true
  obtain ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, hu⟩ := hQ false
  obtain ⟨_, ⟨_, ⟨_, ⟨u', rfl⟩, rfl⟩, rfl⟩, hu'⟩ := hQ true
  -- the second pair joined behind one component and behind two
  have hcd : IsHandleValue hI hι H (Cell.cls (builtModel hA) (.join c d hs))
      (joinBelt hI hA c d hs) _ _ := .join c d hs
  obtain ⟨x₂, α₂, hx₂, hα₂, -, hkeep⟩ := hcd.exists_behind (b + a)
  obtain ⟨y₀, β₀, hy₀, hβ₀, hfeet₀, -⟩ := hcd.exists_behind b
  obtain ⟨y₁, β₁, hy₁, hβ₁, hfeet₁, -⟩ := hy₀.exists_behind a
  refine hasSquareOver_of_cells (.join a b (c :: d :: hs)) hx₂ hy₁ (.join a b ((d + c) :: hs))
    (a := (behindMap (builtModel hA) (b + a) ((d + c) :: hs)).comp
      (inHead hA hs (neckLoop hA (d + c) ⟨c, by omega⟩)))
    (b := inHead hA ((d + c) :: hs) (neckLoop hA (b + a) ⟨a, by omega⟩))
    (StandardSquare.edges_apart _ a b c d hs) (StandardSquare.splitFirst_natural _ a b _)
    (StandardSquare.splitFirst_natural _ a b _) (StandardSquare.joinFirst_natural _ a b _)
    ((hα₂.trans ((sameCircle_joinBelt hA hs hI c d).map _)).symm)
    (sameCircle_joinBelt hA ((d + c) :: hs) hI a b).symm
    ((hkeep (neckLoop hA (b + a) ⟨a, by omega⟩)).congr
      (sameCircle_joinBelt hA (c :: d :: hs) hI a b).symm (.refl _))
    ((carried_join_inTail hA a b ((d + c) :: hs)
      ((⟨(surfaceEquiv _).symm, (surfaceEquiv _).symm.continuous⟩ :
        C((standardSurface (builtModel hA) ((d + c) :: hs)).carrier, _)).comp
          (inHead hA hs (neckLoop hA (d + c) ⟨c, by omega⟩)))).congr ?_ (.refl _))
    (apart_inHead_behindMap (isEmbedding_neckLoop hA (b + a) ⟨a, by omega⟩)
      ((isEmbedding_inFirst _ _).comp (isEmbedding_neckLoop hA (d + c) ⟨c, by omega⟩))).symm ?_ ?_
  · refine ((hβ₁.trans ((hβ₀.trans ((sameCircle_joinBelt hA hs hI c d).map _)).map
      (behindMap (builtModel hA) a _))).trans
        ((congrArg (SameCircle _) (ContinuousMap.ext fun z => ?_)).mp (.refl _))).symm
    refine Eq.trans ?_ (behindMap_surfaceEquiv a _ _)
    rfl
  · refine fun z => (standsOn_joinBelt hA (c :: d :: hs) hI a b v v' z).trans
      (exists_congr fun i => ?_)
    cases i
    · show z ∈ connectedComponent _ ↔ z ∈ connectedComponent (surfaceEquiv _ (P false))
      rw [← hv]
      rfl
    · show z ∈ connectedComponent _ ↔ z ∈ connectedComponent (surfaceEquiv _ (P true))
      rw [← hv']
      rfl
  · have key : ∀ w, behindMap (builtModel hA) a _ (behindMap (builtModel hA) b _
        (surfaceEquiv (closedValue (builtModel hA) (c :: d :: hs)) w)) =
        surfaceEquiv (closedValue (builtModel hA) (a :: b :: c :: d :: hs))
          (glueR (componentValue (builtModel hA) a) (closedValue (builtModel hA)
            (b :: c :: d :: hs))
            (glueR (componentValue (builtModel hA) b) (closedValue (builtModel hA) (c :: d :: hs))
              w)) := fun w =>
      (congrArg (behindMap (builtModel hA) a _) (behindMap_surfaceEquiv b _ w)).trans
        (behindMap_surfaceEquiv a _ _)
    refine fun z => (hfeet₁ _ (hfeet₀ _ (standsOn_joinBelt hA hs hI c d u u')) z).trans
      (exists_congr fun i => ?_)
    cases i
    · refine iff_of_eq (congrArg (fun w => z ∈ connectedComponent w) ((key _).trans ?_))
      exact congrArg (surfaceEquiv (closedValue (builtModel hA) (a :: b :: c :: d :: hs))) hu
    · refine iff_of_eq (congrArg (fun w => z ∈ connectedComponent w) ((key _).trans ?_))
      exact congrArg (surfaceEquiv (closedValue (builtModel hA) (a :: b :: c :: d :: hs))) hu'

end BordismPresentation.StandardPiece
