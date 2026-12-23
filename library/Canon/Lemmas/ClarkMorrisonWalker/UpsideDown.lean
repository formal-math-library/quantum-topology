/-
Surfaces between ends without marks, turned upside down.
-/
import Canon.Lemmas.ClarkMorrisonWalker.RegionCutting
import Canon.Lemmas.ClarkMorrisonWalker.Components

/-!
# Surfaces upside down

Between ends without marks a surface read from its target to its source is again a surface: the
regions, the seams and the sides of their fringes are kept and only the ends change places.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.upsideDown`;
* `ClarkMorrisonWalker.DisorientedSurface.degree_upsideDown`.
-/

noncomputable section

namespace ClarkMorrisonWalker

open Sum

variable {S T : DisorientedSmoothing}

/-- A piece of boundary with the two ends exchanged. -/
def swapEnds {Z : Type} : BoundaryPiece T S Z ≃ BoundaryPiece S T Z :=
  ((Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumComm _ _).sumCongr (Equiv.refl _))).trans
    (Equiv.sumAssoc _ _ _)

/-- Circles have no marks. -/
theorem isEmpty_mark_ofCircles (ι : Type) [Finite ι] :
    IsEmpty (DisorientedSmoothing.ofCircles ι).Mark :=
  inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))

namespace DisorientedSurface

variable [IsEmpty S.Mark] [IsEmpty T.Mark] (Y : DisorientedSurface S T)

/-- A surface between ends without marks from its target to its source. -/
def upsideDown : DisorientedSurface T S :=
  have : IsEmpty (EndMark T S) := ⟨Sum.elim isEmptyElim isEmptyElim⟩
  ofClosedSeams (fun p => Y.regionOf (swapEnds p)) Y.euler Y.dots fun r => by
    have : IsEmpty (EndMark S T) := ⟨Sum.elim isEmptyElim isEmptyElim⟩
    obtain ⟨g, hg⟩ := Y.exists_genus_closedSeams r
    refine ⟨g, hg.trans ?_⟩
    rw [Nat.card_congr (swapEnds.subtypeEquiv fun p => Iff.rfl :
      {p // Y.regionOf (swapEnds p) = r} ≃ {p // Y.regionOf p = r})]

/-- Upside down the degree is unchanged. -/
theorem degree_upsideDown : Y.upsideDown.degree = Y.degree := by
  have : IsEmpty (EndMark T S) := ⟨Sum.elim isEmptyElim isEmptyElim⟩
  have : IsEmpty (EndMark S T) := ⟨Sum.elim isEmptyElim isEmptyElim⟩
  simp only [degree, eulerChar, Nat.card_of_isEmpty]
  rfl

end DisorientedSurface

end ClarkMorrisonWalker

end
