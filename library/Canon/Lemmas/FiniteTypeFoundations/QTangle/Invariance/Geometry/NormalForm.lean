import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Renumbered
import Canon.Lemmas.Tangle.Ribbon.StackingTangles
import Canon.Lemmas.Tangle.Ribbon.WordTops

/-!
# Blackboard pictures that keep the numbers of the components

Every framed tangle is, component by component, isotopic with free ends to a tangle with
blackboard framing whose diagram reads a word of slabs: the curls of the word make up the framing.

## Main results

* `FiniteTypeFoundations.exists_numbered_isMorseWord`: the picture.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set TangleB
open Autonomous.WordCat (Slab)

variable {a c : ℕ}

/-- **Every framed tangle has a blackboard picture that keeps the numbers.** -/
theorem exists_numbered_isMorseWord (S : FramedTangleB a c) :
    ∃ (T : FramedTangleB a c) (W : List (Slab RibbonCat.sig)),
      T.IsBlackboard ∧ T.toTangleB.IsMorseWord W ∧ T.topWord = S.topWord ∧
        T.botWord = S.botWord ∧ ∃ T₁, T.IsRescaling T₁ ∧ ∃ F : ℝ → FramedTangleB a c,
          FramedTangleB.IsSmoothFamily F ∧ IsNumberedReparam T₁ (F 0) ∧
            IsNumberedReparam (F 1) S := by
  obtain ⟨W, h, hW⟩ := FramedHom.stacking.exists_wordClass_eq
    (FramedHom.mk S (⟨rfl, rfl⟩ : S.HasEnds S.botWord S.topWord))
  obtain ⟨a', c', T, hb, hv, ⟨hbot, htop⟩, hM⟩ := exists_isMorseWord_of_isPath W h
  have hcT : (FramedHom.stacking.wordClass W h).IsClassOf T :=
    FramedHom.stacking.isClassOf_wordClass_of_botWord_eq W T hb hv hM h hbot
  rw [hW] at hcT
  have hcS := FramedHom.isClassOf_mk S (⟨rfl, rfl⟩ : S.HasEnds S.botWord S.topWord)
  obtain ⟨rfl, rfl⟩ := hcT.components hcS
  obtain ⟨σ, τ, T₁, hR, hF⟩ :=
    exists_numbered_of_freeEndIsotopic (hcT.freeEndIsotopic hcS)
  exact ⟨renumbered T σ τ, W, isBlackboard_renumbered hb, isMorseWord_renumbered hM,
    (faceWord_renumbered true).trans htop, (faceWord_renumbered false).trans hbot, T₁, hR, hF⟩

end FiniteTypeFoundations

end
