/-
The words of the Borromean arcs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Word
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.BorromeanClasses
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Incidences
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.PresentedSlots

/-!
# The words of the Borromean arcs

The word of three arcs twisted by a commutator of clasps is that of three arcs with a Borromean
window; with a trivial commutator it is that of three arcs.  So the classes of the arcs are those
of the Borromean pair.

## Main results

* `FiniteTypeFoundations.exists_capsClass`, `FiniteTypeFoundations.exists_windowClass`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

/-- The arcs twisted by the commutator are three arcs with the window. -/
theorem windowWord_eq_ofWord
    (h : IsPath (pairSigns 0) (borromeanArcs fun _ => false).slabWord (pairSigns 3)) :
    windowWord = ofWord _ h := by
  simp only [windowWord, windowArcs, windowLegs, passOver, borromean, clasp, Bool.not_true,
    Pivotal.monodromy, braiding_pt_pt]
  rfl

/-- The arcs twisted by a trivial commutator are three arcs: their crossings cancel. -/
theorem capsWord_eq_ofWord (h : IsPath (pairSigns 0)
      (borromeanArcs ![true, false, true, false]).slabWord (pairSigns 3)) :
    capsWord = ofWord _ h := by
  let v : Canon.BraidWord 6 := [(1, false), (3, false), (2, false), (1, true), (1, false),
    (0, true), (0, false), (1, true), (1, false), (0, true), (0, false), (2, true), (3, true),
    (1, true)]
  have hv : Canon.BraidGroup.ofWord v = Canon.BraidGroup.ofWord ([] : Canon.BraidWord 6) := by
    simp [v, Canon.BraidGroup.ofWord]
  have hp : IsPath (pairSigns 3) (crossingSlabs (positions v) (pairSigns 3)) (pairSigns 3) := by
    decide
  let cups : List (Slab RibbonCat.sig) :=
    (borromeanArcs ![true, false, true, false]).slabWord.take 3
  have hc : IsPath (pairSigns 0) cups (pairSigns 3) := by decide
  have e : ofWord (crossingSlabs (positions v) (pairSigns 3)) hp = 𝟙 _ :=
    (ofWord_crossingSlabs_congr hv (M := pairSigns 3) rfl hp (N := pairSigns 3) rfl).trans
      (ofWord_nil _)
  calc capsWord = ofWord cups hc := by
        simp only [capsWord, cupArcs]; rfl
    _ = ofWord cups hc ≫ ofWord _ hp := by rw [e, Category.comp_id]
    _ = ofWord (cups ++ crossingSlabs (positions v) (pairSigns 3)) (hc.append hp) :=
        (ofWord_append hc hp).symm
    _ = _ := rfl

/-- The class of twisted arcs is presented by their word. -/
theorem exists_presentsWord_borromeanArcs (σ : Fin 4 → Bool) :
    ∃ (c : LagrangianClass 3 0) (S : FramedTangleB (3 + 0) 0),
      (borromeanArcs σ).Presents (presentationComponents 3 0 0) S ∧ IsPresentedClass S c.1 ∧
        PresentsWord (pairSigns 0) (pairSigns 3) (borromeanArcs σ).slabWord c.1 := by
  obtain ⟨c, S, hD, hc, -⟩ := exists_borromeanClass σ
  obtain ⟨B, M, hB, hM⟩ := hc
  exact ⟨c, S, hD, ⟨B, M, hB, hM⟩,
    PresentsWord.of_diagram hB.hasStandardEnds hD ⟨B, M, hB, hM⟩⟩

/-- **Three arcs present the class of the trivial arcs.** -/
theorem exists_capsClass : ∃ (E : LagrangianClass 3 0) (S : FramedTangleB (3 + 0) 0),
    (borromeanArcs ![true, false, true, false]).Presents (presentationComponents 3 0 0) S ∧
      IsPresentedClass S E.1 ∧ PresentsHom capsWord E.1 := by
  obtain ⟨c, S, hD, hc, hW⟩ := exists_presentsWord_borromeanArcs ![true, false, true, false]
  exact ⟨c, S, hD, hc, _, hW.isPath, (capsWord_eq_ofWord hW.isPath).symm, hW⟩

/-- **Three arcs with the window present the class of the twisted arcs.** -/
theorem exists_windowClass : ∃ (B : LagrangianClass 3 0) (S : FramedTangleB (3 + 0) 0),
    (borromeanArcs fun _ => false).Presents (presentationComponents 3 0 0) S ∧
      IsPresentedClass S B.1 ∧ PresentsHom windowWord B.1 := by
  obtain ⟨c, S, hD, hc, hW⟩ := exists_presentsWord_borromeanArcs fun _ => false
  exact ⟨c, S, hD, hc, _, hW.isPath, (windowWord_eq_ofWord hW.isPath).symm, hW⟩

end FiniteTypeFoundations

end
