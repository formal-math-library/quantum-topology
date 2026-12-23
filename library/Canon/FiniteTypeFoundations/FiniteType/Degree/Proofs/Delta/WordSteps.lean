/-
Delta steps of words that present classes.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Steps
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Crossings
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.SlotWords
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence

/-!
# Delta steps of words that present classes

Words that present classes and differ by one delta step present classes which are the same or
differ by one surgery along a Y-graph, in each direction.

## Main results

* `FiniteTypeFoundations.PresentsWord.exists_of_deltaStep`,
  `FiniteTypeFoundations.PresentsWord.exists_of_deltaStep_symm`.
-/

open TangleB
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ} {v w : List Bool} {W W' : List (Slab RibbonCat.sig)}
  {x : CobordismClass g f}

/-- A word that presents a class is the word of a tangle with standard ends which presents it. -/
theorem PresentsWord.exists_isWordOfClass (h : PresentsWord v w W x) :
    ∃ k, IsWordOfClass k v w W x := by
  obtain ⟨c, S, D, hS, hP, hx, hv, hD, hW, he⟩ := h
  refine ⟨c, hW, S, hS, ?_, hx⟩
  subst hv
  obtain rfl : boundarySigns D.top = w := isPath_target_eq D.isPath_slabWord hD
  exact wordClass_eq_of_ofWord_eq hD hW he ▸ hP.isClassOf_slabWord

/-- The word of a tangle with standard ends presents its class, the ends being bracketed. -/
theorem IsWordOfClass.presentsWord (h : IsWordOfClass k v w W x) (t b : NonAssocWord Bool)
    (ht : boundarySigns t = w) (hb : boundarySigns b = v) : PresentsWord v w W x := by
  obtain ⟨hW, S, hS, hc, hx⟩ := h
  obtain ⟨eb, et⟩ := hc.1
  obtain ⟨D, hP, hDt, hDb⟩ :=
    QTangleDecomposition.exists_presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S t b
      (ht.trans et.symm) (hb.trans eb.symm)
  subst hDt hDb
  subst ht hb
  refine ⟨k, S, D, hS, hP, hx, rfl, D.isPath_slabWord, hW, ?_⟩
  exact FramedHom.stacking.ofWord_eq_of_wordClass_eq _ _ _ _
    (hP.isClassOf_slabWord.eq hc)

/-- **A delta step of a word that presents a class is at most one surgery along a Y-graph.** -/
theorem PresentsWord.exists_of_deltaStep (h : DeltaStep v w W W') (hx : PresentsWord v w W x) :
    ∃ y, PresentsWord v w W' y ∧ (x = y ∨ ∃ M N : Cobordism g f,
      Quot.mk _ M = x ∧ Quot.mk _ N = y ∧ M.IsYGraphSurgery N) := by
  obtain ⟨k, hk⟩ := hx.exists_isWordOfClass
  obtain ⟨c, S, D, -, -, -, hv, hD, -⟩ := hx
  obtain ⟨y, hy, e⟩ := (exists_isWordOfClass_of_deltaStep h).1 x hk
  subst hv
  exact ⟨y, hy.presentsWord D.top D.bottom (isPath_target_eq D.isPath_slabWord hD) rfl, e⟩

/-- **A delta step backwards is at most one surgery along a Y-graph.** -/
theorem PresentsWord.exists_of_deltaStep_symm (h : DeltaStep v w W W')
    (hx : PresentsWord v w W' x) :
    ∃ y, PresentsWord v w W y ∧ (x = y ∨ ∃ M N : Cobordism g f,
      Quot.mk _ M = x ∧ Quot.mk _ N = y ∧ M.IsYGraphSurgery N) := by
  obtain ⟨k, hk⟩ := hx.exists_isWordOfClass
  obtain ⟨c, S, D, -, -, -, hv, hD, -⟩ := hx
  obtain ⟨y, hy, e⟩ := (exists_isWordOfClass_of_deltaStep h).2 x hk
  subst hv
  exact ⟨y, hy.presentsWord D.top D.bottom (isPath_target_eq D.isPath_slabWord hD) rfl, e⟩

end FiniteTypeFoundations

end
