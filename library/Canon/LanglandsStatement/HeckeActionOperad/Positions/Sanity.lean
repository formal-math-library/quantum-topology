import Canon.LanglandsStatement.HeckeActionOperad.Positions
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the kinds of positions

The positions of an object, which its functor to pointed finite sets counts, are its colours, its
scalar colours and the module, each once.
-/

namespace LanglandsStatement.HeckeActionOperad.PositionsSanity

universe w

open InfinityCat

/-- Every kind is that of exactly one position. -/
theorem slot_bijective (X : HeckeActionOperad.{w}) : Function.Bijective X.slot := by
  constructor
  · intro p q h
    induction p using Fin.addCases with
    | left a =>
      induction q using Fin.addCases with
      | left b =>
        rw [slot_castAdd, slot_castAdd] at h
        cases h
        rfl
      | right j =>
        rw [slot_castAdd, slot_natAdd] at h
        induction j using Fin.lastCases <;> simp at h
    | right i =>
      induction q using Fin.addCases with
      | left b =>
        rw [slot_castAdd, slot_natAdd] at h
        induction i using Fin.lastCases <;> simp at h
      | right j =>
        rw [slot_natAdd, slot_natAdd] at h
        induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp_all
  · rintro (a | i | _)
    · exact ⟨_, slot_castAdd a⟩
    · exact ⟨_, (slot_natAdd i.castSucc).trans (Fin.lastCases_castSucc ..)⟩
    · exact ⟨_, (slot_natAdd (Fin.last _)).trans Fin.lastCases_last⟩

/-- There are as many kinds as positions in the pointed set under an object. -/
theorem card_slot_eq_toFinPtd (X : HeckeActionOperad.{w}) :
    Nat.card (Slot X) = (toFinPtd.obj X).card :=
  (Nat.card_eq_of_bijective X.slot (slot_bijective X)).symm.trans (Nat.card_fin _)

/-- The module counts once, whatever its labels, and so does a colour. -/
theorem card_slot (P : FactorisationOperad.{w}) (s m : ℕ) :
    Nat.card (Slot ⟨P, MarkedFin.of s, m⟩) = P.index.card + s + 1 :=
  card_slot_eq_toFinPtd _

/-- Two colours of three labels each, one scalar and the module with five labels make four
positions. -/
theorem card_slot_example :
    Nat.card (Slot.{w} ⟨⟨FinPtd.of 2, fun _ => .whole 2 true⟩, MarkedFin.of 1, 5⟩) = 4 :=
  card_slot _ 1 5

end LanglandsStatement.HeckeActionOperad.PositionsSanity
