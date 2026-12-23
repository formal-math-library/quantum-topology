/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnedMiddles

/-!
# The boundary sides of the turned first stage

Every side on the rim and every half of a slit is a side of one triangle of the turned first
stage, and the other sides have their middles inside the page.  Labels shared along the turned row
depend on the middle of a side alone.

## Main definitions

* `FieldTheoryResults.CutBook.boundSide`, `FieldTheoryResults.CutBook.boundLabel`: the boundary sides and their labels.

## Main results

* `FieldTheoryResults.CutBook.inner_or_boundSide`: every side.
* `FieldTheoryResults.CutBook.SharedTurned.eq_of_crossPair`: one label at one middle.
-/

open Function Set

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex rimPair)
open DefectTQFT.BookPage (corner corner_slot corner_end gap_ne_slit)

variable {n : ℕ}

/-- **The sides of the turned first stage on the boundary**: six of the rim and two at each
slit. -/
def boundSide : Fin 6 ⊕ (Fin n × Bool) → Index n × Fin 3
  | .inl j => ![(.inr (.inl (0, false)), 0), (.inr (.inr false), 0), (.inr (.inr false), 2),
      (.inr (.inl (Fin.last n, true)), 2), (.inr (.inr true), 2), (.inr (.inr true), 0)] j
  | .inr (k, b) => (.inl (k, b), bif b then 2 else 0)

/-- The label of a turned row at a boundary side. -/
def boundLabel {J I₀ : Type*} (σ : Index n → (Fin 3 → J) × I₀) (x : Fin 6 ⊕ (Fin n × Bool)) : J :=
  (σ (boundSide x).1).1 (boundSide x).2

/-- The ends of a boundary side. -/
theorem crossPair_boundSide (x : Fin 6 ⊕ (Fin n × Bool)) :
    crossPair (boundSide x).1 (boundSide x).2 =
      Sum.elim (fun j => s((rimPair n j).1, (rimPair n j).2))
        (fun c => s(Vertex.leftEnd c.1, Vertex.rightEnd c.1)) x := by
  rcases x with j | ⟨k, b⟩
  · fin_cases j <;>
      simp [boundSide, crossPair, sidePair, turnedTable_corners, corner_end, Fin.succAbove,
        rimPair, Model.rimEdges, gapLeft, gapRight]
  · cases b <;>
      simp [boundSide, crossPair, sidePair, turnedTable_corners, corner_slot, Fin.succAbove]

/-- A side on the rim is that side. -/
theorem eq_boundSide_of_rim {y : Index n} {m : Fin 3} {j : Fin 6}
    (e : crossPair y m = s((rimPair n j).1, (rimPair n j).2)) : (y, m) = boundSide (.inl j) := by
  rcases y with ⟨i, b⟩ | ⟨⟨g, hg⟩, b⟩ | b
  · cases b <;> fin_cases m <;> fin_cases j <;>
      simp [crossPair, sidePair, turnedTable_corners, corner_slot, Fin.succAbove, rimPair,
        Model.rimEdges] at e
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hg) with rfl | hlt <;> rcases g with _ | g <;>
      cases b <;> fin_cases m <;> fin_cases j <;>
      simp_all [crossPair, sidePair, turnedTable_corners, Fin.succAbove, rimPair, Model.rimEdges,
        gapLeft, gapRight, Fin.ext_iff, Nat.ne_of_lt, boundSide]
  · cases b <;> fin_cases m <;> fin_cases j <;>
      simp [crossPair, sidePair, turnedTable_corners, corner_end, Fin.succAbove, rimPair,
        Model.rimEdges, boundSide] at e ⊢

variable (w : List (Fin (n - 1) × Bool))

/-- **The middle of a boundary side** is that of the row. -/
theorem middle_boundSide (x : Fin 6 ⊕ (Fin n × Bool)) :
    stageMiddle (turnedLayering w) 0 (number n (boundSide x).1) (boundSide x).2 =
      boundMiddle w x := by
  rcases x with j | ⟨k, b⟩
  · exact (exists_boundMiddle_eq w).1 j (crossPair_boundSide _)
  · obtain ⟨b', h₁, -, h₃⟩ := (exists_boundMiddle_eq w).2 k (crossPair_boundSide (.inr (k, b)))
    rw [h₃]
    obtain rfl : b = b' := congrArg Prod.snd (Sum.inl_injective h₁)
    rfl

/-- **Every side is inside the page or on the boundary.** -/
theorem inner_or_boundSide (y : Index n) (m : Fin 3) :
    stageMiddle (turnedLayering w) 0 (number n y) m ∈ innerPage n ∨
      ∃ x, (y, m) = boundSide x := by
  by_cases hr : ∃ j, crossPair y m = s((rimPair n j).1, (rimPair n j).2)
  · obtain ⟨j, hj⟩ := hr
    exact Or.inr ⟨_, eq_boundSide_of_rim hj⟩
  by_cases hs : ∃ l, crossPair y m = s(Vertex.leftEnd l, Vertex.rightEnd l)
  · obtain ⟨l, hl⟩ := hs
    obtain ⟨b, rfl, rfl, -⟩ := (exists_boundMiddle_eq w).2 l hl
    exact Or.inr ⟨.inr (l, b), rfl⟩
  push Not at hr hs
  exact Or.inl (middle_mem_innerPage w hr hs)

/-- A side that is not broken does not cross a gap. -/
theorem crossPair_ne_gap {y : Index n} {m : Fin 3}
    (h : ∀ g b, ¬ (y = .inr (.inl (g, b)) ∧ m = 1)) (g : Fin (n + 1)) :
    crossPair y m ≠ s(gapRight g, gapLeft g) := by
  intro e
  have hR : gapRight g ≠ .bottom ∧ gapRight g ≠ .top ∧ gapRight g ≠ .leftDown ∧
      gapRight g ≠ .rightUp := by
    unfold gapRight
    split_ifs <;> simp
  have hL : gapLeft g ≠ .bottom ∧ gapLeft g ≠ .top ∧ gapLeft g ≠ .leftDown ∧
      gapLeft g ≠ .rightUp := by
    unfold gapLeft
    split_ifs <;> simp
  have no : ∀ u : Vertex n, u ∈ crossPair y m →
      u ≠ .bottom ∧ u ≠ .top ∧ u ≠ .leftDown ∧ u ≠ .rightUp := by
    intro u hu
    rw [e, Sym2.mem_iff] at hu
    rcases hu with rfl | rfl <;> assumption
  rcases y with ⟨i, b⟩ | ⟨g', b⟩ | b
  · cases b <;> fin_cases m <;> first
      | (simp [crossPair, sidePair, turnedTable_corners, corner_slot, Fin.succAbove] at e no; done)
      | exact gap_ne_slit g i (e.symm.trans (by
          simp [crossPair, sidePair, turnedTable_corners, corner_slot, Fin.succAbove]))
  · have h1 : m ≠ 1 := fun h1 => h g' b ⟨rfl, h1⟩
    cases b <;> fin_cases m <;>
      simp [crossPair, sidePair, turnedTable_corners, Fin.succAbove] at e no h1
  · cases b <;> fin_cases m <;>
      simp [crossPair, sidePair, turnedTable_corners, corner_end, Fin.succAbove] at e no

/-- **Shared labels depend on the middle alone**: sides that are no slits and cross one pair of
ends have one label. -/
theorem SharedTurned.eq_of_crossPair {J I₀ : Type*} {σ : Index n → (Fin 3 → J) × I₀}
    (hσ : SharedTurned σ) {y y' : Index n} {m m' : Fin 3}
    (e : crossPair y m = crossPair y' m')
    (hne : ∀ l, crossPair y m ≠ s(Vertex.leftEnd l, Vertex.rightEnd l)) :
    (σ y).1 m = (σ y').1 m' := by
  have gap_inj : Injective fun g : Fin (n + 1) => s(gapRight g, gapLeft g) := by
    intro g g' h
    rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only [gapRight] at h₁
      split_ifs at h₁ with a c c
      · exact a.trans c.symm
      · exact Fin.castPred_inj.1 (Vertex.leftEnd.inj h₁)
    · exfalso
      simp only [gapRight, gapLeft] at h₁
      split_ifs at h₁
  have broken : ∀ (g : Fin (n + 1)) (b : Bool),
      crossPair (.inr (.inl (g, b))) (1 : Fin 3) = s(gapRight g, gapLeft g) :=
    fun g b => by simp [crossPair]
  have plain : ∀ {z : Index n} {q : Fin 3}, (∀ g b, ¬ (z = .inr (.inl (g, b)) ∧ q = 1)) →
      crossPair z q = sidePair (turnedTable n z) q ∧
        sidePair (turnedTable n z) q ≠ s(Vertex.bottom, Vertex.top) := by
    rintro (⟨i, b⟩ | ⟨g, b⟩ | b) q hq
    · refine ⟨rfl, ?_⟩
      cases b <;> fin_cases q <;>
        simp [sidePair, turnedTable_corners, corner_slot, Fin.succAbove]
    · have h1 : q ≠ 1 := fun h1 => hq g b ⟨rfl, h1⟩
      refine ⟨by simp [crossPair, h1], ?_⟩
      cases b <;> fin_cases q <;>
        simp [sidePair, turnedTable_corners, Fin.succAbove, gapLeft, gapRight] at h1 ⊢ <;>
        split_ifs <;> simp
    · refine ⟨rfl, ?_⟩
      cases b <;> fin_cases q <;>
        simp [sidePair, turnedTable_corners, corner_end, Fin.succAbove]
  by_cases hy : ∀ g b, ¬ (y = .inr (.inl (g, b)) ∧ m = 1)
  · by_cases hy' : ∀ g b, ¬ (y' = .inr (.inl (g, b)) ∧ m' = 1)
    · obtain ⟨h₁, h₂⟩ := plain hy
      obtain ⟨h₁', -⟩ := plain hy'
      exact hσ.side _ _ _ _ (h₁.symm.trans (e.trans h₁')) (fun l => h₁ ▸ hne l) h₂
    · push Not at hy'
      obtain ⟨g, b, rfl, rfl⟩ := hy'
      exact absurd (e.trans (broken g b)) (crossPair_ne_gap hy g)
  · push Not at hy
    obtain ⟨g, b, rfl, rfl⟩ := hy
    by_cases hy' : ∀ g b, ¬ (y' = .inr (.inl (g, b)) ∧ m' = 1)
    · exact absurd (e.symm.trans (broken g b)) (crossPair_ne_gap hy' g)
    · push Not at hy'
      obtain ⟨g', b', rfl, rfl⟩ := hy'
      obtain rfl := gap_inj ((broken g b).symm.trans (e.trans (broken g' b')))
      cases b <;> cases b' <;> first | rfl | exact hσ.across g | exact (hσ.across g).symm

end FieldTheoryResults.CutBook

end
