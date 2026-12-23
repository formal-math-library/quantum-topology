/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.PageRow
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.StageDegrees
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnedDegrees

/-!
# The sides of the turned first stage

A side of a turned gap other than the broken one is a side of the row of the book.  So sides of
the turned first stage with the same ends that are no slits and not broken are one curve, as are
the two broken sides of one gap, and the degrees of the sides at the start of a cut book are
degrees of a turned row.

## Main results

* `FieldTheoryResults.CutBook.exists_row_side`: a side of the row.
* `FieldTheoryResults.CutBook.turned_edgeCurve_eq`, `FieldTheoryResults.CutBook.across_edgeCurve_eq`: one curve.
* `FieldTheoryResults.CutBook.isTurnedDegree_stageDegree`: the degrees.
-/

open Function Set

universe w'

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)
open DefectTQFT.BookPage (corner gap_ne_slit)

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The place of a triangle of a turned gap in its flip. -/
theorem number_gap (g : Fin (n + 1)) (b : Bool) :
    number n (.inr (.inl (g, b))) = (gapFlip g).pair !b := by
  cases b <;> rfl

/-- The triangles off the gaps are no triangles of a flip of a gap. -/
theorem pair_ne_number {y : Index n} (hy : ∀ g b, y ≠ .inr (.inl (g, b))) (g : Fin (n + 1))
    (b : Bool) : (gapFlip g).pair b ≠ number n y := fun e => by
  refine hy g (!b) ((number n).injective ?_).symm
  rw [number_gap, Bool.not_not, e]

/-- The points of a triangle of a turned gap. -/
theorem tri_turned_gap (g : Fin (n + 1)) (b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    (turnedLayering w).tri 0 (number n (.inr (.inl (g, b)))) q =
      gapQuad w g (proj turnOrder evenRatios
        (stdSimplex.map (lowerFace turnOrder !b).succAbove q)) := by
  rw [number_gap]
  exact (turnedLayering_gap w g !b).1 q

/-- **A side of the turned first stage that is not broken is a side of the row.** -/
theorem exists_row_side (y : Index n) (a b : Fin 3)
    (h : s((turnedTable n y).1 a, (turnedTable n y).1 b) ≠ s(Vertex.bottom, Vertex.top)) :
    ∃ y₁ a₁ b₁, corner y₁ a₁ = (turnedTable n y).1 a ∧ corner y₁ b₁ = (turnedTable n y).1 b ∧
      ∀ s, (turnedLayering w).tri 0 (number n y) (edgeCurve a b s) =
        (bookSchedule w).tri 0 (number n y₁) (edgeCurve a₁ b₁ s) := by
  by_cases hy : ∀ g c, y ≠ .inr (.inl (g, c))
  · refine ⟨y, a, b, ?_, ?_, fun s => ?_⟩
    · rcases y with _ | ⟨g, c⟩ | _ <;> first | rfl | exact absurd rfl (hy g c)
    · rcases y with _ | ⟨g, c⟩ | _ <;> first | rfl | exact absurd rfl (hy g c)
    · rw [(turnedLayering_of_notGap w (pair_ne_number hy)).1]
      rfl
  push Not at hy
  obtain ⟨g, c, rfl⟩ := hy
  have hfaces : ∀ (c : Bool) (a b : Fin 3),
      s((lowerFace turnOrder c).succAbove a, (lowerFace turnOrder c).succAbove b) ≠ s(0, 3) →
      ∃ e a' b', (upperFace turnOrder e).succAbove a' = (lowerFace turnOrder c).succAbove a ∧
        (upperFace turnOrder e).succAbove b' = (lowerFace turnOrder c).succAbove b := by
    decide
  obtain ⟨e, a', b', ha, hb⟩ := hfaces (!c) a b fun e => h (congrArg (Sym2.map (gapCorners g)) e)
  refine ⟨.inr (.inl (g, !e)), a', b', ?_, ?_, fun s => ?_⟩
  · show (rowTable n (number n _)).1 a' = _
    rw [number_gap, Bool.not_not, rowTable_gapFlip]
    exact congrArg (gapCorners g) ha
  · show (rowTable n (number n _)).1 b' = _
    rw [number_gap, Bool.not_not, rowTable_gapFlip]
    exact congrArg (gapCorners g) hb
  · rw [tri_turned_gap, number_gap, Bool.not_not, (gapQuad_spec w g).2.2.1, map_edgeCurve,
      map_edgeCurve, ha, hb]

/-- **Sides with the same ends that are no slit and not broken are one curve.** -/
theorem turned_edgeCurve_eq {y y' : Index n} {a b a' b' : Fin 3}
    (ha : (turnedTable n y).1 a = (turnedTable n y').1 a')
    (hb : (turnedTable n y).1 b = (turnedTable n y').1 b')
    (hne : ∀ l, s((turnedTable n y).1 a, (turnedTable n y).1 b) ≠
      s(Vertex.leftEnd l, Vertex.rightEnd l))
    (h : s((turnedTable n y).1 a, (turnedTable n y).1 b) ≠ s(Vertex.bottom, Vertex.top))
    (s : unitInterval) :
    (turnedLayering w).tri 0 (number n y) (edgeCurve a b s) =
      (turnedLayering w).tri 0 (number n y') (edgeCurve a' b' s) := by
  obtain ⟨y₁, a₁, b₁, h₁, h₂, h₃⟩ := exists_row_side w y a b h
  obtain ⟨y₂, a₂, b₂, h₄, h₅, h₆⟩ := exists_row_side w y' a' b' (by rwa [← ha, ← hb])
  rw [h₃, h₆]
  exact tri_edgeCurve_eq w (Nat.zero_le _) (h₁.trans (ha.trans h₄.symm))
    (h₂.trans (hb.trans h₅.symm)) (fun l => by
      show s(corner y₁ a₁, corner y₁ b₁) ≠ _
      rw [h₁, h₂]
      exact hne l) s

/-- **The two broken sides of a gap are one curve.** -/
theorem across_edgeCurve_eq (g : Fin (n + 1)) (s : unitInterval) :
    (turnedLayering w).tri 0 (number n (.inr (.inl (g, true)))) (edgeCurve 2 0 s) =
      (turnedLayering w).tri 0 (number n (.inr (.inl (g, false)))) (edgeCurve 2 0 s) := by
  rw [tri_turned_gap, tri_turned_gap, map_edgeCurve, map_edgeCurve]
  rfl

/-- **The degrees at the start of a cut book are those of a turned row.** -/
theorem isTurnedDegree_stageDegree {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] {S : Set (Fin (turnedLayering w).size)}
    {f : C(page n × Icc (0 : ℝ) 1, M)} {g : C(page n × Icc (0 : ℝ) 1, N)}
    (hg : (turnedLayering w).IsCutMap S f g)
    (hf : IsBookMap (innerPage n) (fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p))) f)
    {G : Type w'} [Group G] (ρ : PathDegree N G) :
    IsTurnedDegree fun y a b => hg.stageDegree hf ρ 0 (number n y) a b where
  trans _ := hg.stageDegree_trans hf ρ (Nat.zero_le _) _ _ _ _
  across g := hg.stageDegree_congr hf ρ (across_edgeCurve_eq w g)
  side _ _ _ _ _ _ ha hb hne h := hg.stageDegree_congr hf ρ (turned_edgeCurve_eq w ha hb hne h)

end FieldTheoryResults.CutBook

end
