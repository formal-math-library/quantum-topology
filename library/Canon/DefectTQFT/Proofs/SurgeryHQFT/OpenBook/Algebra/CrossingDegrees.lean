/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.Crossing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Letter

/-!
# The degrees of the nine flips of a crossing

Degrees of the sides of the triangles of a window that follow its nine flips are determined by
those before the first: the tetrahedra are those of the crossing and the triangles after the last
are the window of the crossed slots.

## Main definitions

* `DefectTQFT.BookPage.windowDegree`: the degrees of the sides in a window.
* `DefectTQFT.BookPage.IsLetterDegree`: degrees that follow the flips.

## Main results

* `DefectTQFT.BookPage.IsLetterDegree.tetra_eq`, `IsLetterDegree.windowDegree_last`.
-/

noncomputable section

universe w'

namespace DefectTQFT.BookPage

open SurgeryHQFT.OpenBook (lowerFace upperFace)
open SurgeryHQFT.OpenBook.Stages (lowFlip turnPlace)

variable {G : Type w'} [Group G] {ι : Type} (d : ι → G)

/-- The degree of an edge of a tetrahedron from a corner to a later one. -/
def Tetra.deg (T : Tetra G) (a b : Fin 4) : G :=
  match a, b with
  | 0, 1 => T.g01
  | 0, 2 => T.g02
  | 0, 3 => T.g03
  | 1, 2 => T.g12
  | 1, 3 => T.g13
  | 2, 3 => T.g23
  | _, _ => 1

/-- The degrees of a triangle with the sides `x` from the first corner, `y` to the last and `z`
from the first to the last. -/
def triangleDegree (x y z : G) (p l : Fin 3) : G :=
  if p = 0 ∧ l = 1 then x else if p = 1 then y else z

/-- **The degrees of the sides of a window**, its triangles numbered as before a crossing. -/
def windowDegree (u ut : G) (a b : Block G ι) (g q qt : G) : Fin 10 → Fin 3 → Fin 3 → G :=
  ![triangleDegree a.leg a.gap u, triangleDegree a.gap ut a.top,
    triangleDegree a.leg 1 a.leg, triangleDegree (d a.lab) a.behindTop a.top,
    triangleDegree b.leg b.gap a.leg, triangleDegree b.gap a.behindTop b.top,
    triangleDegree b.leg 1 b.leg, triangleDegree (d b.lab) b.behindTop b.top,
    triangleDegree q g b.leg, triangleDegree g b.behindTop qt]

/-- Degrees of the sides of the triangles between the flips of a crossing and of the edges of
their tetrahedra: they agree at the faces, kept triangles keep theirs and they multiply. -/
structure IsLetterDegree (W : Fin 10 → Fin 10 → Fin 3 → Fin 3 → G)
    (T : Fin 9 → Fin 4 → Fin 4 → G) : Prop where
  /-- The lower faces. -/
  lower : ∀ m b p l, p < l → W (Fin.castSucc m) ((lowFlip m).pair b) p l =
    T m ((lowerFace (lowFlip m).order b).succAbove p) ((lowerFace (lowFlip m).order b).succAbove l)
  /-- The upper faces. -/
  upper : ∀ m b p l, p < l → W (Fin.succ m) ((lowFlip m).pair b) p l =
    T m ((upperFace (lowFlip m).order b).succAbove p) ((upperFace (lowFlip m).order b).succAbove l)
  /-- The other triangles. -/
  keep : ∀ m i, (lowFlip m).pair false ≠ i → (lowFlip m).pair true ≠ i → ∀ p l,
    W (Fin.succ m) i p l = W (Fin.castSucc m) i p l
  /-- The edges of a tetrahedron multiply. -/
  trans : ∀ m a b e, a < b → b < e → T m a e = T m a b * T m b e

variable {d} {W : Fin 10 → Fin 10 → Fin 3 → Fin 3 → G} {T : Fin 9 → Fin 4 → Fin 4 → G}
  {u ut : G} {a b : Block G ι} {g q qt : G}

/-- A triangle that no flip between two stages changes keeps its degrees. -/
theorem IsLetterDegree.keep_of (h : IsLetterDegree W T) (j k : Fin 10) (i : Fin 10) (hjk : j ≤ k)
    (hk : ∀ m : Fin 9, j ≤ m.castSucc → m.castSucc < k →
      (lowFlip m).pair false ≠ i ∧ (lowFlip m).pair true ≠ i) (p l : Fin 3) :
    W k i p l = W j i p l := by
  induction k using Fin.induction with
  | zero => rw [Fin.le_zero_iff.1 hjk]
  | succ m ih =>
    rcases hjk.eq_or_lt with rfl | hlt
    · rfl
    · have hm : j ≤ m.castSucc := Fin.le_castSucc_iff.2 hlt
      obtain ⟨h₁, h₂⟩ := hk m hm m.castSucc_lt_succ
      exact (h.keep m i h₁ h₂ p l).trans
        (ih hm fun m' h₃ h₄ => hk m' h₃ (h₄.trans m.castSucc_lt_succ))

/-- **The tetrahedra of the flips are those of the crossing.** -/
theorem IsLetterDegree.tetra_eq (h : IsLetterDegree W T) (hw : IsWindow d u ut a b g q qt)
    (h₀ : ∀ i p l, p < l → W 0 i p l = windowDegree d u ut a b g q qt i p l) :
    ∀ m p l, p < l → T m p l = (crossTetra d u ut a b g q qt m).deg p l := by
  have e0_01 : T 0 0 1 = b.leg :=
    (h.lower 0 false 0 1 (by decide)).symm.trans (
      (h₀ 6 0 1 (by decide)))
  have e0_02 : T 0 0 2 = a.leg :=
    (h.lower 0 true 0 2 (by decide)).symm.trans (
      (h₀ 4 0 2 (by decide)))
  have e0_03 : T 0 0 3 = b.leg :=
    (h.lower 0 false 0 2 (by decide)).symm.trans (
      (h₀ 6 0 2 (by decide)))
  have e0_12 : T 0 1 2 = b.gap :=
    (h.lower 0 true 1 2 (by decide)).symm.trans (
      (h₀ 4 1 2 (by decide)))
  have e0_13 : T 0 1 3 = 1 :=
    (h.lower 0 false 1 2 (by decide)).symm.trans (
      (h₀ 6 1 2 (by decide)))
  have e0_23 : T 0 2 3 = b.gap⁻¹ := by
    have := h.trans 0 0 2 3 (by decide) (by decide)
    rw [e0_02, e0_03] at this
    rw [eq_inv_mul_of_mul_eq this.symm, hw.middle_leg]
    group
  have e1_02 : T 1 0 2 = d a.lab :=
    (h.lower 1 false 0 1 (by decide)).symm.trans (
      (h.keep_of 0 1 3 (by decide) (by decide) 0 1).trans (
      (h₀ 3 0 1 (by decide))))
  have e1_03 : T 1 0 3 = a.top :=
    (h.lower 1 false 0 2 (by decide)).symm.trans (
      (h.keep_of 0 1 3 (by decide) (by decide) 0 2).trans (
      (h₀ 3 0 2 (by decide))))
  have e1_12 : T 1 1 2 = b.gap :=
    (h.lower 1 true 0 1 (by decide)).symm.trans (
      (h.keep_of 0 1 5 (by decide) (by decide) 0 1).trans (
      (h₀ 5 0 1 (by decide))))
  have e1_13 : T 1 1 3 = b.top :=
    (h.lower 1 true 0 2 (by decide)).symm.trans (
      (h.keep_of 0 1 5 (by decide) (by decide) 0 2).trans (
      (h₀ 5 0 2 (by decide))))
  have e1_23 : T 1 2 3 = a.behindTop :=
    (h.lower 1 false 1 2 (by decide)).symm.trans (
      (h.keep_of 0 1 3 (by decide) (by decide) 1 2).trans (
      (h₀ 3 1 2 (by decide))))
  have e1_01 : T 1 0 1 = crossGap d a b := by
    have := h.trans 1 0 1 2 (by decide) (by decide)
    rw [e1_12, e1_02] at this
    rw [eq_mul_inv_of_mul_eq this.symm, hw.crossGap_mul]
    group
  have e2_01 : T 2 0 1 = crossGap d a b :=
    (h.lower 2 true 0 1 (by decide)).symm.trans (
      (h.upper 1 true 0 1 (by decide)).trans (
      e1_01))
  have e2_02 : T 2 0 2 = a.gap :=
    (h.lower 2 false 0 1 (by decide)).symm.trans (
      (h.keep_of 0 2 1 (by decide) (by decide) 0 1).trans (
      (h₀ 1 0 1 (by decide))))
  have e2_03 : T 2 0 3 = a.top :=
    (h.lower 2 false 0 2 (by decide)).symm.trans (
      (h.keep_of 0 2 1 (by decide) (by decide) 0 2).trans (
      (h₀ 1 0 2 (by decide))))
  have e2_13 : T 2 1 3 = b.top :=
    (h.lower 2 true 1 2 (by decide)).symm.trans (
      (h.upper 1 true 1 2 (by decide)).trans (
      e1_13))
  have e2_23 : T 2 2 3 = ut :=
    (h.lower 2 false 1 2 (by decide)).symm.trans (
      (h.keep_of 0 2 1 (by decide) (by decide) 1 2).trans (
      (h₀ 1 1 2 (by decide))))
  have e2_12 : T 2 1 2 = (crossLeft d a b).gap := by
    have := h.trans 2 0 1 2 (by decide) (by decide)
    rw [e2_01, e2_02] at this
    exact eq_inv_mul_of_mul_eq this.symm
  have e3_01 : T 3 0 1 = q :=
    (h.lower 3 false 0 1 (by decide)).symm.trans (
      (h.keep_of 0 3 8 (by decide) (by decide) 0 1).trans (
      (h₀ 8 0 1 (by decide))))
  have e3_02 : T 3 0 2 = a.leg :=
    (h.lower 3 true 0 1 (by decide)).symm.trans (
      (h.keep_of 1 3 4 (by decide) (by decide) 0 1).trans (
      (h.upper 0 true 0 1 (by decide)).trans (
      e0_02)))
  have e3_03 : T 3 0 3 = b.leg :=
    (h.lower 3 false 0 2 (by decide)).symm.trans (
      (h.keep_of 0 3 8 (by decide) (by decide) 0 2).trans (
      (h₀ 8 0 2 (by decide))))
  have e3_13 : T 3 1 3 = g :=
    (h.lower 3 false 1 2 (by decide)).symm.trans (
      (h.keep_of 0 3 8 (by decide) (by decide) 1 2).trans (
      (h₀ 8 1 2 (by decide))))
  have e3_23 : T 3 2 3 = b.gap⁻¹ :=
    (h.lower 3 true 1 2 (by decide)).symm.trans (
      (h.keep_of 1 3 4 (by decide) (by decide) 1 2).trans (
      (h.upper 0 true 1 2 (by decide)).trans (
      e0_23)))
  have e3_12 : T 3 1 2 = crossNext a q := by
    have := h.trans 3 0 1 2 (by decide) (by decide)
    rw [e3_01, e3_02] at this
    exact eq_inv_mul_of_mul_eq this.symm
  have e4_01 : T 4 0 1 = crossGap d a b :=
    (h.lower 4 true 0 1 (by decide)).symm.trans (
      (h.keep_of 2 4 3 (by decide) (by decide) 0 1).trans (
      (h.upper 1 false 0 1 (by decide)).trans (
      e1_01)))
  have e4_02 : T 4 0 2 = d a.lab :=
    (h.lower 4 true 0 2 (by decide)).symm.trans (
      (h.keep_of 2 4 3 (by decide) (by decide) 0 2).trans (
      (h.upper 1 false 0 2 (by decide)).trans (
      e1_02)))
  have e4_12 : T 4 1 2 = b.gap :=
    (h.lower 4 false 0 1 (by decide)).symm.trans (
      (h.keep_of 1 4 6 (by decide) (by decide) 0 1).trans (
      (h.upper 0 false 0 1 (by decide)).trans (
      e0_12)))
  have e4_13 : T 4 1 3 = 1 :=
    (h.lower 4 false 0 2 (by decide)).symm.trans (
      (h.keep_of 1 4 6 (by decide) (by decide) 0 2).trans (
      (h.upper 0 false 0 2 (by decide)).trans (
      e0_13)))
  have e4_23 : T 4 2 3 = b.gap⁻¹ :=
    (h.lower 4 false 1 2 (by decide)).symm.trans (
      (h.keep_of 1 4 6 (by decide) (by decide) 1 2).trans (
      (h.upper 0 false 1 2 (by decide)).trans (
      e0_23)))
  have e4_03 : T 4 0 3 = crossGap d a b := by
    have := h.trans 4 0 1 3 (by decide) (by decide)
    rw [e4_01, e4_13] at this
    exact this.trans (mul_one _)
  have e5_01 : T 5 0 1 = crossNext a q :=
    (h.lower 5 false 0 1 (by decide)).symm.trans (
      (h.keep_of 4 5 4 (by decide) (by decide) 0 1).trans (
      (h.upper 3 true 0 1 (by decide)).trans (
      e3_12)))
  have e5_02 : T 5 0 2 = g :=
    (h.lower 5 false 0 2 (by decide)).symm.trans (
      (h.keep_of 4 5 4 (by decide) (by decide) 0 2).trans (
      (h.upper 3 true 0 2 (by decide)).trans (
      e3_13)))
  have e5_03 : T 5 0 3 = qt :=
    (h.lower 5 true 0 2 (by decide)).symm.trans (
      (h.keep_of 0 5 9 (by decide) (by decide) 0 2).trans (
      (h₀ 9 0 2 (by decide))))
  have e5_12 : T 5 1 2 = b.gap⁻¹ :=
    (h.lower 5 false 1 2 (by decide)).symm.trans (
      (h.keep_of 4 5 4 (by decide) (by decide) 1 2).trans (
      (h.upper 3 true 1 2 (by decide)).trans (
      e3_23)))
  have e5_23 : T 5 2 3 = b.behindTop :=
    (h.lower 5 true 1 2 (by decide)).symm.trans (
      (h.keep_of 0 5 9 (by decide) (by decide) 1 2).trans (
      (h₀ 9 1 2 (by decide))))
  have e5_13 : T 5 1 3 = b.gap⁻¹ * b.behindTop := by
    have := h.trans 5 0 1 3 (by decide) (by decide)
    rw [e5_01, e5_03] at this
    rw [eq_inv_mul_of_mul_eq this.symm, hw.right_top, hw.crossNext_mul]
    group
  have e6_01 : T 6 0 1 = d a.lab :=
    (h.lower 6 false 0 1 (by decide)).symm.trans (
      (h.keep_of 5 6 6 (by decide) (by decide) 0 1).trans (
      (h.upper 4 false 0 1 (by decide)).trans (
      e4_02)))
  have e6_02 : T 6 0 2 = crossGap d a b :=
    (h.lower 6 false 0 2 (by decide)).symm.trans (
      (h.keep_of 5 6 6 (by decide) (by decide) 0 2).trans (
      (h.upper 4 false 0 2 (by decide)).trans (
      e4_03)))
  have e6_12 : T 6 1 2 = b.gap⁻¹ :=
    (h.lower 6 false 1 2 (by decide)).symm.trans (
      (h.keep_of 5 6 6 (by decide) (by decide) 1 2).trans (
      (h.upper 4 false 1 2 (by decide)).trans (
      e4_23)))
  have e6_13 : T 6 1 3 = b.gap⁻¹ * b.behindTop :=
    (h.lower 6 true 0 2 (by decide)).symm.trans (
      (h.upper 5 false 0 2 (by decide)).trans (
      e5_13))
  have e6_23 : T 6 2 3 = b.behindTop :=
    (h.lower 6 true 1 2 (by decide)).symm.trans (
      (h.upper 5 false 1 2 (by decide)).trans (
      e5_23))
  have e6_03 : T 6 0 3 = (crossRight d a b).top := by
    have := h.trans 6 0 1 3 (by decide) (by decide)
    rw [e6_01, e6_13] at this
    exact this
  have e7_01 : T 7 0 1 = a.leg :=
    (h.lower 7 false 0 1 (by decide)).symm.trans (
      (h.keep_of 0 7 0 (by decide) (by decide) 0 1).trans (
      (h₀ 0 0 1 (by decide))))
  have e7_03 : T 7 0 3 = u :=
    (h.lower 7 false 0 2 (by decide)).symm.trans (
      (h.keep_of 0 7 0 (by decide) (by decide) 0 2).trans (
      (h₀ 0 0 2 (by decide))))
  have e7_12 : T 7 1 2 = crossGap d a b :=
    (h.lower 7 true 0 1 (by decide)).symm.trans (
      (h.keep_of 3 7 5 (by decide) (by decide) 0 1).trans (
      (h.upper 2 true 0 1 (by decide)).trans (
      e2_01)))
  have e7_13 : T 7 1 3 = a.gap :=
    (h.lower 7 false 1 2 (by decide)).symm.trans (
      (h.keep_of 0 7 0 (by decide) (by decide) 1 2).trans (
      (h₀ 0 1 2 (by decide))))
  have e7_23 : T 7 2 3 = (crossLeft d a b).gap :=
    (h.lower 7 true 1 2 (by decide)).symm.trans (
      (h.keep_of 3 7 5 (by decide) (by decide) 1 2).trans (
      (h.upper 2 true 1 2 (by decide)).trans (
      e2_12)))
  have e7_02 : T 7 0 2 = crossLeg d a b := by
    have := h.trans 7 0 1 2 (by decide) (by decide)
    rw [e7_01, e7_12] at this
    exact this.trans (mul_inv_cancel_left _ _)
  have e8_01 : T 8 0 1 = a.leg :=
    (h.lower 8 false 0 1 (by decide)).symm.trans (
      (h.upper 7 false 0 1 (by decide)).trans (
      e7_01))
  have e8_02 : T 8 0 2 = crossLeg d a b :=
    (h.lower 8 false 0 2 (by decide)).symm.trans (
      (h.upper 7 false 0 2 (by decide)).trans (
      e7_02))
  have e8_12 : T 8 1 2 = crossGap d a b :=
    (h.lower 8 false 1 2 (by decide)).symm.trans (
      (h.upper 7 false 1 2 (by decide)).trans (
      e7_12))
  have e8_13 : T 8 1 3 = crossGap d a b :=
    (h.lower 8 true 0 2 (by decide)).symm.trans (
      (h.keep_of 5 8 3 (by decide) (by decide) 0 2).trans (
      (h.upper 4 true 0 2 (by decide)).trans (
      e4_03)))
  have e8_23 : T 8 2 3 = 1 :=
    (h.lower 8 true 1 2 (by decide)).symm.trans (
      (h.keep_of 5 8 3 (by decide) (by decide) 1 2).trans (
      (h.upper 4 true 1 2 (by decide)).trans (
      e4_13)))
  have e8_03 : T 8 0 3 = crossLeg d a b := by
    have := h.trans 8 0 1 3 (by decide) (by decide)
    rw [e8_01, e8_13] at this
    exact this.trans (mul_inv_cancel_left _ _)
  intro m p l hpl
  fin_cases m <;> fin_cases p <;> fin_cases l <;>
    first | exact absurd hpl (by decide) | assumption

/-- **The triangles after the last flip are the window of the crossed slots.** -/
theorem IsLetterDegree.windowDegree_last (h : IsLetterDegree W T)
    (hw : IsWindow d u ut a b g q qt)
    (h₀ : ∀ i p l, p < l → W 0 i p l = windowDegree d u ut a b g q qt i p l) :
    ∀ i p l, p < l → W 9 i p l =
      windowDegree d u ut (crossLeft d a b) (crossRight d a b) (crossNext a q) q qt
        (turnPlace false i) p l := by
  have e := h.tetra_eq hw h₀
  intro i p l hpl
  fin_cases i <;> fin_cases p <;> fin_cases l <;> first | exact absurd hpl (by decide) | skip
  · exact (h.upper 8 false 0 1 (by decide)).trans (
        (e 8 0 2 (by decide)))
  · exact (h.upper 8 false 0 2 (by decide)).trans (
        (e 8 0 3 (by decide)))
  · exact (h.upper 8 false 1 2 (by decide)).trans (
        (e 8 2 3 (by decide)))
  · exact (h.keep_of 3 9 1 (by decide) (by decide) 0 1).trans (
        (h.upper 2 false 0 1 (by decide)).trans (
        (e 2 1 2 (by decide))))
  · exact (h.keep_of 3 9 1 (by decide) (by decide) 0 2).trans (
        (h.upper 2 false 0 2 (by decide)).trans (
        (e 2 1 3 (by decide))))
  · exact (h.keep_of 3 9 1 (by decide) (by decide) 1 2).trans (
        (h.upper 2 false 1 2 (by decide)).trans (
        (e 2 2 3 (by decide))))
  · exact (h.keep_of 0 9 2 (by decide) (by decide) 0 1).trans (
        (h₀ 2 0 1 (by decide)))
  · exact (h.keep_of 0 9 2 (by decide) (by decide) 0 2).trans (
        (h₀ 2 0 2 (by decide)))
  · exact (h.keep_of 0 9 2 (by decide) (by decide) 1 2).trans (
        (h₀ 2 1 2 (by decide)))
  · exact (h.upper 8 true 0 1 (by decide)).trans (
        (e 8 0 1 (by decide)))
  · exact (h.upper 8 true 0 2 (by decide)).trans (
        (e 8 0 3 (by decide)))
  · exact (h.upper 8 true 1 2 (by decide)).trans (
        (e 8 1 3 (by decide)))
  · exact (h.keep_of 7 9 4 (by decide) (by decide) 0 1).trans (
        (h.upper 6 true 0 1 (by decide)).trans (
        (e 6 0 2 (by decide))))
  · exact (h.keep_of 7 9 4 (by decide) (by decide) 0 2).trans (
        (h.upper 6 true 0 2 (by decide)).trans (
        (e 6 0 3 (by decide))))
  · exact (h.keep_of 7 9 4 (by decide) (by decide) 1 2).trans (
        (h.upper 6 true 1 2 (by decide)).trans (
        (e 6 2 3 (by decide))))
  · exact (h.keep_of 8 9 5 (by decide) (by decide) 0 1).trans (
        (h.upper 7 true 0 1 (by decide)).trans (
        (e 7 0 2 (by decide))))
  · exact (h.keep_of 8 9 5 (by decide) (by decide) 0 2).trans (
        (h.upper 7 true 0 2 (by decide)).trans (
        (e 7 0 3 (by decide))))
  · exact (h.keep_of 8 9 5 (by decide) (by decide) 1 2).trans (
        (h.upper 7 true 1 2 (by decide)).trans (
        (e 7 2 3 (by decide))))
  · exact (h.keep_of 7 9 6 (by decide) (by decide) 0 1).trans (
        (h.upper 6 false 0 1 (by decide)).trans (
        (e 6 0 1 (by decide))))
  · exact (h.keep_of 7 9 6 (by decide) (by decide) 0 2).trans (
        (h.upper 6 false 0 2 (by decide)).trans (
        (e 6 0 3 (by decide))))
  · exact (h.keep_of 7 9 6 (by decide) (by decide) 1 2).trans (
        (h.upper 6 false 1 2 (by decide)).trans (
        (e 6 1 3 (by decide))))
  · exact (h.keep_of 0 9 7 (by decide) (by decide) 0 1).trans (
        (h₀ 7 0 1 (by decide)))
  · exact (h.keep_of 0 9 7 (by decide) (by decide) 0 2).trans (
        (h₀ 7 0 2 (by decide)))
  · exact (h.keep_of 0 9 7 (by decide) (by decide) 1 2).trans (
        (h₀ 7 1 2 (by decide)))
  · exact (h.keep_of 4 9 8 (by decide) (by decide) 0 1).trans (
        (h.upper 3 false 0 1 (by decide)).trans (
        (e 3 0 1 (by decide))))
  · exact (h.keep_of 4 9 8 (by decide) (by decide) 0 2).trans (
        (h.upper 3 false 0 2 (by decide)).trans (
        (e 3 0 2 (by decide))))
  · exact (h.keep_of 4 9 8 (by decide) (by decide) 1 2).trans (
        (h.upper 3 false 1 2 (by decide)).trans (
        (e 3 1 2 (by decide))))
  · exact (h.keep_of 6 9 9 (by decide) (by decide) 0 1).trans (
        (h.upper 5 true 0 1 (by decide)).trans (
        (e 5 0 1 (by decide))))
  · exact (h.keep_of 6 9 9 (by decide) (by decide) 0 2).trans (
        (h.upper 5 true 0 2 (by decide)).trans (
        (e 5 0 3 (by decide))))
  · exact (h.keep_of 6 9 9 (by decide) (by decide) 1 2).trans (
        (h.upper 5 true 1 2 (by decide)).trans (
        (e 5 1 3 (by decide))))

end DefectTQFT.BookPage

end
