/-
A fold of a product surface is a product over its source.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.Basic
import Canon.Lemmas.BordismPresentation.Model.Shape
import Canon.Lemmas.Topology.CompactQuotient
import Mathlib.Tactic.Linarith

/-!
# Folds of products

Let the surface `S` be a product `[0, 1] × M`.  A fold of `S` is then made of the squares over
the points of `M`, in each of which the edge on the outgoing end is pinched to a point.  The cone
from the middle of the top edge opens such a square onto a square whose lower three edges are the
three quarters of the edge on the incoming end: so the fold is the product of the segment and the
cylinder over `M`, in a way which respects the source and the sides.

## Main definitions

* `BordismPresentation.Fold.coneWidth`, `BordismPresentation.Fold.coneHeight`: the coordinates of
  the cone.
-/

open scoped Manifold
open Set Function BordismB BordismB.TwoBordism
open Manifold (halfLineMk)
open BordismPresentation.Model (CellShape IsShapeOf)

noncomputable section

namespace BordismPresentation.Fold

/-- The abscissa of the point of the lower three edges of a square at the parameter `s`. -/
def coneEdgeWidth (s : ℝ) : ℝ := max 0 (min 1 (2 * s - 1 / 2))

/-- The height of the point of the lower three edges of a square at the parameter `s`. -/
def coneEdgeHeight (s : ℝ) : ℝ := max 0 (max (1 - 4 * s) (4 * s - 3))

/-- The abscissa of the cone over the lower three edges from the middle of the top edge. -/
def coneWidth (s t : ℝ) : ℝ := (1 - t) * coneEdgeWidth s + t / 2

/-- The height of the cone over the lower three edges from the middle of the top edge. -/
def coneHeight (s t : ℝ) : ℝ := (1 - t) * coneEdgeHeight s + t

/-- The three edges, in coordinates. -/
theorem coneEdge_cases (s : ℝ) :
    (s ≤ 1 / 4 ∧ coneEdgeWidth s = 0 ∧ coneEdgeHeight s = 1 - 4 * s) ∨
      (1 / 4 ≤ s ∧ s ≤ 3 / 4 ∧ coneEdgeWidth s = 2 * s - 1 / 2 ∧ coneEdgeHeight s = 0) ∨
      (3 / 4 ≤ s ∧ coneEdgeWidth s = 1 ∧ coneEdgeHeight s = 4 * s - 3) := by
  rcases le_total s (1 / 4) with a | a
  · refine Or.inl ⟨a, ?_, ?_⟩
    · exact max_eq_left ((min_le_right _ _).trans (by linarith))
    · rw [coneEdgeHeight, max_eq_left (by linarith : 4 * s - 3 ≤ 1 - 4 * s),
        max_eq_right (by linarith)]
  rcases le_total s (3 / 4) with b | b
  · refine Or.inr (Or.inl ⟨a, b, ?_, ?_⟩)
    · rw [coneEdgeWidth, min_eq_right (by linarith), max_eq_right (by linarith)]
    · exact max_eq_left (max_le (by linarith) (by linarith))
  · refine Or.inr (Or.inr ⟨b, ?_, ?_⟩)
    · rw [coneEdgeWidth, min_eq_left (by linarith), max_eq_right zero_le_one]
    · rw [coneEdgeHeight, max_eq_right (by linarith : 1 - 4 * s ≤ 4 * s - 3),
        max_eq_right (by linarith)]

/-- The cone maps the square into the square. -/
theorem cone_mem (s t : Icc (0 : ℝ) 1) :
    coneWidth s t ∈ Icc (0 : ℝ) 1 ∧ coneHeight s t ∈ Icc (0 : ℝ) 1 := by
  have hs := s.2
  have ht := t.2
  simp only [mem_Icc, coneWidth, coneHeight] at hs ht ⊢
  rcases coneEdge_cases (s : ℝ) with ⟨a, b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, b, c⟩ <;> rw [b, c] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- The distance of the apex, seen in the cone, is the parameter along the ray. -/
theorem one_sub_eq_max (s t : Icc (0 : ℝ) 1) :
    1 - (t : ℝ) = max (2 * |coneWidth s t - 1 / 2|) (1 - coneHeight s t) := by
  have hs := s.2
  have ht := t.2
  simp only [mem_Icc, coneWidth, coneHeight] at hs ht ⊢
  rcases coneEdge_cases (s : ℝ) with ⟨a, b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, b, c⟩ <;> rw [b, c]
  · rw [abs_of_nonpos (by nlinarith), max_eq_left (by nlinarith)]
    ring
  · have e : |(1 - (t : ℝ)) * (2 * s - 1 / 2) + t / 2 - 1 / 2| =
        (1 - t) * |2 * (s : ℝ) - 1| := by
      rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t), ← abs_mul,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)]
      congr 1
      ring
    rw [e, max_eq_right]
    · ring
    · have : |2 * (s : ℝ) - 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
  · rw [abs_of_nonneg (by nlinarith), max_eq_left (by nlinarith)]
    ring

/-- Two points of the cone agree only as they must: below the apex they are equal. -/
theorem cone_eq_iff {s t s' t' : Icc (0 : ℝ) 1} :
    coneWidth s t = coneWidth s' t' ∧ coneHeight s t = coneHeight s' t' ↔
      (s = s' ∨ (t : ℝ) = 1) ∧ t = t' := by
  constructor
  · rintro ⟨hw, hh⟩
    have htt : t = t' := Subtype.ext <| by
      have e := one_sub_eq_max s t
      rw [hw, hh, ← one_sub_eq_max s' t'] at e
      linarith
    subst htt
    refine ⟨?_, rfl⟩
    by_contra hne
    rw [not_or] at hne
    have hk : (1 : ℝ) - t ≠ 0 := sub_ne_zero.2 (Ne.symm hne.2)
    have ew : coneEdgeWidth s = coneEdgeWidth s' :=
      mul_left_cancel₀ hk (add_right_cancel hw)
    have eh : coneEdgeHeight s = coneEdgeHeight s' :=
      mul_left_cancel₀ hk (add_right_cancel hh)
    refine hne.1 (Subtype.ext ?_)
    rcases coneEdge_cases (s : ℝ) with ⟨a, b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, b, c⟩ <;>
      rcases coneEdge_cases (s' : ℝ) with ⟨p, q, r⟩ | ⟨p, p', q, r⟩ | ⟨p, q, r⟩ <;>
        rw [b, q] at ew <;> rw [c, r] at eh <;> linarith
  · rintro ⟨hs | ht, rfl⟩
    · rw [hs]; exact ⟨rfl, rfl⟩
    · simp [coneWidth, coneHeight, ht]

/-- Every point of the square lies on the cone. -/
theorem exists_cone_eq (X Y : Icc (0 : ℝ) 1) :
    ∃ s t : Icc (0 : ℝ) 1, coneWidth s t = X ∧ coneHeight s t = Y := by
  have hX : (0 : ℝ) ≤ X ∧ (X : ℝ) ≤ 1 := X.2
  have hY : (0 : ℝ) ≤ Y ∧ (Y : ℝ) ≤ 1 := Y.2
  set k := max (2 * |(X : ℝ) - 1 / 2|) (1 - (Y : ℝ)) with hk
  have hkX : 2 * |(X : ℝ) - 1 / 2| ≤ k := le_max_left _ _
  have hkY : 1 - (Y : ℝ) ≤ k := le_max_right _ _
  have hk1 : k ≤ 1 := max_le (by
    have := abs_le.2 ⟨(by linarith : -(1 / 2 : ℝ) ≤ X - 1 / 2),
      (by linarith : (X : ℝ) - 1 / 2 ≤ 1 / 2)⟩
    linarith) (by linarith)
  have hk0 : 0 ≤ k := le_trans (by linarith) hkY
  rcases hk0.eq_or_lt with h | hpos
  · refine ⟨left, right, ?_, ?_⟩
    · have h0 : |(X : ℝ) - 1 / 2| ≤ 0 := by linarith
      have := abs_nonpos_iff.1 h0
      simp only [coneWidth, sub_self, zero_mul, zero_add]
      linarith
    · simp only [coneHeight, sub_self, zero_mul, zero_add]
      linarith
  let t : Icc (0 : ℝ) 1 := ⟨1 - k, by linarith, by linarith⟩
  let bx := 1 / 2 + ((X : ℝ) - 1 / 2) / k
  let by' := 1 - (1 - (Y : ℝ)) / k
  have hbx : k * bx + (1 - k) / 2 = X := by simp only [bx]; field_simp; ring
  have hby : k * by' + (1 - k) = Y := by simp only [by']; field_simp; ring
  have hby0 : 0 ≤ by' := by
    have : (1 - (Y : ℝ)) / k ≤ 1 := (div_le_one hpos).2 hkY
    simp only [by']; linarith
  have hby1 : by' ≤ 1 := by
    have : 0 ≤ (1 - (Y : ℝ)) / k := div_nonneg (by linarith) hk0
    simp only [by']; linarith
  suffices ∃ s : Icc (0 : ℝ) 1, coneEdgeWidth s = bx ∧ coneEdgeHeight s = by' by
    obtain ⟨s, hw, hh⟩ := this
    exact ⟨s, t, by simp only [coneWidth, t, hw]; linarith,
      by simp only [coneHeight, t, hh]; linarith⟩
  rcases max_choice (2 * |(X : ℝ) - 1 / 2|) (1 - (Y : ℝ)) with e | e
  · rw [← hk] at e
    rcases le_total (X : ℝ) (1 / 2) with hx | hx
    · rw [abs_of_nonpos (by linarith)] at e
      have hb : bx = 0 := mul_left_cancel₀ hpos.ne' (by linarith)
      have hs : (1 - by') / 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rcases coneEdge_cases ((1 - by') / 4) with ⟨a, b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, b, c⟩
      · exact ⟨⟨_, hs⟩, b.trans hb.symm, c.trans (by ring)⟩
      · exact ⟨⟨_, hs⟩, b.trans (by rw [hb]; linarith), c.trans (by linarith)⟩
      · linarith
    · rw [abs_of_nonneg (by linarith)] at e
      have hb : bx = 1 := mul_left_cancel₀ hpos.ne' (by linarith)
      have hs : (3 + by') / 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rcases coneEdge_cases ((3 + by') / 4) with ⟨a, b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, b, c⟩
      · linarith
      · exact ⟨⟨_, hs⟩, b.trans (by rw [hb]; linarith), c.trans (by linarith)⟩
      · exact ⟨⟨_, hs⟩, b.trans hb.symm, c.trans (by ring)⟩
  · rw [← hk] at e
    have hb : by' = 0 := mul_left_cancel₀ hpos.ne' (by linarith)
    have hax := abs_le.1 (show |(X : ℝ) - 1 / 2| ≤ k / 2 by linarith)
    have hb0 : 0 ≤ bx := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ k * bx) hpos
    have hb1 : bx ≤ 1 := le_of_mul_le_mul_left (by linarith : k * bx ≤ k * 1) hpos
    have hs : bx / 2 + 1 / 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rcases coneEdge_cases (bx / 2 + 1 / 4) with ⟨a, b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, b, c⟩
    · exact ⟨⟨_, hs⟩, b.trans (by linarith), c.trans (by linarith)⟩
    · exact ⟨⟨_, hs⟩, b.trans (by ring), c.trans hb.symm⟩
    · exact ⟨⟨_, hs⟩, b.trans (by linarith), c.trans (by linarith)⟩

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N} {S' : BordismB N M}
  {r : S.carrier → S'.carrier} {W : TwoBordism (BordismB.cylinder M) (glue S S')}
  {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier}

end BordismPresentation.Fold
