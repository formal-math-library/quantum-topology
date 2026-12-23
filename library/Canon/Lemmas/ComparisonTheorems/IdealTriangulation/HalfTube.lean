/-
The half of the tube around an edge on one side of a tetrahedron.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.EdgeTube

/-!
# Half of the tube around an edge

The tube around an edge without the tetrahedron of its flag is half a disc times an interval: the
two sides of that tetrahedron make up the diameter `y = 0`, on which `x` runs from `- 1 / 12` to
`1 / 12`, and the other tetrahedra are laid out over it.  The map is linear in each of them, but for
the absolute value of `x`.

## Main definitions and results

* `ComparisonTheorems.IdealTriangulation.halfTubePoint`: the points over the diameter.
* `ComparisonTheorems.IdealTriangulation.continuous_halfTubePoint`,
  `ComparisonTheorems.IdealTriangulation.halfTubePoint_injective`.
* `ComparisonTheorems.IdealTriangulation.halfTubePoint_side`: the points of the diameter.

This file is a lemma library.
-/

open Equiv TuraevViro Topology

noncomputable section

namespace ComparisonTheorems.IdealTriangulation

/-- Half a disc times an interval. -/
def HalfTube : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ 0 ≤ p.2.2 ∧ |p.2.1| + p.2.2 ≤ 1 / 12}

/-- Ratio, distance and place of a point over the diameter. -/
def halfPlace (N : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, |p.2.1| + p.2.2, |p.2.1| + p.2.2 + (N - 1) * ((|p.2.1| + p.2.2 - p.2.1) / 2))

/-- The place is one of the tube. -/
theorem halfPlace_mem {N : ℕ} (hN : N ≠ 0) {p : ℝ × ℝ × ℝ} (hp : p ∈ HalfTube) :
    halfPlace N p ∈ Tube N := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  have a0 := abs_nonneg p.2.1
  have a1 := le_abs_self p.2.1
  have a2 := neg_abs_le p.2.1
  refine ⟨h1, ⟨add_nonneg a0 h2, h3⟩, ?_, ?_⟩
  · exact add_nonneg (add_nonneg a0 h2) (mul_nonneg (by linarith) (by linarith))
  · simp only [halfPlace]
    nlinarith

variable {Tet Face : Type} {side : Face × Bool ≃ Tet × Fin 4} {perm : Face → Perm (Fin 4)}
  (hperm : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2) (φ : Tet × Perm (Fin 4))
  [Finite Tet]

/-- The point of the glued space over the diameter made up of two sides of the first tetrahedron
at an edge. -/
def halfTubePoint (p : HalfTube) : GluedSpace side perm fun _ _ => True :=
  tubePoint hperm φ ⟨halfPlace _ p.1, halfPlace_mem (sectors_ne_zero hperm φ) p.2⟩

/-- The points over the diameter depend continuously on their coordinates. -/
theorem continuous_halfTubePoint : Continuous (halfTubePoint hperm φ) := by
  refine (continuous_tubePoint hperm φ).comp (Continuous.subtype_mk ?_ _)
  unfold halfPlace
  fun_prop

/-- Different coordinates give different points. -/
theorem halfTubePoint_injective (hN : sectors hperm φ ≠ 1)
    (hrev : ∀ j : ℤ, (turn hperm ^ j) φ ≠ reorder Tet (swap 0 1) φ) :
    Function.Injective (halfTubePoint hperm φ) := by
  intro p q h
  have hN0 := sectors_ne_zero hperm φ
  have hN' : (2 : ℝ) ≤ sectors hperm φ := by exact_mod_cast show 2 ≤ sectors hperm φ by omega
  have zero : ∀ p : HalfTube, (halfPlace (sectors hperm φ) p.1).2.2 = 0 →
      (halfPlace (sectors hperm φ) p.1).2.1 = 0 := by
    intro p h
    have a0 := abs_nonneg p.1.2.1
    have a1 := le_abs_self p.1.2.1
    have hp := p.2.2.1
    have : 0 ≤ ((sectors hperm φ : ℝ) - 1) * ((|p.1.2.1| + p.1.2.2 - p.1.2.1) / 2) :=
      mul_nonneg (by linarith) (by linarith)
    simp only [halfPlace] at h ⊢
    linarith
  have key : ∀ p : HalfTube, halfPlace (sectors hperm φ) p.1 =
      halfPlace (sectors hperm φ) q.1 → p = q := by
    intro p h
    have e1 : p.1.1 = q.1.1 := congrArg (fun e => e.1) h
    have e2 : |p.1.2.1| + p.1.2.2 = |q.1.2.1| + q.1.2.2 := congrArg (fun e => e.2.1) h
    have e3 := congrArg (fun e => e.2.2) h
    simp only [halfPlace, e2] at e3
    have e4 : p.1.2.1 = q.1.2.1 := by
      have : ((sectors hperm φ : ℝ) - 1) ≠ 0 := by linarith
      have := mul_left_cancel₀ this (add_left_cancel e3)
      linarith
    exact Subtype.ext (Prod.ext e1 (Prod.ext e4 (by rw [e4] at e2; linarith)))
  obtain h | ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := eq_or_of_tubePoint_eq hperm φ hrev h
  · exact key p (congrArg Subtype.val h)
  · have h5 := zero p h3
    refine key p (Prod.ext h1 (Prod.ext h2 (h3.trans ?_)))
    rw [h4, h5, mul_zero]
  · have h5 := h2.trans (zero q h3)
    refine key p (Prod.ext h1 (Prod.ext h2 (Eq.trans ?_ h3.symm)))
    rw [h4, h5, mul_zero]

/-- If there is more than one sector, different points near the edge in one tetrahedron are not
glued. -/
theorem eq_of_edgePoint_zero_eq (hN : sectors hperm φ ≠ 1)
    (hrev : ∀ j : ℤ, (turn hperm ^ j) φ ≠ reorder Tet (swap 0 1) φ) {v w : Piece}
    (hv : v.1 2 + v.1 3 ≤ 1 / 12) (hw : w.1 2 + w.1 3 ≤ 1 / 12)
    (h : edgePoint hperm φ 0 v = edgePoint hperm φ 0 w) : v = w := by
  have hN0 := sectors_ne_zero hperm φ
  have hN' : (2 : ℝ) ≤ sectors hperm φ := by exact_mod_cast show 2 ≤ sectors hperm φ by omega
  obtain h | ⟨j, hj, -⟩ := position_eq_or hperm φ hv hw h
  swap
  · exact absurd hj (hrev j)
  have h1 : planar _ _ _ _ = planar _ _ _ _ := congrArg (fun e => e.1) h
  have h2 := add_eq_of_planar_eq (add_nonneg' v) (add_nonneg' w) h1
  have v2 := (mem_piece.1 v.2).1 2
  have v3 := (mem_piece.1 v.2).1 3
  have w2 := (mem_piece.1 w.2).1 2
  have w3 := (mem_piece.1 w.2).1 3
  have h3 : v.1 3 = w.1 3 := by
    rcases (add_nonneg' v).eq_or_lt with h0 | h0
    · linarith
    obtain ⟨m, hm⟩ := exists_eq_of_planar_eq hN0 h0 (add_nonneg' w) h1
    have hm' : v.1 3 = w.1 3 + m * (sectors hperm φ * (v.1 2 + v.1 3)) := by
      field_simp at hm
      push_cast at hm
      linarith
    have hP : 2 * (v.1 2 + v.1 3) ≤ sectors hperm φ * (v.1 2 + v.1 3) :=
      mul_le_mul_of_nonneg_right hN' h0.le
    have u1 : (m : ℝ) < 1 := by
      by_contra! hlt
      have := mul_le_mul_of_nonneg_right hlt (by linarith : 0 ≤ sectors hperm φ * (v.1 2 + v.1 3))
      linarith
    have u2 : -1 < (m : ℝ) := by
      by_contra! hlt
      have := mul_le_mul_of_nonneg_right hlt (by linarith : 0 ≤ sectors hperm φ * (v.1 2 + v.1 3))
      linarith
    have u1 : m < 1 := by exact_mod_cast u1
    have u2 : -1 < m := by exact_mod_cast u2
    obtain rfl : m = 0 := by omega
    simpa using hm'
  exact piece_eq_of_coord_eq (congrArg (fun e => e.2.1) h) (congrArg (fun e => e.2.2) h)
    (by linarith) h3

/-- A point over the diameter lies in a sector after the first. -/
theorem exists_halfTubePoint_eq (hN : sectors hperm φ ≠ 1) (p : HalfTube) :
    ∃ (k : ℤ) (w : Piece), 0 < k ∧ k < sectors hperm φ ∧ w.1 2 + w.1 3 ≤ 1 / 12 ∧
      halfTubePoint hperm φ p = edgePoint hperm φ k w := by
  have hN0 := sectors_ne_zero hperm φ
  have hN' : (1 : ℝ) ≤ sectors hperm φ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN0
  set q : Tube (sectors hperm φ) := ⟨halfPlace _ p.1, halfPlace_mem hN0 p.2⟩ with hq
  have h1 : q.1.2.1 ≤ q.1.2.2 := by
    have a1 := le_abs_self p.1.2.1
    have a2 := p.2.2.1
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) (by linarith))
  suffices h : ∃ k : ℤ, 0 < k ∧ k < sectors hperm φ ∧ k * q.1.2.1 ≤ q.1.2.2 ∧
      q.1.2.2 ≤ (k + 1) * q.1.2.1 by
    obtain ⟨k, h2, h3, h4, h5⟩ := h
    have e : (k + 1) * q.1.2.1 - q.1.2.2 + (q.1.2.2 - k * q.1.2.1) = q.1.2.1 := by ring
    exact ⟨k, _, h2, h3, e.trans_le q.2.2.1.2, tubePoint_eq hperm φ q k h4 h5⟩
  obtain ⟨j, hj, h2, h3⟩ := exists_sector q
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · refine ⟨1, one_pos, by omega, by simpa using h1, h3.trans ?_⟩
    push_cast
    nlinarith [q.2.2.1.1]
  · exact ⟨j, by exact_mod_cast hj', by omega, h2, h3⟩

/-- The points of the diameter lie on the two sides of the first tetrahedron. -/
theorem halfTubePoint_side {p : HalfTube} (hp : p.1.2.2 = 0) {w : Piece}
    (h0 : w.1 0 = 2 / 3 - p.1.1 * (1 / 3 + (w.1 2 + w.1 3)))
    (h : w.1 2 = 0 ∧ p.1.2.1 = w.1 3 ∨ w.1 3 = 0 ∧ p.1.2.1 = -w.1 2) :
    halfTubePoint hperm φ p = edgePoint hperm φ 0 w := by
  have hs := add_eq_one w
  have w2 := (mem_piece.1 w.2).1 2
  have w3 := (mem_piece.1 w.2).1 3
  have hp' := p.2.2.2
  rcases h with ⟨h, hx⟩ | ⟨h, hx⟩
  · have e : (halfPlace (sectors hperm φ) p.1) = (p.1.1, w.1 3, w.1 3) := by
      simp [halfPlace, hp, hx, abs_of_nonneg w3]
    rw [halfTubePoint, tubePoint_eq hperm φ _ 0 (by simp [e, w3]) (by simp [e])]
    congr 1
    refine piece_eq_of_coord_eq ?_ ?_ ?_ ?_ <;> simp [sectorPoint, tubeCoord, e, h]
    · rw [h0, h]; ring
    · rw [h] at h0; linarith
  · have e : (halfPlace (sectors hperm φ) p.1) =
        (p.1.1, w.1 2, sectors hperm φ * w.1 2) := by
      simp only [halfPlace, hp, hx, abs_neg, abs_of_nonneg w2, add_zero, Prod.mk.injEq, true_and]
      ring
    have hm : (p.1.1, w.1 2, (0 : ℝ)) ∈ Tube (sectors hperm φ) := by
      refine ⟨p.2.1, ⟨w2, ?_⟩, le_rfl, by positivity⟩
      rwa [hp, hx, abs_neg, abs_of_nonneg w2, add_zero] at hp'
    rw [halfTubePoint, ← tubePoint_last hperm φ (p := ⟨_, hm⟩) (by simp [e]) (by simp [e]) rfl
      (by simp [e]), tubePoint_eq hperm φ _ 0 (by simp) (by simpa using w2)]
    congr 1
    refine piece_eq_of_coord_eq ?_ ?_ ?_ ?_ <;> simp [sectorPoint, tubeCoord, h]
    · rw [h0, h]; ring
    · rw [h] at h0; linarith

end ComparisonTheorems.IdealTriangulation
