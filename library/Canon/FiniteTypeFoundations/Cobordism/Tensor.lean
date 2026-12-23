/-
The boundary-connected sum of cobordisms along their sides.
-/
import Canon.FiniteTypeFoundations.Cobordism.Basic

/-!
# Sums along the side

In the stretched first coordinate, which runs from `0` to `g + 1` over the square of `F_g`, the
surface `F_(g + h)` is the union of a copy of `F_g` over `[0, g + 1/2]` and a copy of `F_h` over
`[g + 1/2, g + h + 1]`, meeting in the segment over `g + 1/2`: the free strip at the right end
of `F_g` and the one at the left end of `F_h` are compressed, all handles are translated.  The
sum of cobordisms puts them side by side and glues the right face of the side of the first to
the left face of the side of the second, the seam running straight from the top to the bottom.

## Main definitions

* `FiniteTypeFoundations.sumLeft g h`, `sumRight g h`: the two summands of `F_(g + h)`.
* `FiniteTypeFoundations.Cobordism.IsTensor M N P`: `P` is the sum `M ⊗ N` along the side.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

/-- The stretched coordinate in `F_(g + h)` of the point with stretched coordinate `X` of its
left summand `F_g`: `X` itself up to `g + 11/24`, beyond that thirteen times compressed, so that
`g + 1` goes to `g + 1/2`. -/
def leftStretch (g : ℕ) (X : ℝ) : ℝ :=
  min X ((g : ℝ) + 11 / 24 + (X - g - 11 / 24) / 13)

/-- The stretched coordinate in `F_(g + h)` of the point with stretched coordinate `X` of its
right summand `F_h`: `g + X` from `13/24` on, before that thirteen times compressed, so that `0` goes
to `g + 1/2`. -/
def rightStretch (g : ℕ) (X : ℝ) : ℝ :=
  (g : ℝ) + max X (1 / 2 + X / 13)

/-- The first coordinate in `F_(g + h)` of the point with first coordinate `x` of `F_g`. -/
def leftCoord (g h : ℕ) (x : ℝ) : ℝ :=
  2 * leftStretch g (((g : ℝ) + 1) / 2 * (x + 1)) / ((g : ℝ) + h + 1) - 1

/-- The first coordinate in `F_(g + h)` of the point with first coordinate `x` of `F_h`. -/
def rightCoord (g h : ℕ) (x : ℝ) : ℝ :=
  2 * rightStretch g (((h : ℝ) + 1) / 2 * (x + 1)) / ((g : ℝ) + h + 1) - 1

theorem strictMono_leftStretch (g : ℕ) : StrictMono (leftStretch g) := fun _ _ h =>
  lt_min ((min_le_left _ _).trans_lt h) ((min_le_right _ _).trans_lt (by linarith))

theorem strictMono_rightStretch (g : ℕ) : StrictMono (rightStretch g) := fun a b h => by
  have h1 : a < max b (1 / 2 + b / 13) := h.trans_le (le_max_left _ _)
  have h2 : 1 / 2 + a / 13 < max b (1 / 2 + b / 13) :=
    (by linarith : 1 / 2 + a / 13 < 1 / 2 + b / 13).trans_le (le_max_right _ _)
  unfold rightStretch
  linarith [max_lt h1 h2]

theorem leftStretch_of_le {g : ℕ} {X : ℝ} (h : X ≤ g + 11 / 24) : leftStretch g X = X :=
  min_eq_left (by linarith)

theorem rightStretch_of_ge (g : ℕ) {X : ℝ} (h : 13 / 24 ≤ X) : rightStretch g X = g + X := by
  rw [rightStretch, max_eq_left (by linarith)]

theorem leftStretch_zero (g : ℕ) : leftStretch g 0 = 0 :=
  leftStretch_of_le (by positivity)

theorem leftStretch_end (g : ℕ) : leftStretch g (g + 1) = g + 1 / 2 := by
  rw [leftStretch, min_eq_right (by linarith)]
  ring

theorem rightStretch_zero (g : ℕ) : rightStretch g 0 = g + 1 / 2 := by
  norm_num [rightStretch]

theorem rightStretch_end (g h : ℕ) : rightStretch g (h + 1) = g + h + 1 := by
  rw [rightStretch_of_ge g (by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)])]
  ring

@[fun_prop]
theorem continuous_leftCoord (g h : ℕ) : Continuous (leftCoord g h) := by
  unfold leftCoord leftStretch; fun_prop

@[fun_prop]
theorem continuous_rightCoord (g h : ℕ) : Continuous (rightCoord g h) := by
  unfold rightCoord rightStretch; fun_prop

/-- The left summand lies in the square. -/
theorem abs_leftCoord_le {g h : ℕ} {x : ℝ} (hx : |x| ≤ 1) : |leftCoord g h x| ≤ 1 := by
  rw [abs_le] at hx
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have a := (strictMono_leftStretch g).monotone
    (show (0 : ℝ) ≤ ((g : ℝ) + 1) / 2 * (x + 1) by nlinarith)
  have b := (strictMono_leftStretch g).monotone
    (show ((g : ℝ) + 1) / 2 * (x + 1) ≤ g + 1 by nlinarith)
  rw [leftStretch_zero] at a
  rw [leftStretch_end] at b
  rw [leftCoord, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  constructor <;> linarith

/-- The right summand lies in the square. -/
theorem abs_rightCoord_le {g h : ℕ} {x : ℝ} (hx : |x| ≤ 1) : |rightCoord g h x| ≤ 1 := by
  rw [abs_le] at hx
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have a := (strictMono_rightStretch g).monotone
    (show (0 : ℝ) ≤ ((h : ℝ) + 1) / 2 * (x + 1) by nlinarith)
  have b := (strictMono_rightStretch g).monotone
    (show ((h : ℝ) + 1) / 2 * (x + 1) ≤ h + 1 by nlinarith)
  rw [rightStretch_zero] at a
  rw [rightStretch_end] at b
  rw [rightCoord, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  constructor <;> linarith

/-- A point within `1/12` of the core of a handle is within `1/3` of its centre. -/
theorem abs_handleCoord_le {g : ℕ} {i : Fin g} {q : Space}
    (h : coreDistSq g i q ≤ (1 / 12) ^ 2) : |handleCoord g i q| ≤ 1 / 3 := by
  have hs : (√(handleCoord g i q ^ 2 + q 2 ^ 2) - 1 / 4) ^ 2 ≤ (1 / 12) ^ 2 := by
    unfold coreDistSq at h
    linarith [sq_nonneg (q 1)]
  have := (abs_le.1 (abs_le_of_sq_le_sq hs (by norm_num))).2
  have hle : |handleCoord g i q| ≤ √(handleCoord g i q ^ 2 + q 2 ^ 2) :=
    (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (q 2)]))
  linarith

/-- The point of `F_(g + h)` over a point of its left summand, in three-space. -/
def leftPoint (g h : ℕ) (q : Space) : Space :=
  !₂[leftCoord g h (q 0), q 1, q 2]

/-- The point of `F_(g + h)` over a point of its right summand, in three-space. -/
def rightPoint (g h : ℕ) (q : Space) : Space :=
  !₂[rightCoord g h (q 0), q 1, q 2]

theorem handleCoord_leftPoint (g h : ℕ) (j : Fin (g + h)) (q : Space) :
    handleCoord (g + h) j (leftPoint g h q) =
      leftStretch g (((g : ℝ) + 1) / 2 * (q 0 + 1)) - ((j : ℕ) + 1) := by
  simp only [handleCoord, leftPoint, leftCoord, PiLp.toLp_apply, Matrix.cons_val_zero]
  push_cast
  field_simp
  ring

theorem handleCoord_rightPoint (g h : ℕ) (j : Fin (g + h)) (q : Space) :
    handleCoord (g + h) j (rightPoint g h q) =
      rightStretch g (((h : ℝ) + 1) / 2 * (q 0 + 1)) - ((j : ℕ) + 1) := by
  simp only [handleCoord, rightPoint, rightCoord, PiLp.toLp_apply, Matrix.cons_val_zero]
  push_cast
  field_simp
  ring

theorem coreDistSq_leftPoint {g h : ℕ} (i : Fin g) {q : Space}
    (hi : ((g : ℝ) + 1) / 2 * (q 0 + 1) ≤ g + 11 / 24) :
    coreDistSq (g + h) (i.castAdd h) (leftPoint g h q) = coreDistSq g i q := by
  have e1 : leftPoint g h q 1 = q 1 := rfl
  have e2 : leftPoint g h q 2 = q 2 := rfl
  rw [coreDistSq, coreDistSq, handleCoord_leftPoint, leftStretch_of_le hi, e1, e2]
  simp [handleCoord]

theorem coreDistSq_rightPoint {g h : ℕ} (i : Fin h) {q : Space}
    (hi : 13 / 24 ≤ ((h : ℝ) + 1) / 2 * (q 0 + 1)) :
    coreDistSq (g + h) (i.natAdd g) (rightPoint g h q) = coreDistSq h i q := by
  have e1 : rightPoint g h q 1 = q 1 := rfl
  have e2 : rightPoint g h q 2 = q 2 := rfl
  rw [coreDistSq, coreDistSq, handleCoord_rightPoint, rightStretch_of_ge g hi, e1, e2]
  simp only [handleCoord, Fin.val_natAdd]
  push_cast
  congr 1
  ring_nf

theorem leftPoint_mem {g : ℕ} (h : ℕ) {q : Space} (hq : q ∈ standardSurface g) :
    leftPoint g h q ∈ standardSurface (g + h) := by
  obtain ⟨hx, hy, hz, hq⟩ := hq
  refine ⟨abs_leftCoord_le hx, hy, hz, ?_⟩
  rcases hq with ⟨h0, hf⟩ | ⟨i, hi⟩
  · refine Or.inl ⟨h0, fun j => ?_⟩
    by_contra hc
    have hj := abs_le.1 (abs_handleCoord_le (not_le.1 hc).le)
    rw [handleCoord_leftPoint] at hj
    have hend := (strictMono_leftStretch g).monotone
      (show ((g : ℝ) + 1) / 2 * (q 0 + 1) ≤ g + 1 by
        nlinarith [(abs_le.1 hx).2, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
    rw [leftStretch_end] at hend
    rcases lt_or_ge (j : ℕ) g with hjg | hjg
    · have hcast : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast hjg
      have hle : ((g : ℝ) + 1) / 2 * (q 0 + 1) ≤ g + 11 / 24 := by
        by_contra hlt
        have := (strictMono_leftStretch g).monotone (not_le.1 hlt).le
        rw [leftStretch_of_le le_rfl] at this
        linarith
      rw [show j = (⟨j, hjg⟩ : Fin g).castAdd h from Fin.ext rfl, coreDistSq_leftPoint _ hle] at hc
      exact hc (hf _)
    · have hcast : (g : ℝ) ≤ (j : ℕ) := by exact_mod_cast hjg
      linarith
  · refine Or.inr ⟨i.castAdd h, ?_⟩
    have hd := (abs_le.1 (abs_handleCoord_le hi.le)).2
    have hcast : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
    rw [coreDistSq_leftPoint i (by unfold handleCoord at hd; linarith), hi]

theorem rightPoint_mem (g : ℕ) {h : ℕ} {q : Space} (hq : q ∈ standardSurface h) :
    rightPoint g h q ∈ standardSurface (g + h) := by
  obtain ⟨hx, hy, hz, hq⟩ := hq
  refine ⟨abs_rightCoord_le hx, hy, hz, ?_⟩
  rcases hq with ⟨h0, hf⟩ | ⟨i, hi⟩
  · refine Or.inl ⟨h0, fun j => ?_⟩
    by_contra hc
    have hj := abs_le.1 (abs_handleCoord_le (not_le.1 hc).le)
    rw [handleCoord_rightPoint] at hj
    have hend := (strictMono_rightStretch g).monotone
      (show (0 : ℝ) ≤ ((h : ℝ) + 1) / 2 * (q 0 + 1) by
        nlinarith [(abs_le.1 hx).1, (Nat.cast_nonneg h : (0 : ℝ) ≤ h)])
    rw [rightStretch_zero] at hend
    rcases lt_or_ge (j : ℕ) g with hjg | hjg
    · have hcast : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast hjg
      linarith
    · have hcast : (g : ℝ) ≤ (j : ℕ) := by exact_mod_cast hjg
      have hle : 13 / 24 ≤ ((h : ℝ) + 1) / 2 * (q 0 + 1) := by
        by_contra hlt
        have := (strictMono_rightStretch g).monotone (not_le.1 hlt).le
        rw [rightStretch_of_ge g le_rfl] at this
        linarith
      have hjh : (j : ℕ) - g < h := by omega
      rw [show j = (⟨(j : ℕ) - g, hjh⟩ : Fin h).natAdd g from Fin.ext (by simp; omega),
        coreDistSq_rightPoint _ hle] at hc
      exact hc (hf _)
  · refine Or.inr ⟨i.natAdd g, ?_⟩
    have hd := (abs_le.1 (abs_handleCoord_le hi.le)).1
    have hcast : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [coreDistSq_rightPoint i (by unfold handleCoord at hd; linarith), hi]

/-- The inclusion of `F_g` as the left summand of `F_(g + h) = F_g ♮ F_h`. -/
def sumLeft (g h : ℕ) : C(standardSurface g, standardSurface (g + h)) :=
  ⟨fun q => ⟨leftPoint g h q.1, leftPoint_mem h q.2⟩, by unfold leftPoint; fun_prop⟩

/-- The inclusion of `F_h` as the right summand of `F_(g + h) = F_g ♮ F_h`. -/
def sumRight (g h : ℕ) : C(standardSurface h, standardSurface (g + h)) :=
  ⟨fun q => ⟨rightPoint g h q.1, rightPoint_mem g q.2⟩, by unfold rightPoint; fun_prop⟩

/-- The right face `{1} × [-1, 1]²` of the side. -/
def rightFace (y z : Icc (-1 : ℝ) 1) : sideFaces :=
  ⟨!₂[1, y, z], by simp [abs_le.2 ⟨y.2.1, y.2.2⟩], abs_le.2 ⟨z.2.1, z.2.2⟩⟩

/-- The left face `{-1} × [-1, 1]²` of the side. -/
def leftFace (y z : Icc (-1 : ℝ) 1) : sideFaces :=
  ⟨!₂[-1, y, z], by simp [abs_le.2 ⟨y.2.1, y.2.2⟩], abs_le.2 ⟨z.2.1, z.2.2⟩⟩

/-- The first coordinate at height `z` in the side of a sum of a point with first coordinate `x`
of the side of the left summand: it is interpolated linearly between the top and the bottom. -/
def sideLeftCoord (g f h k : ℕ) (x z : ℝ) : ℝ :=
  (1 + z) / 2 * leftCoord g h x + (1 - z) / 2 * leftCoord f k x

/-- The first coordinate at height `z` in the side of a sum of a point with first coordinate `x`
of the side of the right summand. -/
def sideRightCoord (g f h k : ℕ) (x z : ℝ) : ℝ :=
  (1 + z) / 2 * rightCoord g h x + (1 - z) / 2 * rightCoord f k x

namespace Cobordism

/-- `P` is the **tensor product** `M ⊗ N`, the boundary-connected sum along the side of `M`,
from `F_g` to `F_f`, and `N`, from `F_h` to `F_k`, with `M` on the left: copies of `M` and `N`
cover `P` and meet exactly in the right face of the side of `M`, identified with the left face of
the side of `N` by translation.  The top of `P` is `F_g ♮ F_h = F_(g + h)` made of the tops of `M`
and `N`, its bottom is made likewise of their bottoms, and its side of their sides, each moved
along the first axis so as to join the summands of the top to those of the bottom linearly in
the height.

See more: chm-functorial-lmo-invariant p.9
Convention: a relation; juxtaposition in the increasing direction of the first axis, in which F_(g+h) is F_g ♮ F_h by translating the handles; the orientation of P is the one fixed by its own parametrisation. -/
def IsTensor {g f h k : ℕ} (M : Cobordism g f) (N : Cobordism h k)
    (P : Cobordism (g + h) (f + k)) : Prop :=
  ∃ (i : C(M.carrier, P.carrier)) (j : C(N.carrier, P.carrier)),
    IsEmbedding i ∧ IsEmbedding j ∧ range i ∪ range j = univ ∧
    (∀ a b, i a = j b ↔ ∃ y z, a = M.side (rightFace y z) ∧ b = N.side (leftFace y z)) ∧
    (∀ x, P.top (sumLeft g h x) = i (M.top x)) ∧
    (∀ x, P.top (sumRight g h x) = j (N.top x)) ∧
    (∀ x, P.bottom (sumLeft f k x) = i (M.bottom x)) ∧
    (∀ x, P.bottom (sumRight f k x) = j (N.bottom x)) ∧
    (∀ p q : sideFaces, (p : Space) 0 = sideLeftCoord g f h k ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 → P.side p = i (M.side q)) ∧
    ∀ p q : sideFaces, (p : Space) 0 = sideRightCoord g f h k ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 → P.side p = j (N.side q)

end Cobordism

end FiniteTypeFoundations

end
