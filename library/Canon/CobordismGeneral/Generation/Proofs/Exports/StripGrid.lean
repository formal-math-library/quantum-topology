import Canon.CobordismGeneral.Generation.Proofs.Exports.PlanarModel

/-!
# Intervals of strips for planar models

A sequence of intervals in each direction of the plane of times gives intervals on every index:
in the lower directions far out, in the last one next to zero.  In the first direction of the plane
they move between two sequences with a parameter in `[-1, 1]`.  A bounded function on the plane
gives a planar model on any intervals, far out in the lower directions and near zero in the last
one, as soon as it avoids the window of the last time on the strips across the first direction, so
do its critical values along the first on those across the second, and it vanishes at its critical
points.

## Main definitions

* `CobordismGeneral.Generation.Strips`: sequences of intervals; `farStrips`, `lastStrips`, the
  far ones and those of the last time.
* `CobordismGeneral.Generation.stripGrid A A' Bs σ`: the intervals.

## Main results

* `CobordismGeneral.Generation.isPlanarModel_of_far`: the criterion.
-/

open Set Canon Canon.Bordism CobordismLow

noncomputable section

namespace CobordismGeneral.Generation

/-- A monotone sequence of nondegenerate intervals. -/
structure Strips where
  /-- The left ends. -/
  lo : ℕ → ℝ
  /-- The right ends. -/
  hi : ℕ → ℝ
  /-- The intervals are nondegenerate. -/
  lo_lt_hi : ∀ y, lo y < hi y
  /-- The left ends increase. -/
  monotone_lo : Monotone lo
  /-- The right ends increase. -/
  monotone_hi : Monotone hi

namespace Strips

/-- Two intervals: the first at the vertex zero, the second at all later ones. -/
def two (a b a' b' : ℝ) (h : a < b) (h' : a' < b') (ha : a ≤ a') (hb : b ≤ b') : Strips where
  lo y := if y = 0 then a else a'
  hi y := if y = 0 then b else b'
  lo_lt_hi y := by split_ifs <;> assumption
  monotone_lo := monotone_nat_of_le_succ fun y ↦ by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    split_ifs <;> simp [ha]
  monotone_hi := monotone_nat_of_le_succ fun y ↦ by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    split_ifs <;> simp [hb]

end Strips

/-- The intervals of the lower directions. -/
def farStrips : Strips :=
  .two (-21) (-20) 20 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The intervals of the last time. -/
def lastStrips : Strips :=
  .two (-(1 / 10000)) (-(1 / 20000)) (1 / 20000) (1 / 10000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The intervals of the directions, given those of the plane. -/
def directionStrips (j : ℕ) (A Bs : Strips) (r : Fin (j + 3)) : Strips :=
  if (r : ℕ) < j then farStrips else if (r : ℕ) = j then A else if (r : ℕ) = j + 1 then Bs
    else lastStrips

/-- The intervals of strips, moving in the first direction of the plane between two sequences. -/
def stripGrid {P : Type} [TopologicalSpace P] {j : ℕ} (k : Fin (j + 3) → ℕ) (A A' Bs : Strips)
    (σ : C(P, ℝ)) (hσ : ∀ p, |σ p| ≤ 1) : MovingGrid P k where
  lo r y := ⟨fun p ↦ (1 - σ p) / 2 * (directionStrips j A Bs r).lo y +
    (1 + σ p) / 2 * (directionStrips j A' Bs r).lo y, by fun_prop⟩
  hi r y := ⟨fun p ↦ (1 - σ p) / 2 * (directionStrips j A Bs r).hi y +
    (1 + σ p) / 2 * (directionStrips j A' Bs r).hi y, by fun_prop⟩
  lo_lt_hi r y p := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hσ p)
    have e := (directionStrips j A Bs r).lo_lt_hi y
    have e' := (directionStrips j A' Bs r).lo_lt_hi y
    rcases h₂.lt_or_eq with h | h
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left e (by linarith))
        (mul_le_mul_of_nonneg_left e'.le (by linarith))
    · simp only [ContinuousMap.coe_mk, h]
      linarith
  monotone_lo r p _ _ h := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hσ p)
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((directionStrips j A Bs r).monotone_lo h) (by linarith))
      (mul_le_mul_of_nonneg_left ((directionStrips j A' Bs r).monotone_lo h) (by linarith))
  monotone_hi r p _ _ h := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hσ p)
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((directionStrips j A Bs r).monotone_hi h) (by linarith))
      (mul_le_mul_of_nonneg_left ((directionStrips j A' Bs r).monotone_hi h) (by linarith))

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 3) → ℕ} {A A' Bs : Strips}
  {σ : C(P, ℝ)} {hσ : ∀ p, |σ p| ≤ 1}

/-- The intervals of a lower direction. -/
theorem directionStrips_of_lt {r : Fin (j + 3)} (h : (r : ℕ) < j) :
    directionStrips j A Bs r = farStrips :=
  if_pos h

/-- The intervals of the first direction of the plane. -/
@[simp]
theorem directionStrips_planeDir_zero : directionStrips j A Bs (planeDir j 0).castSucc = A := by
  simp [directionStrips]

/-- The intervals of the second direction of the plane. -/
@[simp]
theorem directionStrips_planeDir_one : directionStrips j A Bs (planeDir j 1).castSucc = Bs := by
  simp [directionStrips]

/-- The intervals of the last direction. -/
@[simp]
theorem directionStrips_last : directionStrips j A Bs (Fin.last (j + 2)) = lastStrips := by
  simp [directionStrips, show ¬ j + 2 < j by omega]

/-- Outside the first direction of the plane the intervals do not move. -/
theorem stripGrid_eq_of_ne {r : Fin (j + 3)} (h : (r : ℕ) ≠ j) (y : Fin (k r + 1)) (p : P) :
    (stripGrid k A A' Bs σ hσ).lo r y p = (directionStrips j A Bs r).lo y ∧
      (stripGrid k A A' Bs σ hσ).hi r y p = (directionStrips j A Bs r).hi y := by
  have e : directionStrips j A' Bs r = directionStrips j A Bs r := by simp [directionStrips, h]
  simp only [stripGrid, ContinuousMap.coe_mk, e]
  constructor <;> ring

/-- The intervals of the lower directions are far out. -/
theorem stripGrid_far {i : Fin (j + 2)} (hi : (i : ℕ) < j) (y : Fin (k i.castSucc + 1)) (p : P) :
    (stripGrid k A A' Bs σ hσ).hi i.castSucc y p ≤ -20 ∨
      20 ≤ (stripGrid k A A' Bs σ hσ).lo i.castSucc y p := by
  obtain ⟨e, e'⟩ := stripGrid_eq_of_ne (A := A) (A' := A') (Bs := Bs) (σ := σ) (hσ := hσ)
    (show ((i.castSucc : Fin (j + 3)) : ℕ) ≠ j by simp; omega) y p
  rw [e, e', directionStrips_of_lt (by simpa using hi)]
  simp only [farStrips, Strips.two]
  split_ifs <;> norm_num

/-- The intervals of the last time lie next to zero. -/
theorem stripGrid_last (y : Fin (k (Fin.last (j + 2)) + 1)) (p : P) :
    (stripGrid k A A' Bs σ hσ).lo (Fin.last (j + 2)) y p = lastStrips.lo y ∧
      (stripGrid k A A' Bs σ hσ).hi (Fin.last (j + 2)) y p = lastStrips.hi y := by
  simpa using stripGrid_eq_of_ne (A := A) (A' := A') (Bs := Bs) (σ := σ) (hσ := hσ)
    (show ((Fin.last (j + 2) : Fin (j + 3)) : ℕ) ≠ j by simp) y p

/-- **The criterion.** On intervals far out in the lower directions and near zero in the last, a
bounded function which avoids the window of the last time on the strips across the first direction
and at its critical values along the first on those across the second, and vanishes at its critical
points, gives a planar model. -/
theorem isPlanarModel_of_far {D : MovingGrid P k} {q : Coord 2 × P → ℝ}
    (hq : IsSmoothAlongFibres q univ) {B : C(P, FramingSpace (c + 2) (j + 3))} (hc : c ≤ j + 1)
    (hfar : ∀ i : Fin (j + 2), (i : ℕ) < j → ∀ y p,
      D.hi i.castSucc y p ≤ -20 ∨ 20 ≤ D.lo i.castSucc y p)
    (hwindow : ∀ p, -1 ≤ D.lo (Fin.last (j + 2)) 0 p)
    (hzero : ∀ y p, (0 : ℝ) ∉ Icc (D.lo (Fin.last (j + 2)) y p) (D.hi (Fin.last (j + 2)) y p))
    (hbound : ∀ p, ∀ z ∈ planeSpan D p, q (z, p) ≤ 399)
    (hfirst : ∀ y p, ∀ z ∈ planeSpan D p,
      z 0 ∈ Icc (D.lo (planeDir j 0).castSucc y p) (D.hi (planeDir j 0).castSucc y p) →
      q (z, p) ∉ lastSpan D p)
    (hsecond : ∀ y p, ∀ z ∈ planeSpan D p,
      z 1 ∈ Icc (D.lo (planeDir j 1).castSucc y p) (D.hi (planeDir j 1).castSucc y p) →
      fibreDeriv q (z, p) (Pi.single 0 1) = 0 → q (z, p) ∉ lastSpan D p)
    (hcrit : ∀ p, ∀ z ∈ planeSpan D p, fibreDeriv q (z, p) = 0 → q (z, p) = 0) :
    IsPlanarModel D q B where
  smooth := hq
  le := hc
  untimed i hi y p h := by
    rcases hfar i (by omega) y p with e | e <;> linarith [h.1, h.2]
  timed i hi _ y p z hz x hx := by
    have hx2 : 400 ≤ x ^ 2 := by
      rcases hfar i (by omega) y p with e | e <;> nlinarith [hx.1, hx.2]
    linarith [hbound p z hz, hwindow p]
  first_plane := hfirst
  second_plane := hsecond
  critical y p z hz hd h := hzero y p (by rwa [hcrit p z hz hd] at h)

end CobordismGeneral.Generation
