/-
The frame in which a negative crossing is folded and passed.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.CrossBox
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.Profile

/-!
# Frames of folds

In scaled coordinates two standing graphs cross once, at the abscissa `5 / 2`.  Blended with the
identity far from it, their difference is turned into the cubic, a line, constants and bumps at
the folds; the moving graph is shifted as a whole over a band and by a bump.  The coefficients are
saturated, so that every parameter gives graphs in a bounded range.

## Main definitions

* `FloerLinks.Sweep.bentGap`, `FloerLinks.Sweep.movingGraph`: the graphs.
* `FloerLinks.Sweep.IsBendFrame`: the coordinates along the three runs.
* `FloerLinks.Sweep.IsBentFamily`: a family that has these graphs.
-/

noncomputable section

open Knot Set
open Diagram.PlaneDiagram (OnArc)
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

/-- The plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The identity up to `11`, bounded by `12`. -/
def saturate (t : ℝ) : ℝ :=
  t * (⟨11, 12, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) t

/-- One up to `6`, zero from `7` on. -/
def foldBlend : ContDiffBump (0 : ℝ) := ⟨6, 7, by norm_num, by norm_num⟩

/-- Up to `11` nothing is saturated. -/
theorem saturate_of_abs_le {t : ℝ} (ht : |t| ≤ 11) : saturate t = t := by
  rw [saturate, ContDiffBump.one_of_mem_closedBall _ (by simpa using ht), mul_one]

/-- The saturated value is bounded. -/
theorem abs_saturate_le (t : ℝ) : |saturate t| ≤ 12 := by
  rw [saturate, abs_mul]
  rcases le_total 12 |t| with h | h
  · rw [ContDiffBump.zero_of_le_dist _ (by simpa using h)]
    norm_num
  · rw [abs_of_nonneg (ContDiffBump.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg t) (ContDiffBump.le_one _)).trans h

/-- Saturation is smooth. -/
theorem contDiff_saturate : ContDiff ℝ ∞ saturate :=
  contDiff_id.mul (ContDiffBump.contDiff _)

/-- The combination of the difference at rest, the cubic, a line, a constant and two bumps. -/
def rawGap (d φ : ℝ → ℝ) (g : Fin 5 → ℝ) (x : ℝ) : ℝ :=
  (1 - g 0 - g 1) * d x + g 0 * (x ^ 3 - 3 * x) + g 1 * x + g 2 + g 3 * φ x + g 4 * φ (-x)

/-- The difference at rest, changed to the combination near the folds. -/
def bentGap (d φ : ℝ → ℝ) (g : Fin 5 → ℝ) (x : ℝ) : ℝ :=
  d x + foldBlend x * (rawGap d φ (saturate ∘ g) x - d x)

/-- The moving graph, shifted from the crossing at rest over the band and by the bump. -/
def movingGraph (ψ₀ ψ : ℝ → ℝ) (e : ℝ × ℝ) (y : ℝ) : ℝ :=
  5 / 2 + saturate e.1 * ψ₀ y + saturate e.2 * ψ y

/-- Near the folds the combination alone is seen. -/
theorem bentGap_of_abs_le (d φ : ℝ → ℝ) {g : Fin 5 → ℝ} (hg : ∀ i, |g i| ≤ 11) {x : ℝ}
    (hx : |x| ≤ 6) : bentGap d φ g x = rawGap d φ g x := by
  have hs : saturate ∘ g = g := funext fun i => saturate_of_abs_le (hg i)
  rw [bentGap, hs, foldBlend.one_of_mem_closedBall (by simpa [foldBlend] using hx)]
  ring

/-- Without coefficients nothing is bent. -/
theorem bentGap_zero (d φ : ℝ → ℝ) : bentGap d φ 0 = d := funext fun x => by
  simp [bentGap, rawGap, saturate]

/-- The coordinates of a frame: along the standing runs the abscissa `pos q`, along the moving one
the ordinate `pos 2`, the band `Y`, and the base and difference at rest in them. -/
structure IsBendFrame {n : ℕ} (I : Fin 3 → Fin n) (lo hi : Fin 3 → ℝ) (pos : Fin 3 → ℝ → ℝ)
    (β d ψ₀ : ℝ → ℝ) (Y s : ℝ) : Prop where
  /-- The runs are intervals. -/
  lt : ∀ q, lo q < hi q
  /-- The coordinates are smooth. -/
  smooth_pos : ∀ q, ContDiff ℝ ∞ (pos q)
  /-- The side is one of two. -/
  side : s = 1 ∨ s = -1
  /-- The abscissae rise. -/
  rise : ∀ q, q ≠ 2 → ∀ θ ∈ Icc (lo q) (hi q), 0 < deriv (pos q) θ
  /-- They cover the folds. -/
  cover : ∀ q, q ≠ 2 → pos q (lo q) < -7 ∧ 7 < pos q (hi q)
  /-- The ordinate falls when the moving run is above and rises when below. -/
  fall : ∀ θ ∈ Icc (lo 2) (hi 2), s * deriv (pos 2) θ < 0
  /-- It covers the band. -/
  cover_band : Icc (-Y) Y ⊆ uIcc (pos 2 (lo 2)) (pos 2 (hi 2))
  /-- The base is smooth. -/
  smooth_base : ContDiff ℝ ∞ β
  /-- The difference at rest is smooth. -/
  smooth_gap : ContDiff ℝ ∞ d
  /-- It is negative before the crossing. -/
  gap_neg : ∀ x < 5 / 2, d x < 0
  /-- It is positive after it. -/
  gap_pos : ∀ x, 5 / 2 < x → 0 < d x
  /-- It rises at the crossing. -/
  gap_rise : 0 < deriv d (5 / 2)
  /-- The band is smooth. -/
  smooth_band : ContDiff ℝ ∞ ψ₀
  /-- It is between zero and one. -/
  band_mem : ∀ y, ψ₀ y ∈ Icc (0 : ℝ) 1
  /-- It is one where the standing graphs are. -/
  band_one : ∀ y, |y| ≤ Y → ψ₀ y = 1
  /-- The standing graphs are in the band. -/
  bound : ∀ (φ : ℝ → ℝ), (∀ x, φ x ∈ Icc (0 : ℝ) 1) → ∀ g, ∀ x ∈ Icc (-8 : ℝ) 9,
    |β x| ≤ Y ∧ |β x + bentGap d φ g x| ≤ Y

/-- The family has the graphs bent by the bumps `φ` and `ψ` over the coordinates of the frame. -/
structure IsBentFamily {n : ℕ}
    (Q : (Fin 5 → ℝ) × ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (I : Fin 3 → Fin n) (lo hi : Fin 3 → ℝ) (pos : Fin 3 → ℝ → ℝ) (ctr : Plane) (R : ℝ)
    (T : Plane ≃L[ℝ] ℝ × ℝ) (o : Plane) (β d ψ₀ φ ψ : ℝ → ℝ) (s : ℝ) : Prop where
  /-- It is a family. -/
  family : Link.IsLinkFamily Q
  /-- It has the three graphs over a disc. -/
  box : IsCrossBox Q I lo hi ctr R T o β (fun v => bentGap d φ v.1)
    (fun v => movingGraph ψ₀ ψ v.2) s
  /-- The abscissae are those of the frame. -/
  abscissa : ∀ v q, q ≠ 2 → ∀ θ ∈ Icc (lo q) (hi q),
    (crossCoord T o (Q v (I q) θ)).1 = pos q θ
  /-- So is the ordinate of the moving run. -/
  ordinate : ∀ v, ∀ θ ∈ Icc (lo 2) (hi 2), (crossCoord T o (Q v (I 2) θ)).2 = pos 2 θ
  /-- The runs keep their heights. -/
  level : ∀ v w q, ∀ θ ∈ Icc (lo q) (hi q), Q v (I q) θ 2 = Q w (I q) θ 2

end FloerLinks.Sweep

end
