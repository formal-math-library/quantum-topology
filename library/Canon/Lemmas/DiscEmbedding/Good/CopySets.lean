/-
The pieces of the static construction of null caps in coordinates, and when two of them meet.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Basic

/-!
# Copies, holes and dual tori in coordinates

In the coordinates `(z, w)` of a torus of a stage the curve of half `h` is the line
`across h z = 0`, and what hangs on it leaves along `0 ≤ (sideFlip h w).re` with fibre
`(across h z, w.im)`: the two halves leave on opposite sides, as their curves cross.
Squares are those of the norm `max |re| |im|`.  The pieces of the construction are:

* `capStrip h a`: a copy of a cap at the offset `a`;
* `stagePlane a`: a copy of the stage itself;
* `holeSlide h r p`: the square of radius `r` sliding along the fibres down to the height `p`;
* `bandTorus h r p`: the dual torus of radius `p`, less the band where the slide ends;
* `meridianSlide h p y₀`: the meridian of radius `p` sliding away at `across h z = y₀`.

The same pieces one stage lower are copies of stages, holes of their meridians and their tori.
Over a double point the piece is `holeCollar`, seen from either sheet.

## Main results

Two pieces meet only if their numbers coincide, or a copy of a cap lies between the radius of a
hole and that of its torus (`DiscEmbedding.bandTorus_capStrip`), or over a double point both
of two sheets cover one another (`DiscEmbedding.holeCollar_holeCollar`).
-/

open Complex Set

namespace DiscEmbedding

/-- The norm whose spheres are squares. -/
def squareNorm (w : ℂ) : ℝ := max |w.re| |w.im|

/-- The point `a (1 + i)` of the diagonal. -/
def diagPoint (a : ℝ) : ℂ := ⟨a, a⟩

/-- The coordinate along the curve of half `h` of a torus. -/
def alongCoord (h : Bool) (z : ℂ) : ℝ := if h then z.im else z.re

/-- The coordinate across the curve of half `h` of a torus. -/
def acrossCoord (h : Bool) (z : ℂ) : ℝ := if h then z.re else z.im

/-- The coordinates across a torus read from the side on which half `h` leaves: the real part
changes sign for the second half. -/
def sideFlip (h : Bool) (w : ℂ) : ℂ := if h then ⟨-w.re, w.im⟩ else w

/-- A copy at the offset `a` of what hangs on the curve of half `h`. -/
def capStrip (h : Bool) (a : ℝ) : Set (ℂ × ℂ) :=
  {u | acrossCoord h u.1 = a ∧ u.2.im = a ∧ a ≤ (sideFlip h u.2).re}

/-- The band by which the second curve of the copy at the offset `a` of the root reaches its
side. -/
def rootBand (a : ℝ) : Set (ℂ × ℂ) :=
  {u | acrossCoord true u.1 = a ∧ u.2.im = a ∧ |u.2.re| ≤ a}

/-- A copy at the offset `a` of the stage. -/
def stagePlane (a : ℝ) : Set (ℂ × ℂ) := {u | u.2 = diagPoint a}

/-- The boundary square of a hole of radius `r`, sliding down to the height `p`. -/
def holeSlide (h : Bool) (r p : ℝ) : Set (ℂ × ℂ) :=
  {u | alongCoord h u.1 = p ∧ max |acrossCoord h u.1| |u.2.im| = r ∧ p ≤ (sideFlip h u.2).re}

/-- The dual torus of radius `p`, less the band of half width `r`. -/
def bandTorus (h : Bool) (r p : ℝ) : Set (ℂ × ℂ) :=
  {u | alongCoord h u.1 = p ∧ squareNorm u.2 = p ∧
    ¬((sideFlip h u.2).re = p ∧ |acrossCoord h u.1| < r ∧ |u.2.im| < r)}

/-- The meridian of radius `p` sliding away at `acrossCoord h z = y₀`. -/
def meridianSlide (h : Bool) (p y₀ : ℝ) : Set (ℂ × ℂ) :=
  {u | acrossCoord h u.1 = y₀ ∧ p ≤ alongCoord h u.1 ∧ squareNorm u.2 = p}

/-- The boundary of that hole, leaving along the fibre. -/
def holeCollar (a r : ℝ) : Set (ℂ × ℂ) := {u | squareNorm u.1 = r ∧ u.2.im = a ∧ a ≤ u.2.re}

/-- The change of coordinates from one sheet at a double point to the other. -/
def plumbSwap (b : Bool) (u : ℂ × ℂ) : ℂ × ℂ := (sheetFlip b u.2, sheetFlip b u.1)

variable {a a' r r' p p' y₀ y₀' : ℝ} {h h' b : Bool} {u : ℂ × ℂ}

theorem squareNorm_diagPoint (ha : 0 ≤ a) : squareNorm (diagPoint a) = a := by
  simp [squareNorm, diagPoint, abs_of_nonneg ha]

theorem squareNorm_sheetFlip (b : Bool) (w : ℂ) : squareNorm (sheetFlip b w) = squareNorm w := by
  cases b <;> simp [squareNorm, sheetFlip]

theorem sideFlip_im (h : Bool) (w : ℂ) : (sideFlip h w).im = w.im := by
  cases h <;> rfl

theorem abs_sideFlip_re (h : Bool) (w : ℂ) : |(sideFlip h w).re| = |w.re| := by
  cases h <;> simp [sideFlip]

theorem sideFlip_sideFlip (h : Bool) (w : ℂ) : sideFlip h (sideFlip h w) = w := by
  cases h <;> simp [sideFlip]

theorem squareNorm_sideFlip (h : Bool) (w : ℂ) : squareNorm (sideFlip h w) = squareNorm w := by
  cases h <;> simp [squareNorm, sideFlip]

theorem alongCoord_of_ne (hh : h ≠ h') (z : ℂ) : alongCoord h' z = acrossCoord h z := by
  cases h <;> cases h' <;> simp_all [alongCoord, acrossCoord]

theorem acrossCoord_of_ne (hh : h ≠ h') (z : ℂ) : acrossCoord h' z = alongCoord h z := by
  cases h <;> cases h' <;> simp_all [alongCoord, acrossCoord]

/-! ### Copies -/

/-- A copy of a cap meets a copy of the stage only at one offset. -/
theorem capStrip_stagePlane (hu : u ∈ capStrip h a) (hu' : u ∈ stagePlane a') : a = a' :=
  hu.2.1.symm.trans (congrArg Complex.im (show u.2 = diagPoint a' from hu'))

/-! ### Slides of holes -/

/-- A slide misses the copies of the stage. -/
theorem holeSlide_stagePlane (hrp : r < p) (hu : u ∈ holeSlide h r p)
    (hu' : u ∈ stagePlane a') : False := by
  obtain ⟨-, h2, h3⟩ := hu
  have h4 := le_max_right |acrossCoord h u.1| |u.2.im|
  rw [h2, show u.2 = diagPoint a' from hu'] at h4
  rw [show u.2 = diagPoint a' from hu'] at h3
  have h5 := h3.trans (le_abs_self _)
  rw [abs_sideFlip_re] at h5
  simp only [diagPoint] at h4 h5
  linarith

/-! ### Dual tori -/

/-- **A torus meets a copy of a cap only at its radius, or when the offset lies between the
radius of the band and its own.** -/
theorem bandTorus_capStrip (ha' : 0 < a') (hu : u ∈ bandTorus h r p) (hu' : u ∈ capStrip h' a') :
    a' = p ∨ h' = h ∧ r ≤ a' ∧ a' ≤ p := by
  obtain ⟨h1, h2, h3⟩ := hu
  obtain ⟨k1, k2, k3⟩ := hu'
  rcases eq_or_ne h h' with rfl | hne
  · have hre : |u.2.re| ≤ p := h2 ▸ le_max_left _ _
    have him : |u.2.im| ≤ p := h2 ▸ le_max_right _ _
    rw [k2, abs_of_pos ha'] at him
    rcases him.eq_or_lt with h | hlt
    · exact Or.inl h
    refine Or.inr ⟨rfl, not_lt.1 fun har => h3 ⟨?_, ?_, ?_⟩, hlt.le⟩
    · have h4 : max |u.2.re| |u.2.im| = p := h2
      rw [k2, abs_of_pos ha', ← abs_sideFlip_re h, abs_of_pos (ha'.trans_le k3)] at h4
      rcases max_choice (sideFlip h u.2).re a' with h5 | h5 <;> rw [h5] at h4
      · exact h4
      · exact absurd h4 hlt.ne
    · rwa [k1, abs_of_pos ha']
    · rwa [k2, abs_of_pos ha']
  · exact Or.inl (by rw [acrossCoord_of_ne hne] at k1; exact k1.symm.trans h1)

/-- A torus meets a slide only at one height. -/
theorem bandTorus_holeSlide (hrp' : r' < p') (hu : u ∈ bandTorus h r p)
    (hu' : u ∈ holeSlide h' r' p') : p = p' := by
  obtain ⟨h1, h2, -⟩ := hu
  obtain ⟨k1, k2, k3⟩ := hu'
  rcases eq_or_ne h h' with rfl | hne
  · exact h1.symm.trans k1
  · rw [acrossCoord_of_ne hne, h1] at k2
    have hp : p ≤ r' := k2 ▸ (le_abs_self p).trans (le_max_left _ _)
    have hp' : p' ≤ p := k3.trans (((le_abs_self _).trans_eq (abs_sideFlip_re _ _)).trans
      (h2 ▸ le_max_left _ _))
    linarith

/-! ### Slides of meridians -/

/-- A meridian slide meets a copy of a cap only at its radius or its position. -/
theorem meridianSlide_capStrip (hu : u ∈ meridianSlide h p y₀) (hu' : u ∈ capStrip h' a') :
    a' = y₀ ∨ a' = p := by
  obtain ⟨h1, h2, h3⟩ := hu
  obtain ⟨k1, -, k3⟩ := hu'
  rcases eq_or_ne h h' with rfl | hne
  · exact Or.inl (k1.symm.trans h1)
  · rw [acrossCoord_of_ne hne] at k1
    have h4 : (sideFlip h' u.2).re ≤ p :=
      ((le_abs_self _).trans_eq (abs_sideFlip_re _ _)).trans (h3 ▸ le_max_left _ _)
    exact Or.inr (le_antisymm (k3.trans h4) (k1 ▸ h2))

/-- A meridian slide misses the slides of holes. -/
theorem meridianSlide_holeSlide (hr : r' < |y₀|) (hp : p' ≠ y₀) (hu : u ∈ meridianSlide h p y₀)
    (hu' : u ∈ holeSlide h' r' p') : False := by
  obtain ⟨h1, -, -⟩ := hu
  obtain ⟨k1, k2, -⟩ := hu'
  rcases eq_or_ne h h' with rfl | hne
  · rw [h1] at k2
    exact absurd (k2 ▸ le_max_left |y₀| |u.2.im|) (not_le.2 hr)
  · exact hp (by rw [alongCoord_of_ne hne] at k1; exact k1.symm.trans h1)

/-! ### The band of the root -/

/-- A copy of what hangs on a curve meets the band of the root only at its offset. -/
theorem capStrip_rootBand (hu : u ∈ capStrip h a) (hu' : u ∈ rootBand a') : a = a' :=
  hu.2.1.symm.trans hu'.2.1

/-- A slide meets the band of the root only at its radius or its height. -/
theorem holeSlide_rootBand (ha' : 0 < a') (hu : u ∈ holeSlide h r p) (hu' : u ∈ rootBand a') :
    a' = r ∨ a' = p := by
  obtain ⟨h1, h2, -⟩ := hu
  obtain ⟨k1, k2, -⟩ := hu'
  cases h
  · exact Or.inr (k1.symm.trans h1)
  · exact Or.inl (by rw [k1, k2, abs_of_pos ha', max_self] at h2; exact h2)

/-! ### Over a double point -/

/-- **Boundaries of holes of the two sheets meet only when each covers the other.** -/
theorem holeCollar_holeCollar (hu : u ∈ holeCollar a r)
    (hu' : plumbSwap b u ∈ holeCollar a' r') : a' ≤ r ∧ a ≤ r' := by
  obtain ⟨h1, h2, h3⟩ := hu
  obtain ⟨k1, k2, k3⟩ := hu'
  simp only [plumbSwap] at k1 k2 k3
  rw [squareNorm_sheetFlip] at k1
  refine ⟨?_, h3.trans ((le_abs_self _).trans (k1 ▸ le_max_left _ _))⟩
  refine k3.trans ((le_abs_self _).trans ?_)
  rw [← h1, ← squareNorm_sheetFlip b u.1]
  exact le_max_left _ _

end DiscEmbedding
