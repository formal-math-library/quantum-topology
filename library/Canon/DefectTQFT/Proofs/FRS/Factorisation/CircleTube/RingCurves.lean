/-
The curves of the drawing of the picture of the ring.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Pulled
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Pictures

/-!
# The curves of the drawing of the ring

The picture of the sheet in the tube, cut to the slab of the column, is eight curves and five
rectangles: the two pieces of the core, the segments of the loop of the window between its
rectangles, the exit, and the middle leg, which is the vertical of the window continued by the
bent arc and the vertical at the upper pole.  The pull draws them on the graph of the ring column.
The parameters are chosen so that the drawing is a picture of the ring.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.ringTubePlace`, `DefectTQFT.FRS.Horseshoe.ringTubeFraming`: the
  curves in the tube and their framings.
* `DefectTQFT.FRS.Horseshoe.ringPulled`, `DefectTQFT.FRS.Horseshoe.ringPulledFraming`: the curves
  and framings of the drawing.
* `DefectTQFT.FRS.Horseshoe.ringPulledSquare`: its rectangles.
* `DefectTQFT.FRS.Horseshoe.LegData`: an end that is a leg of a rectangle.
-/

open Set Real RibbonGraphB
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

open CapPiece (loop segTime apexWidth apexHeight)

/-- The identity about `[0, 1]`, bounded. -/
def stepClamp (s : ℝ) : ℝ :=
  1 / 2 + (s - 1 / 2) *
    (smoothStep (-(1 / 20)) (-(1 / 100)) s * (1 - smoothStep (101 / 100) (21 / 20) s))

/-- The angle along the line of `V'`, from below the lower pole to the coupon of the handle. -/
def coreTime (ε s : ℝ) : ℝ :=
  -(25 * ε) + 5 / 2 * stepClamp s + (π + 37 * ε - 5 / 2) * stepClamp s ^ 2

/-- The angle along the line of `V`, up to the coupon. -/
def lineTime (ε s : ℝ) : ℝ :=
  π + 25 * ε - 9 * ε * stepClamp s

/-- The abscissa along the middle leg over the radius, away from its ends. -/
def middleProfile (s : ℝ) : ℝ :=
  4 / 5 - 29 / 10 * (s - 19 / 100) - 11 / 50 * smoothStep (12 / 19) (131 / 200) s

/-- The abscissa along the middle leg, from the lower vertex to the top. -/
def middleTime (ε R l s : ℝ) : ℝ :=
  R * middleProfile s +
    (l * (2 - apexHeight 0) - R * middleProfile 0) * (1 - smoothStep 0 (17 / 100) s) +
    (-(25 * ε) - R * middleProfile 1) * smoothStep (7 / 10) 1 s

/-- The height in the window along the exit, up to the top. -/
def exitTime (ε l s : ℝ) : ℝ :=
  5 + apexHeight 1 + (25 * ε / l - 2 - apexHeight 1) * s

/-- The eight curves in the tube. -/
def ringTubePlace (ε R l : ℝ) : Fin 8 → ℝ → ℝ × ℝ × ℝ
  | 0 => fun s => (lineTime ε s, 0, 0)
  | 1 => fun s => (coreTime ε s, 0, 0)
  | 2 => fun s => windowPlace false l 3 (loop (segTime true 3 s))
  | 3 => fun s => arcPlace R (middleTime ε R l s)
  | 4 => fun s => windowPlace false l 3 (loop (segTime true 0 s))
  | 5 => fun s => windowPlace false l 3 (loop (segTime true 2 s))
  | 6 => fun s => windowPlace false l 3 !₂[0, exitTime ε l s]
  | 7 => fun s => windowPlace false l 3 (loop (segTime true 1 s))

/-- Their framings. -/
def ringTubeFraming (ε R l : ℝ) : Fin 8 → ℝ → ℝ × ℝ × ℝ
  | 0 => fun _ => (0, 0, -1)
  | 1 => fun _ => (0, 0, -1)
  | 3 => fun s => arcFraming R (middleTime ε R l s)
  | _ => fun _ => windowFraming false

/-- The part of the direction of depth in the framings of the drawing: all of it at the feet,
where the pulled framing differs from a multiple of it by a velocity. -/
def ringBlend (ε : ℝ) : Fin 8 → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun s => 1 - smoothStep (ε / 2) ε s
  | 3 => fun s => smoothStep (9 / 10) (19 / 20) s
  | 6 => fun _ => 1
  | _ => fun _ => 0

/-- The curves of the drawing. -/
def ringPulled (ε R l : ℝ) (r : Fin 8) (s : ℝ) : ℝ × ℝ × ℝ :=
  risingPull ε R (ringTubePlace ε R l r s)

/-- The framings of the drawing. -/
def ringPulledFraming (ε R l : ℝ) (r : Fin 8) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 - ringBlend ε r s) •
      fderiv ℝ (risingPull ε R) (ringTubePlace ε R l r s) (ringTubeFraming ε R l r s) +
    ringBlend ε r s • ((1, 0, 0) : ℝ × ℝ × ℝ)

/-- The places across a rectangle of the window. -/
def windowBoxPlace (l : ℝ) (i : Fin 4) (x : ℝ) : ℝ :=
  columnAcross (π + l * (apexCorner i 0 + 2 * apexWidth i * stepClamp x))

/-- The heights in a rectangle of the window. -/
def windowBoxLevel (ε l : ℝ) (i : Fin 4) (t : ℝ) : ℝ :=
  columnLevel ε (ε / 4 + l * (apexCorner i 1 + 2 * apexHeight i * t - 3))

/-- The places across the rectangles of the drawing. -/
def ringBoxPlace (l w : ℝ) : Fin 5 → ℝ → ℝ
  | 0 => windowBoxPlace l 0
  | 1 => windowBoxPlace l 1
  | 2 => windowBoxPlace l 2
  | 3 => windowBoxPlace l 3
  | 4 => fun x => columnAcross (w * (stepClamp x - 1 / 2))

/-- The heights in the rectangles of the drawing. -/
def ringBoxLevel (ε l : ℝ) : Fin 5 → ℝ → ℝ
  | 0 => windowBoxLevel ε l 0
  | 1 => windowBoxLevel ε l 1
  | 2 => windowBoxLevel ε l 2
  | 3 => windowBoxLevel ε l 3
  | 4 => fun t => columnLevel ε (-(16 * ε) + 4 * ε * t)

/-- The rectangles of the drawing. -/
def ringPulledSquare (ε l w : ℝ) (c : Fin 5) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, ringBoxPlace l w c q.1, ringBoxLevel ε l c q.2)

/-- The end `b` of a ribbon is a leg of a rectangle of the drawing at `x`, with the front side of
the framing in depth. -/
def LegData (ε R l w : ℝ) (c : Fin 5) (top : Bool) (b : Fin 8 × Bool) (x : ℝ) : Prop :=
  IsLegAt (ringPulled ε R l b.1) (fun _ => (1, 0, 0)) (ringPulledSquare ε l w c) b.2 top x ∧
    0 < (ringPulledFraming ε R l b.1 (level b.2)).1

/-- The clamp is the identity about `[0, 1]`. -/
theorem stepClamp_of_mem {s : ℝ} (hs : s ∈ Icc (-(1 / 100)) (101 / 100)) : stepClamp s = s := by
  rw [stepClamp, smoothStep_of_ge (by norm_num) hs.1, smoothStep_of_le (by norm_num) hs.2]
  ring

/-- The clamp is bounded. -/
theorem stepClamp_mem (s : ℝ) : stepClamp s ∈ Icc (-(1 / 20)) (21 / 20) := by
  have h0 := smoothStep_nonneg (-(1 / 20)) (-(1 / 100)) s
  have h1 := smoothStep_le_one (-(1 / 20)) (-(1 / 100)) s
  have g0 := smoothStep_nonneg (101 / 100) (21 / 20) s
  have g1 := smoothStep_le_one (101 / 100) (21 / 20) s
  set m := smoothStep (-(1 / 20)) (-(1 / 100)) s * (1 - smoothStep (101 / 100) (21 / 20) s) with hm
  have hm0 : 0 ≤ m := mul_nonneg h0 (sub_nonneg.2 g1)
  have hm1 : m ≤ 1 := mul_le_one₀ h1 (sub_nonneg.2 g1) (by linarith)
  rw [stepClamp, ← hm]
  rcases le_or_gt s (-(1 / 20)) with a | a
  · rw [hm, smoothStep_of_le (by norm_num) a]
    norm_num
  rcases le_or_gt (21 / 20) s with b | b
  · rw [hm, smoothStep_of_ge (show (101 / 100 : ℝ) < 21 / 20 by norm_num) b]
    norm_num
  constructor <;> nlinarith

theorem contDiff_stepClamp : ContDiff ℝ ∞ stepClamp :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    ((contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))))

end DefectTQFT.FRS.Horseshoe

end
