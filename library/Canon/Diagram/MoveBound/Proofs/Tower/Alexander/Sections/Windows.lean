/-
Small triangular windows round the places of vertices.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.Slices
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# Windows and exits

A window is a triangle of one shape round the place of a vertex.  Where the middle vertex of a
triangle of the complex has a window, the slices of the triangle near that height leave the window
at a point of one side that moves affinely, the exit.

## Main definitions

* `LowDimensionalTopology.Tower.windowForm`, `LowDimensionalTopology.Tower.window`, `LowDimensionalTopology.Tower.windowCorner`.
* `LowDimensionalTopology.Tower.exitSide`, `LowDimensionalTopology.Tower.exitPos`: the exit.
* `LowDimensionalTopology.Tower.gapPos`: the moving points of the graph round a window.
* `LowDimensionalTopology.Tower.IsRounding`: the choices of shape, width and height are small and generic.
-/

open Set Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The three forms whose sum is zero that bound a window of the shape `c`. -/
def windowForm (c : ℂ) : Fin 3 → ℂ →L[ℝ] ℝ :=
  ![Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c),
    Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ c),
    -(Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c) +
      Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ c))]

/-- The forms add up to zero. -/
theorem sum_windowForm (c z : ℂ) :
    windowForm c 0 z + windowForm c 1 z + windowForm c 2 z = 0 := by
  simp [windowForm]
  ring

/-- The window of width `ρ` round the place of a point. -/
def window (c : ℂ) (ρ : ℝ) (v : Space3) : Set ℂ :=
  {z | ∀ i, windowForm c i (z - planeProj v) ≤ ρ}

/-- A corner of a window: the common point of two sides. -/
def windowCorner (c : ℂ) (ρ : ℝ) (v : Space3) (k : Fin 3) : ℂ :=
  planeProj v + ρ • ((![⟨1, 1⟩, ⟨-2, 1⟩, ⟨1, -2⟩] : Fin 3 → ℂ) k / c)

/-- The values of the forms at the corners. -/
theorem windowForm_corner {c : ℂ} (hc : c ≠ 0) (ρ : ℝ) (v : Space3) (k i : Fin 3) :
    windowForm c i (windowCorner c ρ v k - planeProj v) =
      if i = k + 2 then -2 * ρ else ρ := by
  set κ : ℂ := (![⟨1, 1⟩, ⟨-2, 1⟩, ⟨1, -2⟩] : Fin 3 → ℂ) k with hκ
  have h : c * (windowCorner c ρ v k - planeProj v) = (ρ : ℂ) * κ := by
    rw [windowCorner, add_sub_cancel_left, Complex.real_smul, ← hκ]
    field_simp
  have h0 : windowForm c 0 (windowCorner c ρ v k - planeProj v) = ρ * κ.re := by
    simp [windowForm, h]
  have h1 : windowForm c 1 (windowCorner c ρ v k - planeProj v) = ρ * κ.im := by
    simp [windowForm, h]
  have h2 := sum_windowForm c (windowCorner c ρ v k - planeProj v)
  fin_cases k <;> fin_cases i <;> simp [hκ] at h0 h1 h2 ⊢ <;> linarith

/-- The direction of the exit of a triangle from the window of its middle vertex. -/
def exitDir (t : Finset Space3) : ℂ :=
  labelPos t ((middle t) 2) - planeProj (middle t)

/-- The side of the window through which a triangle leaves. -/
def exitSide (c : ℂ) (t : Finset Space3) : Fin 3 :=
  (Finset.univ.exists_max_image (fun i => windowForm c i (exitDir t)) Finset.univ_nonempty).choose

/-- No form is larger on the direction of the exit than that of the side of the exit. -/
theorem windowForm_le_exitSide (c : ℂ) (t : Finset Space3) (i : Fin 3) :
    windowForm c i (exitDir t) ≤ windowForm c (exitSide c t) (exitDir t) :=
  (Finset.univ.exists_max_image (fun i => windowForm c i (exitDir t))
    Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

/-- The moving point at which a triangle leaves the window of its middle vertex. -/
def exitPos (c : ℂ) (ρ : ℝ) (t : Finset Space3) : ℝ →ᵃ[ℝ] ℂ :=
  labelPos t +
    (LinearMap.toSpanSingleton ℝ ℂ ((windowForm c (exitSide c t) (exitDir t))⁻¹ •
        exitDir t)).toAffineMap.comp
      (AffineMap.const ℝ ℝ ρ - (windowForm c (exitSide c t)).toLinearMap.toAffineMap.comp
        (labelPos t - AffineMap.const ℝ ℝ (planeProj (middle t))))

/-- The exit as a formula. -/
theorem exitPos_apply (c : ℂ) (ρ : ℝ) (t : Finset Space3) (s : ℝ) :
    exitPos c ρ t s = labelPos t s + ((ρ - windowForm c (exitSide c t)
      (labelPos t s - planeProj (middle t))) /
        windowForm c (exitSide c t) (exitDir t)) • exitDir t := by
  simp [exitPos, div_eq_mul_inv]
  ring

/-- The exit is on the side. -/
theorem windowForm_exitPos {c : ℂ} {t : Finset Space3}
    (h : windowForm c (exitSide c t) (exitDir t) ≠ 0) (ρ s : ℝ) :
    windowForm c (exitSide c t) (exitPos c ρ t s - planeProj (middle t)) = ρ := by
  rw [exitPos_apply, add_sub_right_comm, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h]
  ring

/-- The moving points of the graph round a window: exits at triangles, places of edges, and the
corners. -/
def gapPos (c : ℂ) (ρ : ℝ) (v : Space3) : Finset Space3 ⊕ Fin 3 → ℝ →ᵃ[ℝ] ℂ :=
  Sum.elim (fun e => if e.card = 3 then exitPos c ρ e else labelPos e)
    fun k => AffineMap.const ℝ ℝ (windowCorner c ρ v k)

/-- The shape, width and height of the boxes round the vertices are small and generic. -/
structure IsRounding (T : Finset (Finset Space3)) (c : ℂ) (ρ η : ℝ) : Prop where
  /-- The shape is not degenerate. -/
  ne_zero : c ≠ 0
  /-- The width is positive. -/
  width_pos : 0 < ρ
  /-- The height is positive. -/
  height_pos : 0 < η
  /-- The boxes of two vertices are at apart heights. -/
  heights : ∀ v ∈ vertices T, ∀ w ∈ vertices T, v ≠ w → 2 * η < |v 2 - w 2|
  /-- A box misses the triangles not at its vertex. -/
  far : ∀ t ∈ T, ∀ v ∈ vertices T, v ∉ t → ∀ x ∈ convexHull ℝ (t : Set Space3),
    |x 2 - v 2| ≤ η → planeProj x ∉ window c ρ v
  /-- The edges at a vertex leave its box through the top or the bottom. -/
  near : ∀ e ∈ edges T, ∀ v ∈ e, ∀ s, |s - v 2| ≤ η → ∀ i,
    windowForm c i (labelPos e s - planeProj v) < ρ
  /-- The long edge is beyond the side of the exit. -/
  opposite : ∀ t ∈ T, ∀ s, |s - (middle t) 2| ≤ η →
    ρ < windowForm c (exitSide c t) (labelPos t s - planeProj (middle t))
  /-- The exit is inside its side. -/
  exit_lt : ∀ t ∈ T, ∀ s, |s - (middle t) 2| ≤ η → ∀ i ≠ exitSide c t,
    windowForm c i (exitPos c ρ t s - planeProj (middle t)) < ρ
  /-- Exits on one side keep their order. -/
  exit_order : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → middle t = middle u → exitSide c t = exitSide c u →
    ∀ s, |s - (middle t) 2| ≤ η →
      windowForm c (exitSide c t + 1) (exitPos c ρ t s - exitPos c ρ u s) *
        windowForm c (exitSide c t + 1)
          (exitPos c ρ t ((middle t) 2) - exitPos c ρ u ((middle t) 2)) > 0

end LowDimensionalTopology.Tower
