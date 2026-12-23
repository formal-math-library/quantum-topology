/-
Frames that stretch the margins of the cube.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.Framed
import Canon.Lemmas.DefectTQFT.Gray.Drawing.SphereFlat
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Blocks

/-!
# Frames that stretch the margins of the cube

Undoing the push of the shell on every axis stretches the margins of width `c` of the cube out of
it and fixes the middle. Cells of spheres and of diagrams do not see it for small margins. So a
triangular map along which a picture shows a cell of a sphere outside the open cube becomes, after
the stretch, a frame along which the picture is a sphere diagram of this sphere, and still shows
the cell outside the cube; frames of neighbouring blocks of a composite then agree where the
blocks meet.

## Main definitions and results

* `DefectTQFT.stretchCoord`, `DefectTQFT.exists_stretch`.
* `DefectTQFT.exists_stretch_margin`, `DefectTQFT.exists_diagramCell_stretch`.
* `DefectTQFT.isCellFrame_stretch`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

/-- The inverse of pushing away from the ends of the unit interval by `c`. -/
def stretchCoord (c y : ℝ) : ℝ := min (2 * (y - c)) (max y (2 * (y + c) - 1))

variable {c : ℝ}

/-- Stretching undoes the push. -/
theorem stretchCoord_shellCoord (hc : c ≤ 1 / 4) (x : ℝ) :
    stretchCoord c (shellCoord c x) = x := by
  simp only [stretchCoord, shellCoord]
  grind

/-- Stretching increases. -/
theorem strictMono_stretchCoord (c : ℝ) : StrictMono (stretchCoord c) := fun x y h => by
  simp only [stretchCoord]
  exact min_lt_min (by linarith) (max_lt_max h (by linarith))

/-- Stretching is piecewise affine. -/
theorem isPiecewiseAffine_stretchCoord (c : ℝ) : IsPiecewiseAffine (stretchCoord c) :=
  ((IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const c)).const_mul 2).min
    (IsPiecewiseAffine.id.max (((IsPiecewiseAffine.id.add (IsPiecewiseAffine.const c)).const_mul
      2).sub (IsPiecewiseAffine.const 1)))

/-- Stretching is onto. -/
theorem surjective_stretchCoord (hc : c ≤ 1 / 4) : Function.Surjective (stretchCoord c) :=
  fun x => ⟨shellCoord c x, stretchCoord_shellCoord hc x⟩

/-- The middle is not stretched. -/
theorem stretchCoord_of_mem {y : ℝ} (h : y ∈ Icc (2 * c) (1 - 2 * c)) : stretchCoord c y = y := by
  obtain ⟨h₁, h₂⟩ := h
  simp only [stretchCoord]
  grind

/-- The lower margin is stretched below the interval. -/
theorem stretchCoord_of_le {y : ℝ} (h : y ≤ c) : stretchCoord c y ≤ 0 :=
  (min_le_left _ _).trans (by linarith)

/-- The upper margin is stretched above the interval. -/
theorem le_stretchCoord {y : ℝ} (hc : c ≤ 1 / 4) (h : 1 - c ≤ y) : 1 ≤ stretchCoord c y := by
  simp only [stretchCoord]
  grind

/-- The lower end goes below the interval. -/
theorem stretchCoord_zero (h0 : 0 ≤ c) (hc : c ≤ 1 / 4) : stretchCoord c 0 = -(2 * c) := by
  simp only [stretchCoord]
  grind

/-- The upper end goes above the interval. -/
theorem stretchCoord_one (h0 : 0 ≤ c) (hc : c ≤ 1 / 4) : stretchCoord c 1 = 1 + 2 * c := by
  simp only [stretchCoord]
  grind

/-- Below the interval nothing goes into it. -/
theorem stretchCoord_nonpos (h0 : 0 ≤ c) {y : ℝ} (h : y ≤ 0) : stretchCoord c y ≤ 0 :=
  stretchCoord_of_le (h.trans h0)

/-- The margins are not seen through a stretch. -/
theorem max_min_stretchCoord (hc : c ≤ 1 / 4) {m : ℝ} (hm : 2 * c ≤ m) (hm' : m ≤ 1 / 2) (y : ℝ) :
    max m (min (1 - m) (max 0 (min 1 (stretchCoord c y)))) =
      max m (min (1 - m) (max 0 (min 1 y))) := by
  simp only [stretchCoord]
  grind

/-- Stretching every axis is an axis box. -/
theorem exists_stretch (hc : c ≤ 1 / 4) :
    ∃ σ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsAxisBox σ ∧ ∀ q i, σ q i = stretchCoord c (q i) := by
  obtain ⟨σ, h₁, h₂, h⟩ := exists_axisMap (g := fun _ => stretchCoord c)
    (fun _ => isPiecewiseAffine_stretchCoord c) (fun _ => strictMono_stretchCoord c)
    fun _ => surjective_stretchCoord hc
  exact ⟨σ, ⟨h₁, h₂, _, fun _ => strictMono_stretchCoord c, h⟩, h⟩

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g : SurfaceWord A.data a b}

/-- For small margins a cell of a sphere does not see the stretch outside the open cube. -/
theorem exists_stretch_margin (X X' : StepSequence G f g) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 8 ∧ ∀ c, 0 ≤ c → c ≤ c₀ → ∀ p : Fin 3 → ℝ,
      (∃ i, p i ≤ 0 ∨ 1 ≤ p i) →
        sphereCell glyph X X' (fun i => stretchCoord c (p i)) = sphereCell glyph X X' p := by
  obtain ⟨δ, h0, h8, h⟩ := exists_sphereMargin glyph X X'
  refine ⟨δ, h0, h8, fun c hc0 hc p ⟨i, hi⟩ => ?_⟩
  have hflat : flatPoint δ (cubeClamp fun i => stretchCoord c (p i)) =
      flatPoint δ (cubeClamp p) := funext fun j => max_min_stretchCoord (by linarith)
        (by linarith) (by linarith) (p j)
  rcases hi with hi | hi
  · refine h δ le_rfl (i, false) _ ⟨cubeClamp_mem _, ?_⟩ _ ⟨cubeClamp_mem _, ?_⟩ hflat
    · exact cubeClamp_apply_of_le_zero (stretchCoord_nonpos hc0 hi)
    · exact cubeClamp_apply_of_le_zero hi
  · refine h δ le_rfl (i, true) _ ⟨cubeClamp_mem _, ?_⟩ _ ⟨cubeClamp_mem _, ?_⟩ hflat
    · exact cubeClamp_apply_of_one_le (le_stretchCoord (by linarith) (by linarith))
    · exact cubeClamp_apply_of_one_le hi

/-- For small margins a cell of a diagram does not see the stretch. -/
theorem exists_diagramCell_stretch (X : StepSequence G f g) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 8 ∧ ∀ c, 0 ≤ c → c ≤ c₀ → ∀ p : Fin 3 → ℝ,
      diagramCell glyph X (fun i => stretchCoord c (p i)) = diagramCell glyph X p := by
  obtain ⟨η, h0, h4, h⟩ := X.exists_margin glyph
  refine ⟨η / 2, by linarith, by linarith, fun c hc0 hc p => ?_⟩
  have e : ∀ r : Fin 3 → ℝ, diagramCell glyph X r =
      X.drawing glyph (marginClamp η (max 0 (min 1 (r 0))))
        (marginClamp η (max 0 (min 1 (r 1)))) := fun r =>
    (diagramCell_clamp glyph X r).symm.trans (h η le_rfl _ _)
  rw [e, e]
  simp only [marginClamp, max_min_stretchCoord (by linarith : c ≤ 1 / 4) (by linarith : 2 * c ≤ η)
    (by linarith : η ≤ 1 / 2)]

/-- A triangular map along which the picture `P` shows the cell of a sphere outside the open cube
becomes a frame after a small stretch, and the picture a sphere diagram. -/
theorem isCellFrame_stretch
    (hglyph : glyph.IsLineOrTurn)
    {X X' : StepSequence G f g} {P : (Fin 3 → ℝ) → Mark D.Label} {lo hi : Fin 3 → ℝ}
    (hlh : ∀ i, lo i < hi i) {Φ σ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hΦ : IsTriangular Φ)
    (below : ∀ r i, r i < 0 → Φ r i = Φ (fun _ => r i) i ∧ Φ r i < lo i)
    (above : ∀ r i, 1 < r i → Φ r i = Φ (fun _ => r i) i ∧ hi i < Φ r i)
    (hex : ∀ r : Fin 3 → ℝ, (∃ i, r i ≤ 0 ∨ 1 ≤ r i) → P (Φ r) = sphereCell glyph X X' r)
    (hc0 : 0 < c) (hc : c ≤ 1 / 4) (hσA : IsAxisBox σ) (hσ : ∀ q i, σ q i = stretchCoord c (q i))
    (hm : ∀ p : Fin 3 → ℝ, (∃ i, p i ≤ 0 ∨ 1 ≤ p i) →
      sphereCell glyph X X' (fun i => stretchCoord c (p i)) = sphereCell glyph X X' p) :
    IsCellFrame (σ.trans Φ) lo hi ∧ IsSphereDiagram (c / 2) (fun q => P ((σ.trans Φ) q)) ∧
      EqOn (fun q => P ((σ.trans Φ) q)) (sphereMark glyph X X') cubeBoundary ∧
      ∀ p : Fin 3 → ℝ, (∃ i, p i ≤ 0 ∨ 1 ≤ p i) →
        P ((σ.trans Φ) p) = sphereCell glyph X X' p := by
  have h0 := stretchCoord_zero hc0.le hc
  have h1 := stretchCoord_one hc0.le hc
  have eσ : ∀ q, σ q = fun i => stretchCoord c (q i) := fun q => funext (hσ q)
  have hout : ∀ p : Fin 3 → ℝ, (∃ i, p i ≤ c ∨ 1 - c ≤ p i) →
      P ((σ.trans Φ) p) = sphereCell glyph X X' (fun i => stretchCoord c (p i)) :=
    fun p ⟨i, hi⟩ => by
      rw [Homeomorph.trans_apply, eσ]
      exact hex _ ⟨i, hi.imp stretchCoord_of_le (le_stretchCoord hc)⟩
  have hext : ∀ p : Fin 3 → ℝ, (∃ i, p i ≤ 0 ∨ 1 ≤ p i) →
      P ((σ.trans Φ) p) = sphereCell glyph X X' p := fun p ⟨i, hi⟩ =>
    (hout p ⟨i, hi.imp (fun h => by linarith) fun h => by linarith⟩).trans (hm p ⟨i, hi⟩)
  have hbd : EqOn (fun q => P ((σ.trans Φ) q)) (sphereMark glyph X X') cubeBoundary :=
    fun q hq => by
    obtain ⟨i, hi⟩ := hq.2
    show P ((σ.trans Φ) q) = _
    rw [hext q ⟨i, hi.imp le_of_eq fun h => h.ge⟩, sphereCell,
      cubeClamp_of_mem ⟨fun i => (hq.1 i).1, fun i => (hq.1 i).2⟩]
  have hflat : IsFlat (c / 2) fun q => P ((σ.trans Φ) q) := fun q hq => by
    by_cases hd : ∃ i, q i ≤ c ∨ 1 - c ≤ q i
    · have hd' : ∃ i, flatPoint (c / 2) q i ≤ c ∨ 1 - c ≤ flatPoint (c / 2) q i := by
        obtain ⟨i, hi⟩ := hd
        refine ⟨i, ?_⟩
        simp only [flatPoint]
        grind
      show P ((σ.trans Φ) q) = P ((σ.trans Φ) (flatPoint (c / 2) q))
      rw [hout q hd, hout _ hd', sphereCell, sphereCell]
      congr 1
      funext j
      simp only [cubeClamp, flatPoint, stretchCoord]
      grind
    · simp only [not_exists, not_or, not_le] at hd
      refine congrArg (fun r => P ((σ.trans Φ) r)) (funext fun i => ?_)
      simp only [flatPoint]
      grind
  refine ⟨?_, isSphereDiagram_of_eqOn glyph hglyph hflat hbd, hbd, hext⟩
  have e0 : ∀ q i, q i = (0 : ℝ) → (σ.trans Φ) q i = Φ (fun _ => -(2 * c)) i ∧
      (σ.trans Φ) q i < lo i := fun q i hq => by
    have h := below (σ q) i (by rw [hσ, hq, h0]; linarith)
    rw [hσ, hq, h0] at h
    exact h
  have e1 : ∀ q i, q i = (1 : ℝ) → (σ.trans Φ) q i = Φ (fun _ => 1 + 2 * c) i ∧
      hi i < (σ.trans Φ) q i := fun q i hq => by
    have h := above (σ q) i (by rw [hσ, hq, h1]; linarith)
    rw [hσ, hq, h1] at h
    exact h
  exact
    { toIsTriangular := (IsTriangular.of_axisBox hσA).trans hΦ
      apply_zero := fun q i hq => (e0 q i hq).1.trans (e0 0 i rfl).1.symm
      apply_one := fun q i hq => (e1 q i hq).1.trans (e1 1 i rfl).1.symm
      zero_lt := fun i => (e0 0 i rfl).2
      lt_one := fun i => (e1 1 i rfl).2
      lo_lt := hlh }

end DefectTQFT

end
