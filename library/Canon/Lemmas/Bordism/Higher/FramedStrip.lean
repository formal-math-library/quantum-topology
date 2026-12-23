import Canon.Lemmas.Bordism.Higher.FoldedSurface

/-!
# Folded strips over a framed square

The linear maps that frame a folded strip starting and ending at a square with an arbitrary
framing `F`, a continuous family of invertible matrices over the square: the turned coordinates
along and across the strip, followed at each point by the matrix of `F` at its box coordinates.

## Main definitions

* `HigherBord.stripCoord`: the box coordinates of a point of a surface over a strip.
* `HigherBord.framedStripForm F t θ w`: the turned coordinates followed by `F t`.
-/

namespace HigherBord

/-- The box coordinates of a point of a surface over the intervals of a strip. -/
def stripCoord {G : (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ} (x : levelSurface stripIntervals G) :
    openSquare :=
  ⟨x.1.2.1, (mem_boxFamily_stripIntervals x.1.2).1 x.2.2⟩

/-- The coordinates `(w dh, dy)` turned by `θ` and followed by the matrix of `F` at `t`. -/
noncomputable def framedStripForm (F : C(openSquare, Matrix.GeneralLinearGroup (Fin 2) ℝ))
    (t : openSquare) (θ w : ℝ) :
    ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin (F t : Matrix (Fin 2) (Fin 2) ℝ)).comp (stripForm θ w)

/-- A framing of the square keeps the turned coordinates injective on the tangent planes. -/
theorem framedStripForm_eq_zero (F : C(openSquare, Matrix.GeneralLinearGroup (Fin 2) ℝ))
    {t : openSquare} {a θ w : ℝ} (hw : w ≠ 0) {p u : (Fin 1 → ℝ) × (Fin 2 → ℝ)}
    (hu : fderiv ℝ (foldQuadric a 0 1 0) p u = 0) (h : framedStripForm F t θ w u = 0) :
    u = 0 := by
  refine stripForm_eq_zero (θ := θ) hw hu ?_
  have h' : (F t : Matrix (Fin 2) (Fin 2) ℝ).mulVec (WithLp.ofLp (stripForm θ w u)) = 0 :=
    congrArg WithLp.ofLp h
  have h2 := congrArg ((↑(F t)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ).mulVec) h'
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
  exact congrArg (WithLp.toLp 2) h2

/-- The framed turned coordinates depend continuously on the point and the vector. -/
theorem continuous_framedStripForm (F : C(openSquare, Matrix.GeneralLinearGroup (Fin 2) ℝ))
    {G : (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ} {θ w : ℝ → ℝ} (hθ : Continuous θ) (hw : Continuous w) :
    Continuous fun p : levelSurface stripIntervals G × ((Fin 1 → ℝ) × (Fin 2 → ℝ)) =>
      framedStripForm F (stripCoord p.1) (θ (p.1.1.1 0)) (w (p.1.1.1 0)) p.2 := by
  have ht : Continuous fun p : levelSurface stripIntervals G × ((Fin 1 → ℝ) × (Fin 2 → ℝ)) =>
      stripCoord p.1 :=
    (continuous_fst.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  exact (PiLp.continuous_toLp 2 _).comp
    ((Units.continuous_val.comp (F.continuous.comp ht)).matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp (continuous_stripForm hθ hw)))

end HigherBord
