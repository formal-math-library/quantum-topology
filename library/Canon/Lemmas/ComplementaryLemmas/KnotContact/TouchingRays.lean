/-
A field whose rays touch a disc over a diameter of the round circle.
-/
import Canon.Lemmas.KnotContact.DiscWeight.OppositeRays

/-!
# Rays that touch a disc

The opposite directions of the skew lines can be changed away from the round circle such that their
rays touch one of the four discs over a diameter.

## Main statement

* `TouchingRays.not_transverse`: the disc is not transverse to the rays.
-/

open scoped ContDiff Manifold
open KnotContact Supplements

noncomputable section

namespace TouchingRays

/-- The change of the first coordinate of the directions. -/
def bend (v : Space) : ℝ :=
  5 / 3 * (2 * v 0 + 1) * (1 - v 0 ^ 2 - v 1 ^ 2)

/-- The changed field of directions. -/
def field (q : Space) : Space :=
  !₂[lineField q 0 - bend (lineField q), lineField q 1, 1]

theorem contDiff_field : ContDiff ℝ ∞ field := by
  have h (i : Fin 3) : ContDiff ℝ ∞ fun q => lineField q i :=
    contDiff_euclidean.1 contDiff_lineField i
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (h 0).sub ((contDiff_const.mul ((contDiff_const.mul (h 0)).add contDiff_const)).mul
      ((contDiff_const.sub ((h 0).pow 2)).sub ((h 1).pow 2)))
  · exact h 1
  · exact contDiff_const

/-- At the point where the disc meets the rays the first coordinate is stretched by `-3 / 2`. -/
theorem fderiv_field (p : Space) : fderiv ℝ field meetPoint.2 p =
    !₂[-3 / 2 * fderiv ℝ lineField meetPoint.2 p 0, fderiv ℝ lineField meetPoint.2 p 1, 0] := by
  have hγ : HasDerivAt (fun s : ℝ => meetPoint.2 + s • p) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add meetPoint.2
  have hi {f : ℝ → Space} {f' : Space} (hf : HasDerivAt f f' 0) (i : Fin 3) :
      HasDerivAt (fun s => f s i) (f' i) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hf
  have hl := (contDiff_lineField.differentiable (by simp) meetPoint.2).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hγ (by simp)
  have hw := (contDiff_field.differentiable (by simp) meetPoint.2).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hγ (by simp)
  have h0 : lineField meetPoint.2 = !₂[-1 / 2, 0, 1] := meetPoint_apply.2
  refine eq_vec ?_ ((hi hw 1).unique (hi hl 1)) ((hi hw 2).unique (hasDerivAt_const 0 (1 : ℝ)))
  refine (hi hw 0).unique (((hi hl 0).sub (((((hi hl 0).const_mul 2).add_const 1).const_mul
    (5 / 3)).mul ((((hi hl 0).pow 2).const_sub 1).sub ((hi hl 1).pow 2)))).congr_deriv ?_)
  simp [h0]
  ring

/-- The rays over the changed directions. -/
def ray (b : ℝ × Space) : Phase :=
  (b.2, Real.exp b.1 • field b.2)

/-- The disc with the two positive signs touches the rays. -/
theorem not_transverse_ray :
    ¬ Manifold.Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) (discInterior 1 1) ray := by
  intro h
  have h0 : field meetPoint.2 = meetVector := by
    rw [field, meetPoint_apply.2]
    ext i
    fin_cases i <;> norm_num [bend, meetVector]
  have h1 : discInterior 1 1 0 = ray meetPoint := by
    rw [discInterior_zero, lineRay, ray, h0, meetPoint_apply.2]
  have h2 := intersectionSign_discInterior_of_hasFDerivAt rfl (t := -3 / 2)
    (contDiff_field.differentiable (by simp) _).hasFDerivAt h0 fderiv_field
  rw [show (2 * (-3 / 2) + 3 : ℝ) = 0 by norm_num, sign_zero, SignType.coe_zero] at h2
  have h3 := h _ _ h1
  refine Manifold.intersectionSign_ne_zero_iff.2 ⟨h1, ?_, h3⟩ h2
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 h3

/-- The changed field, turned about the first axis. -/
def turnedField (q : Space) : Space :=
  axisTurn (field (axisTurn q))

/-- The rays over the turned directions. -/
def turnedRay (b : ℝ × Space) : Phase :=
  (b.2, Real.exp b.1 • turnedField b.2)

theorem phaseTurn_comp_turnedRay :
    phaseTurn.toDiffeomorph ∘ turnedRay = ray ∘ rayTurn.toDiffeomorph := by
  have h (q : Space) : axisTurn (axisTurn q) = q := by
    ext i
    fin_cases i <;> simp [axisTurn_apply]
  funext b
  refine Prod.ext rfl ?_
  show axisTurn (Real.exp b.1 • turnedField b.2) = Real.exp b.1 • field (axisTurn b.2)
  rw [map_smul, turnedField, h]

/-- The disc with the two negative signs touches the turned rays. -/
theorem not_transverse_turnedRay :
    ¬ Manifold.Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) (discInterior (-1) (-1))
      turnedRay := fun h => by
  have h1 := (Manifold.transverse_iff_of_diffeomorph (phaseTurn_comp_discInterior (-1) (-1))
    phaseTurn_comp_turnedRay).1 h
  rw [neg_neg] at h1
  exact not_transverse_ray h1

end TouchingRays
