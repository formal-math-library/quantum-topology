/-
A strong flattening of the octahedron of the Whitehead link.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.GluingFlattening
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Gluing

/-!
# A strong flattening of the four tetrahedra of the Whitehead link

The four tetrahedra of the octahedron have the shapes `i, -i, -i, i`. With the first integers
`-1, 0, 0, -1` and the second ones `0` their flattenings are strong; with all integers `0` they are
not, as the log-parameters round the axis add up to `2πi`.

## Main definitions and results

* `FiniteTypeFoundations.Whitehead.octFlattening`, `isStrongFlattening_octFlattening`.
* `FiniteTypeFoundations.Whitehead.not_isStrongFlattening_principal`.
-/

noncomputable section

open Complex RogersSheets StrongFlattening
open scoped Real

namespace FiniteTypeFoundations.Whitehead

/-- The shapes of the four tetrahedra. -/
def octShape : Fin 4 → ℂ :=
  ![I, -I, -I, I]

/-- The shapes avoid `0` and `1`. -/
theorem octShape_ne (t : Fin 4) : octShape t ≠ 0 ∧ octShape t ≠ 1 := by
  fin_cases t <;> simp [octShape, Complex.ext_iff]

/-- The flattenings `(i; -1, 0)`, `(-i; 0, 0)`, `(-i; 0, 0)`, `(i; -1, 0)`. -/
def octFlattening (t : Fin 4) : FlattenedBloch.Flattening :=
  ⟨⟨octShape t, octShape_ne t⟩, ![-1, 0, 0, -1] t, 0⟩

/-- The principal logarithms of `1 - i` and `1 + i`. -/
theorem log_one_sub_octShape :
    log (1 - I) = (Real.log 2 / 2 : ℝ) - (π / 4 : ℝ) * I ∧
      log (1 + I) = (Real.log 2 / 2 : ℝ) + (π / 4 : ℝ) * I := by
  have hn : Real.exp (Real.log 2 / 2) = √2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos]
    ring_nf
  have hπ := Real.pi_pos
  generalize Real.log 2 / 2 = L at hn ⊢
  have key : ∀ θ : ℝ, -π < θ → θ ≤ π →
      log (exp ((L : ℂ) + θ * I)) = (L : ℂ) + θ * I := fun θ h h' =>
    log_exp (by simpa using h) (by simpa using h')
  have hs : √2 * (√2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]
    norm_num
  constructor
  · rw [sub_eq_add_neg, sub_eq_add_neg (L : ℂ),
      ← neg_mul ((π / 4 : ℝ) : ℂ) I, ← ofReal_neg, ← key _ (by linarith) (by linarith)]
    congr 1
    apply Complex.ext <;> simp [exp_re, exp_im, hn, hs]
  · rw [← key _ (by linarith) (by linarith)]
    congr 1
    apply Complex.ext <;> simp [exp_re, exp_im, hn, hs]

/-- The potentials of the corners. -/
def octPotential (t a : Fin 4) : ℂ :=
  ((![![0, 1, 0, -1], ![1, 2, 0, 1], ![2, 1, 1, 0], ![1, 0, -1, 0]] : Fin 4 → Fin 4 → ℤ) t a) *
    (π / 2) * I

/-- **The flattenings are strong.** -/
theorem isStrongFlattening_octFlattening :
    FlattenedBloch.IsStrongFlattening octGluing octSign octFlattening := by
  refine isStrongFlattening_of_potentials isOrientation_octSign octPotential ![1, -1, -1, -1]
    (fun t => by fin_cases t <;> simp) ?_ ?_
  · rintro ⟨t, i⟩ k
    fin_cases t <;> fin_cases i <;> fin_cases k <;>
      simp [octPartner, octPotential, octFlattening, octShape, pair, pairLog, flatFst, flatSnd,
        Fin.succAbove, log_one_sub_octShape.1, log_one_sub_octShape.2, Complex.log_I,
        Complex.log_neg_I, sub_neg_eq_add] <;>
      ring
  · rintro ⟨t, i⟩
    fin_cases t <;> fin_cases i <;>
      simp [octPartner, octFlattening, sideSign]

/-- **With all integers zero the flattenings are not strong.** -/
theorem not_isStrongFlattening_principal (F : Fin 4 → FlattenedBloch.Flattening)
    (hz : ∀ t, (F t).z.1 = ![I, -I, -I, I] t) (hp : ∀ t, (F t).p = 0) :
    ¬ FlattenedBloch.IsStrongFlattening octGluing octSign F := by
  intro h
  have hc : octGluing.IsLinkCurve
      (![(0, 2, 3), (1, 3, 2), (2, 3, 2), (3, 2, 3)] : Fin 4 → Fin 4 × Fin 4 × Fin 4)
      fun _ => 0 := by
    refine ⟨fun k => ?_, fun k => ⟨?_, 0, ?_, ?_⟩⟩ <;> revert k <;> decide
  have h0 := h.2.2.1 3 _ _ hc
  have hs : OrderedGluing.cornerSign 1 0 2 3 = 1 ∧ OrderedGluing.cornerSign (-1) 0 3 2 = 1 := by
    decide
  have hf : OrderedGluing.fourth 0 2 3 = 1 ∧ OrderedGluing.fourth 0 3 2 = 1 := by decide
  simp [Fin.sum_univ_four, hs, hf, octSign,
    FlattenedBloch.Flattening.edgeParam, FlattenedBloch.edgePair,
    FlattenedBloch.Flattening.logParam, hz, hp] at h0
  have h1 := congrArg Complex.im h0
  simp [Complex.log_I, Complex.log_neg_I] at h1
  have := Real.pi_pos
  linarith

end FiniteTypeFoundations.Whitehead

end
