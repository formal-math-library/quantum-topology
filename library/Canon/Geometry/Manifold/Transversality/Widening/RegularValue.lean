import Canon.Geometry.Manifold.Transversality
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.ContMDiff.Basic

open scoped Manifold ContDiff

namespace Manifold.TransversalityWidening

/-- The absolute value `ℝ → ℝ` has `1` as a regular value in the sense of
`Manifold.IsRegularValue`: at each point of the fibre `{1, -1}` it is differentiable with
surjective differential. Not degenerate: the fibre is not empty (`|1| = 1`).
Original citation: Milnor, Stasheff, Characteristic Classes, §18.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §5.10; Druţu–Kapovich,
Geometric Group Theory; Bär, Differential Geometry.
Catalogue: ht-def-regular-value-transversality. -/
theorem isRegularValue_abs_one :
    IsRegularValue 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => |x|) 1 := by
  intro x hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  refine ⟨mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_abs hx0), ?_⟩
  rw [mfderiv_eq_fderiv, (hasDerivAt_abs hx0).hasFDerivAt.fderiv]
  have hs : (SignType.sign x : ℝ) ≠ 0 := by
    rcases hx0.lt_or_gt with h | h
    · rw [sign_neg h]
      norm_num
    · rw [sign_pos h]
      norm_num
  change Function.Surjective
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (SignType.sign x : ℝ) : ℝ → ℝ)
  intro t
  refine ⟨t / (SignType.sign x : ℝ), ?_⟩
  simp [hs]

/-- The fibre of the absolute value over `1` is not empty: the regular value above is not one
by an empty fibre.
Original citation: Milnor, Stasheff, Characteristic Classes, §18.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §5.10; Druţu–Kapovich,
Geometric Group Theory; Bär, Differential Geometry.
Catalogue: ht-def-regular-value-transversality. -/
theorem abs_fibre_one_nonempty : ∃ x : ℝ, |x| = 1 ∧ x ≠ 1 :=
  ⟨-1, by norm_num, by norm_num⟩

/-- The usual standing assumption fails of the absolute value: it is not a smooth map
`ℝ → ℝ` (not even differentiable at `0`).
Original citation: Milnor, Stasheff, Characteristic Classes, §18.
See more: Robbin–Salamon, Introduction to Differential Topology, Definition 1.1.18; Friedl, Algebraic
topology I-VI; Druţu–Kapovich, Geometric Group Theory.
Catalogue: ht-def-regular-value-transversality. -/
theorem not_contMDiff_abs :
    ¬ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => |x|) := by
  intro h
  exact not_differentiableAt_abs_zero
    (mdifferentiableAt_iff_differentiableAt.1 (h.mdifferentiableAt (by simp)))

/-- The standard case: `id : ℝ → ℝ` is a smooth map of smooth manifolds of finite dimension, and
every `y : ℝ` is a regular value of it (its differential is the identity).
Original citation: Milnor, Stasheff, Characteristic Classes, §18.
See more: Robbin–Salamon, Introduction to Differential Topology, Definition 1.1.18; Friedl, Algebraic
topology I-VI; Druţu–Kapovich, Geometric Group Theory.
Catalogue: ht-def-regular-value-transversality. -/
theorem contMDiff_id_and_isRegularValue_id (y : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) ∧ IsRegularValue 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id y := by
  refine ⟨contMDiff_id, fun x _ => ⟨mdifferentiableAt_id, ?_⟩⟩
  rw [mfderiv_id]
  exact fun z => ⟨z, rfl⟩

end Manifold.TransversalityWidening
