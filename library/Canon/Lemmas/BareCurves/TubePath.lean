/-
Lemmas only: paths of almost complex structures from flat structures to the structure of a tube.
-/
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.BareCurves.ScaledTube

/-!
# Paths to the structure of a tube

In the cotangent bundle of three-space the curves between the zero section and the shifted conormal
of a knot are counted along a path of almost complex structures, from a flat structure to that of a
tube near the knot.

## Main definitions

* `BareCurves.IsTubePath`: the paths.

This file contains definitions for lemmas only.
-/

open KnotContact Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The almost complex structures `J t`, for `0 ≤ t ≤ 1`, are **a path to the structure of a tube**,
on which the curves of area at most `A` are confined.  At the start `J` is flat for `|y| ≥ h`, with
the slope `κ |y|`, and the curves lie in the part with `|x| ≤ r + 1 / κ`, `|y| > 2 h`.  At the end
they lie in `V`, where `J` is the structure of a tube of radius `δ`, with scaled fibres. -/
structure IsTubePath (K : SpaceKnot) (b g : ℝ → ℝ) (N N' : ℝ → Space) (φ : ℝ → ℝ) (K₁ : SpaceKnot)
    (β r κ h A s δ : ℝ) (J : ℝ → EndoField Phase Phase) (V : Set Phase) : Prop where
  isSmoothFamily : ∀ t, IsSmoothFamily J t
  isTamed : ∀ t, phase.IsTamed (J t)
  exists_isRealVolumeForm : ∃ Ω : ℝ → ∀ q : Phase, TangentSpace 𝓘(ℝ, Phase) q [⋀^Fin 3]→L[ℝ] ℂ,
    ∀ t, IsRealVolumeForm (J t) (phaseBrane K b g N N') (Ω t)
  eq_slopeStructure : ∀ q, h ≤ ‖q.2‖ → J 0 q = slopeStructure (κ * ‖q.2‖)
  scale_pos : 0 < s
  isTubeRadius : IsTubeRadius K₁ (N ∘ φ) (N' ∘ φ) δ
  isOpen : IsOpen V
  isTubeStructure : IsTubeStructure K₁ (N ∘ φ) (N' ∘ φ) s δ (J 1) V
  mem : ∀ t, ∀ y : Space, ‖y‖ ≤ 4 * β / ‖deriv (K₁ 0) t‖ → (K₁ 0 t, y) ∈ V
  exists_isCompact : ∃ K₀ : Set Phase, IsCompact K₀ ∧ ∃ ε > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
    ∀ (u : BareMap (range (phaseBrane K b g N N'))) (J' : u.carrier → EndoField Phase Phase),
      (∀ p, IsWithin phase (J t) ε (u.toFun p) (J' p (u.toFun p)) (J t (u.toFun p))) →
      u.IsHolomorphic J' → area u phase ≤ A → ∀ p, u.toFun p ∈ K₀ ∧
        (t = 0 → ‖(u.toFun p).1‖ ≤ r + 1 / κ ∧ 2 * h < ‖(u.toFun p).2‖) ∧
        (t = 1 → u.toFun p ∈ V)

end BareCurves
