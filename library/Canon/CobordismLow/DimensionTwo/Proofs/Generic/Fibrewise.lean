import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres

/-!
# Families smooth along fibres: restriction to fibres and to lines

## Main results

* `Canon.Bordism.IsSmoothAlongFibres.contDiff_fibre`: the restriction to a fibre is smooth.
* `Canon.Bordism.IsSmoothAlongFibres.lines`: a family smooth along planes is smooth along the lines
  of the first variable, continuously in the second and the parameter.
-/

open Set Canon.Bordism
open scoped ContDiff

namespace Canon.Bordism.IsSmoothAlongFibres

variable {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The restriction of a family to a whole fibre is smooth. -/
theorem contDiff_fibre {f : E × P → F} (hf : IsSmoothAlongFibres f univ) (p : P) :
    ContDiff ℝ ∞ fun e ↦ f (e, p) :=
  contDiff_iff_contDiffAt.2 fun e ↦ hf.1 (e, p) trivial

/-- A family smooth along the fibres `ℝ × ℝ` is smooth along the lines of the first variable. -/
theorem lines {f : (ℝ × ℝ) × P → ℝ} (hf : IsSmoothAlongFibres f univ) :
    IsSmoothAlongFibres (fun q : ℝ × ℝ × P ↦ f ((q.1, q.2.1), q.2.2)) univ :=
  IsSmoothAlongFibres.comp (f := fun q : ℝ × ℝ × P ↦ (q.1, q.2.1))
    (h := fun w : (ℝ × ℝ) × ℝ × P ↦ f (w.1, w.2.2)) (hf.pullback continuous_snd)
    (IsSmoothAlongFibres.of_contDiff_param (g := fun w : ℝ × ℝ ↦ w) contDiff_id
      (φ := fun z : ℝ × P ↦ z.1) continuous_fst univ) isOpen_univ
    (by simp) fun _ _ ↦ by simp

end Canon.Bordism.IsSmoothAlongFibres
