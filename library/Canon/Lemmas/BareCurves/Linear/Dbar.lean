/-
The Cauchy-Riemann operators on functions on a Riemann surface with boundary.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign

/-!
# Cauchy-Riemann operators on functions

On a Riemann surface with boundary the functions with values in `ℂ ^ n` that are real on the
boundary are the sections of the trivial bundle with its real boundary condition.  The operators
`w ↦ dw + i dw ∘ i + A w` carry them to antilinear forms.

## Main definitions

* `BareCurves.dbar`: the operator `w ↦ dw + i dw ∘ i`.
* `BareCurves.realFunctions`, `BareCurves.antilinearForms`: the functions and the forms.
* `BareCurves.potentials`: the terms of order zero.
-/

open Set SkeinCount
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ}

/-- The complex antilinear part of the differential of `w`, times two. -/
def dbar (w : S → Fin n → ℂ) (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
  let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) w p
  d + Complex.I • d.comp turn

variable (S n) in
/-- The smooth functions that are real on the boundary. -/
def realFunctions : Submodule ℝ (S → Fin n → ℂ) where
  carrier := {w | ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ w ∧
    ∀ p ∈ (𝓡∂ 2).boundary S, ∀ k, (w p k).im = 0}
  add_mem' h h' := ⟨h.1.add h'.1, fun p hp k => by simp [h.2 p hp k, h'.2 p hp k]⟩
  zero_mem' := ⟨contMDiff_const, fun _ _ _ => rfl⟩
  smul_mem' a w h :=
    ⟨(contDiff_const_smul a).contMDiff.comp h.1, fun p hp k => by simp [h.2 p hp k]⟩

variable [IsManifold (𝓡∂ 2) ∞ S]

variable (S n) in
/-- The smooth complex antilinear forms. -/
def antilinearForms : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)) where
  carrier := {f | ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, Fin n → ℂ) ∞
      (fun v : TangentBundle (𝓡∂ 2) S => f v.1 v.2) ∧
    ∀ p v, f p (turn v) = -Complex.I • f p v}
  add_mem' h h' := ⟨h.1.add h'.1, fun p v => by
    simp [h.2 p v, h'.2 p v]⟩
  zero_mem' := ⟨contMDiff_const, fun _ _ => by simp⟩
  smul_mem' a f h := ⟨(contDiff_const_smul a).contMDiff.comp h.1, fun p v => by
    simp [h.2 p v, smul_comm a]⟩

variable (S n) in
/-- The smooth terms of order zero. -/
def potentials :
    Submodule ℝ (S → (Fin n → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)) where
  carrier := {A | ∀ z, (fun p => A p z) ∈ antilinearForms S n}
  add_mem' h h' z := (antilinearForms S n).add_mem (h z) (h' z)
  zero_mem' _ := (antilinearForms S n).zero_mem
  smul_mem' a _ h z := (antilinearForms S n).smul_mem a (h z)

end BareCurves

end
