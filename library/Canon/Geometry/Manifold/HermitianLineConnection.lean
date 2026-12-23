/-
Hermitian line bundles with unitary connection, by local frames and connection forms.
-/
import Canon.Manifold.DifferentialForm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Hermitian line bundles with unitary connection

A Hermitian line bundle with unitary connection over a manifold is given by its lines, a cover
with unit frames whose transition functions are smooth, and the real connection forms of the
frames: `∇ e = i θ ⊗ e`.

## Main definitions

* `Manifold.HermitianLineConnection`: such a bundle with connection.
* `Manifold.HermitianLineConnection.HasCurvature`: `i/2π` times the curvature is `w`.
* `Manifold.HermitianLineConnection.IsParallel`: parallel sections along curves.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A Hermitian line bundle `L` with a unitary connection `∇` over a manifold: its lines, unit
frames `e_i` over the sets of an open cover whose transition functions `⟪e_i, e_j⟫` are smooth,
and real one-forms `θ_i` with `∇ e_i = i θ_i ⊗ e_i`, so that on overlaps the transition function
`c` satisfies `dc = i (θ_j - θ_i) c`.

See more: standard notion (Hermitian line bundle with unitary connection)
See more: freed-classical-chern-simons p.22
Convention: the bundle is given by local frames; a frame and a form are read only on their open set, and the inner product is conjugate-linear in the first argument. -/
structure HermitianLineConnection where
  /-- The lines. -/
  Line : M → Type
  [normedAddCommGroup : ∀ x, NormedAddCommGroup (Line x)]
  [innerProductSpace : ∀ x, InnerProductSpace ℂ (Line x)]
  /-- They are lines. -/
  finrank_line : ∀ x, Module.finrank ℂ (Line x) = 1
  /-- The indices of the cover. -/
  Index : Type
  /-- The open sets of the cover. -/
  domain : Index → Set M
  /-- They are open. -/
  isOpen_domain : ∀ i, IsOpen (domain i)
  /-- They cover. -/
  exists_mem_domain : ∀ x, ∃ i, x ∈ domain i
  /-- The frames. -/
  frame : Index → ∀ x, Line x
  /-- They have norm one. -/
  norm_frame : ∀ i, ∀ x ∈ domain i, ‖frame i x‖ = 1
  /-- The transition functions are smooth. -/
  contMDiffOn_transition : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℂ) ∞
    (fun x => inner ℂ (frame i x) (frame j x)) (domain i ∩ domain j)
  /-- The connection forms. -/
  form : Index → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ
  /-- They are smooth. -/
  contDiffOn_form : ∀ i (x₀ : M), ContDiffOn ℝ ∞ (formInChartB I x₀ (form i))
    ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' domain i)
  /-- They change by the derivative of the transition functions. -/
  mfderiv_transition : ∀ i j, ∀ x ∈ domain i ∩ domain j, ∀ v : TangentSpace I x,
    (mfderiv I 𝓘(ℝ, ℂ) (fun y => inner ℂ (frame i y) (frame j y)) x v : ℂ) =
      Complex.I * ((form j x ![v] - form i x ![v] : ℝ) : ℂ) * inner ℂ (frame i x) (frame j x)

namespace HermitianLineConnection

variable {I M} (B : HermitianLineConnection I M)

instance (x : M) : NormedAddCommGroup (B.Line x) := B.normedAddCommGroup x

instance (x : M) : InnerProductSpace ℂ (B.Line x) := B.innerProductSpace x

/-- The curvature of the connection times `i/2π` is `w`: each connection form has `dθ = -2π w`.

See more: freed-classical-chern-simons p.22
See more: standard notion (curvature two-form of a unitary connection on a line bundle)
Convention: the curvature of `∇ e = i θ ⊗ e` is `i dθ`, and `i/2π` times it is `-dθ/2π`. -/
def HasCurvature (w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ i, ∀ x ∈ B.domain i, extDeriv I (B.form i) x = -((2 * Real.pi) • w x)

/-- A section along a curve is parallel: its coefficient in each frame satisfies
`c' = -i θ(γ') c`.

See more: standard notion (parallel transport in a line bundle)
Convention: the curves meant are differentiable; at a time where `γ` has no derivative its velocity is read as zero. -/
def IsParallel (γ : ℝ → M) (u : ∀ t, B.Line (γ t)) : Prop :=
  ∀ (t : ℝ) (i : B.Index), γ t ∈ B.domain i →
    HasDerivAt (fun s => inner ℂ (B.frame i (γ s)) (u s))
      (-Complex.I * (B.form i (γ t) ![mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)] : ℂ) *
        inner ℂ (B.frame i (γ t)) (u t)) t

end HermitianLineConnection

end Manifold
