/-
Paths of totally real subspaces, the change of their argument and the angles between two of them.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Paths of totally real subspaces

## Main definitions

* `FloerAnalysis.IsTotallyReal F`: the real subspace `F` of `ℂ^d` is totally real of dimension `d`.
* `FloerAnalysis.IsTotallyRealPath F`: `F` is a smooth path of such subspaces.
* `FloerAnalysis.IsArgumentChange F a`: `a` is the total change of the argument of the determinant
  of a real basis along the path `F`.
* `FloerAnalysis.HasAngles G₀ G₁ θ`: the two subspaces make the angles `θ`.
* `FloerAnalysis.HasEndAngles F₀ F₁ l θ`: the two paths meet with the angles `θ` at the end `l`.
-/

open scoped ContDiff Topology
open Filter Set Module

noncomputable section

namespace FloerAnalysis

variable {d : ℕ}

/-- The real subspace `F` of `ℂ^d` is totally real of maximal dimension: it has dimension `d` and
contains no vector `v ≠ 0` with `i v` in it.

See more: ozsvath-szabo-holomorphic-disks p.27 -/
def IsTotallyReal (F : Submodule ℝ (Fin d → ℂ)) : Prop :=
  finrank ℝ F = d ∧ ∀ v ∈ F, Complex.I • v ∈ F → v = 0

/-- The family `F t`, `t ∈ ℝ`, is a smooth path of totally real `d`-dimensional subspaces of
`ℂ^d`: each is totally real, and `d` smooth vector valued functions of `t` span `F t` over the
reals at every `t`.  These functions form a basis at every `t`, the dimension being `d`.

See more: ozsvath-szabo-holomorphic-disks p.27
Convention: paths are given on the whole line, and a path is smooth when one smooth frame spans it. -/
def IsTotallyRealPath (F : ℝ → Submodule ℝ (Fin d → ℂ)) : Prop :=
  (∀ t, IsTotallyReal (F t)) ∧ ∃ e : ℝ → Fin d → Fin d → ℂ,
    ContDiff ℝ ∞ e ∧ ∀ t, Submodule.span ℝ (range (e t)) = F t

/-- The real number `a` is the total change along `t` of the argument of the determinant of a real
basis of `F t`: for some continuous choice of `d` vectors spanning `F t` over the reals and some
continuous argument `φ` of their determinant, `φ` has limits at the two ends, and `a` is the limit
at `t → +∞` less the limit at `t → -∞`.  The change is signed and is not reduced modulo `π`.

See more: standard textbooks -/
def IsArgumentChange (F : ℝ → Submodule ℝ (Fin d → ℂ)) (a : ℝ) : Prop :=
  ∃ (e : ℝ → Fin d → Fin d → ℂ) (φ : ℝ → ℝ), Continuous e ∧ Continuous φ ∧
    (∀ t, Submodule.span ℝ (range (e t)) = F t ∧
      ∃ r : ℝ, 0 < r ∧ (Matrix.of (e t)).det = r * Complex.exp (φ t * Complex.I)) ∧
    ∃ b c : ℝ, Tendsto φ atTop (𝓝 b) ∧ Tendsto φ atBot (𝓝 c) ∧ a = b - c

/-- The subspaces `G₀` and `G₁` of `ℂ^d` make the angles `θ`: these lie strictly between `0` and
`π`, and some complex basis `e` of `ℂ^d` spans `G₀` over the reals, the vectors `e^{iθ_k} e_k`
spanning `G₁`.  Both subspaces are then totally real and they meet in zero alone.

See more: standard textbooks
Convention: angles are measured from `G₀` to `G₁` and lie in `(0, π)`; a transverse pair that is not diagonal up to phases in some complex basis has no angles. -/
def HasAngles (G₀ G₁ : Submodule ℝ (Fin d → ℂ)) (θ : Fin d → ℝ) : Prop :=
  (∀ k, θ k ∈ Ioo 0 Real.pi) ∧ ∃ e : Basis (Fin d) ℂ (Fin d → ℂ),
    G₀ = Submodule.span ℝ (range e) ∧
      G₁ = Submodule.span ℝ (range fun k => Complex.exp (θ k * Complex.I) • e k)

/-- At the end `l` of the line the two paths have the angles `θ`: near the end both paths are
constant, and their values make the angles `θ`.

See more: standard textbooks
Convention: angles are measured from `F₀` to `F₁` and lie in `(0, π)`; the end is `atTop` for `t → +∞` and `atBot` for `t → -∞`; the paths are constant near the end, as the index theorem on the strip takes them, and paths that merely converge have no angles here. -/
def HasEndAngles (F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)) (l : Filter ℝ) (θ : Fin d → ℝ) : Prop :=
  ∃ G₀ G₁ : Submodule ℝ (Fin d → ℂ), HasAngles G₀ G₁ θ ∧ ∀ᶠ t in l, F₀ t = G₀ ∧ F₁ t = G₁

/-- Having angles at an end, in terms of one basis serving all parameters near that end. -/
theorem hasEndAngles_iff {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)} {l : Filter ℝ} {θ : Fin d → ℝ} :
    HasEndAngles F₀ F₁ l θ ↔ (∀ k, θ k ∈ Ioo 0 Real.pi) ∧
      ∃ e : Basis (Fin d) ℂ (Fin d → ℂ), ∀ᶠ t in l, F₀ t = Submodule.span ℝ (range e) ∧
        F₁ t = Submodule.span ℝ (range fun k => Complex.exp (θ k * Complex.I) • e k) :=
  ⟨fun ⟨_, _, ⟨hr, e, h0, h1⟩, h⟩ => ⟨hr, e, h.mono fun _ ht => ⟨ht.1.trans h0, ht.2.trans h1⟩⟩,
    fun ⟨hr, e, h⟩ => ⟨_, _, ⟨hr, e, rfl, rfl⟩, h⟩⟩

end FloerAnalysis
