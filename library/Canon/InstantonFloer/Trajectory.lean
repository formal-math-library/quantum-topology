/-
Paths of pairs of forms on the cylinder over the complement of a link with an arc in the
3-sphere: their decay, and the linearised operator of a path of connections.
-/
import Canon.InstantonFloer.Perturbation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Group.Indicator

/-!
# Decaying sections on the cylinder and the linearised operator

A solution of the perturbed anti-self-duality equations on the cylinder `ℝ × (S³, K)` in temporal
gauge is a path `A : ℝ → connections` with `∂A/∂t = - * (F_A + ν_A)`, where `ν` is the variation
of the holonomy perturbation, and it approaches its two ends exponentially fast with all its
derivatives.  The linearised operator of a path of connections, with gauge fixing, is
`d/dt + K_{A(t)}` on paths of pairs of a 0-form and a 1-form, where `K` is the extended Hessian
of the perturbed functional; it acts on the smooth sections over the cylinder that decay
exponentially with all their derivatives.  The trajectories themselves are defined in
`Canon.InstantonFloer.Homology`, with the hypotheses that are made on them.

## Main definitions

* `SingularInstanton.timeDeriv`: the derivative in the time variable of a path of pairs of forms.
* `SingularInstanton.IsExpSmall`: the paths of pairs of forms that are exponentially small with
  all their derivatives.
* `SingularInstanton.sections`: the smooth exponentially decaying sections over the cylinder.
* `SingularInstanton.linearizedOperator`: the linearised operator `d/dt + K_{A(t)}` of a path.
-/

open scoped Quaternion ContDiff

noncomputable section

namespace SingularInstanton

/-- The derivative in the time variable of a path of pairs `(γ, b)` of a function and a 1-form,
taken pointwise on the unit quaternions. -/
def timeDeriv (u : PairPath) (t : ℝ) : Pair :=
  (fun x => deriv (fun s => (u s).1 x) t, fun a x => deriv (fun s => (u s).2 a x) t)

/-- The pair of forms that agrees with `w` on the set `V` and vanishes outside `V`. -/
def restrict (V : Set ℍ[ℝ]) (w : Pair) : Pair :=
  (V.indicator w.1, fun a => V.indicator (w.2 a))

/-- A path of pairs of forms is exponentially small on the set `S` of times, over the open subset
`V` of the sphere with the metric of Gram matrix `G` and the model connection `A₀`: for some
`δ > 0`, every time derivative of the path, and every iterate of the extended Hessian of `A₀` on
it, is bounded on `S × V` by a multiple of `exp(-δ |t|)` in the pointwise norm of `G`. -/
def IsExpSmall (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form) (S : Set ℝ) (u : PairPath) : Prop :=
  ∃ δ > 0, ∀ j l : ℕ, ∃ C : ℝ, ∀ t ∈ S, ∀ x ∈ V,
    pairNorm G ((extendedHessian G A₀)^[l] (timeDeriv^[j] u t)) x ≤ C * Real.exp (-δ * |t|)

/-- The smooth decaying sections over the cylinder `ℝ × V`: the paths `u` of pairs of a function
and a 1-form on the unit quaternions, with values in the imaginary quaternions and vanishing
outside `V`, that are smooth on `ℝ × V` and exponentially small on the whole line, with all
their derivatives. -/
def sections (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form) : Set PairPath :=
  {u | ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (u p.1).1 (‖p.2‖⁻¹ • p.2))
        {p | ‖p.2‖⁻¹ • p.2 ∈ V} ∧
      (∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (u p.1).2 a (‖p.2‖⁻¹ • p.2))
        {p | ‖p.2‖⁻¹ • p.2 ∈ V}) ∧
      (∀ t x, ((u t).1 x).re = 0 ∧ (x ∉ V → (u t).1 x = 0) ∧
        ∀ a, ((u t).2 a x).re = 0 ∧ (x ∉ V → (u t).2 a x = 0)) ∧
      IsExpSmall V G A₀ Set.univ u}

/-- The linearised operator `d/dt + K_{A(t)}` of the path `A` of connections, with gauge fixing:
it carries a path `u` of pairs of a function and a 1-form to the path
`t ↦ ∂u/∂t + K_{A(t)} u(t)`, restricted to `V`, where `K_B` is the extended Hessian at `B` of the
Chern-Simons functional perturbed by `f`.

On the cylinder in temporal gauge, a 1-form `γ dt + b` is the pair `(γ, b)` and a self-dual 2-form
is a 1-form on the 3-manifold, and the operator `(d⁺_A + DV̂) ⊕ -d*_A` becomes `d/dt + K_{A(t)}`
with the extended Hessian `K` of the perturbed functional. -/
def linearizedOperator (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ) (A : ℝ → Form) (u : PairPath)
    (t : ℝ) : Pair :=
  restrict V (timeDeriv u t + perturbedHessian V G f (A t) (u t))

end SingularInstanton
