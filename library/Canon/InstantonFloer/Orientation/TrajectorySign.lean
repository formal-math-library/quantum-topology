/-
The sign of a trajectory of the perturbed Chern-Simons flow between two framed critical points.
-/
import Canon.InstantonFloer.Orientation.SobolevSections
import Canon.Lemmas.InstantonFloer.PointwiseNorms

/-!
# The sign of a trajectory

A critical point `β` is oriented by a framing of the operator `d/dt + K^{s(t)}_β` on the cylinder,
which is complex linear at `-∞` and is the linearised operator of `β` at `+∞`.  For a trajectory
`A` from `α` to `β` of index one, the operator of `α` glued to the linearised operator of `A` is
joined, through operators `d/dt + K^{s(t)}_{B(t)}`, to the complex linear operator of `A` glued
to the operator of `β`; the kernel of the linearised operator of `A` is oriented by translation
and complex linear operators are oriented by their complex structure, and the sign of `A` is the
sign by which the framings of `α` and `β` then differ.

The operators act on the Sobolev spaces `exp(-ε t) L²₁` for a small weight `ε > 0`.

## Main definitions

* `SingularInstanton.cylinderData`: the data of these spaces.
* `SingularInstanton.transitionOperator`: the operator `d/dt + K^{s(t)}_{B(t)}` of a path of
  connections `B` and of a function `s`.
* `SingularInstanton.IsTrajectorySign`: the sign of a trajectory for framings of its two ends.
-/

open scoped Quaternion

noncomputable section

namespace SingularInstanton

/-- The data of the weighted spaces of pairs of a function and a 1-form over the cylinder `ℝ × V`,
for the metric with Gram matrix `G` on the sphere. -/
def cylinderData (V : Set ℍ[ℝ]) (G : Gram) : SobolevData where
  slice _ := V
  density _ x := Real.sqrt (G x).det
  density_nonneg _ _ := Real.sqrt_nonneg _
  norm u t := pairNorm G (u t)
  isPointwiseNorm_norm := exists_pairNorm_eq G
  valueNorm u t := pairNorm G (u t)
  isPointwiseNorm_valueNorm := exists_pairNorm_eq G

/-- The operator `d/dt + K^{s(t)}_{B(t)}` on paths of pairs of forms, for a path `B` of connections
and a function `s` of the time, where `K^s_B = (1 - s/2) K_B - (s/2) I K_B I` for the complex
structure `I` of the vector field `v`.  Where `s` is zero it is the linearised operator of the path
`B`, and where `s` is one it is the complex linear part of that operator. -/
def transitionOperator (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ) (v : Fin 3 → ℍ[ℝ] → ℝ)
    (B : ℝ → Form) (s : ℝ → ℝ) (u : PairPath) (t : ℝ) : Pair :=
  restrict V (timeDeriv u t + ((1 - s t / 2) • perturbedHessian V G f (B t) (u t) -
    (s t / 2) • complexStructure G v
      (perturbedHessian V G f (B t) (complexStructure G v (u t)))))

/-- The trajectory `A` of the perturbed Chern-Simons flow has the sign `σ` for the framing `fα`
of its starting point and the framing `fβ` of its end point.  Here `V` is the complement of the
link and the arc, `G` the Gram matrix of the metric, `f` the perturbation and `v` the vector field
of the complex structure.  The condition is that there are

* a framing `bA` of the linearised operator of `A` with no unknown and one equation, whose
  function is positive on the generator `∂A/∂t` of the translations, and
* a complex framing `c` of the complex linear operator `d/dt + K¹_{A(t)}`,

such that for each small weight and all large `T` the border `bA` moved to the time `T`, followed by
`fα` moved to the time `-T`, is carried to the border `c` moved to `-T`, followed by `fβ` moved to
`T`, with the sign `σ` by transport along the operators `d/dt + K^{s_r(t)}_{A(t - T + 2rT)}`,
`0 ≤ r ≤ 1`, where `s_r(t) = s₀(t + T - 2rT)` for the transition function `s₀` that is `1` for
`t ≤ -1` and `0` for `t ≥ 0`.

Orientations are taken from the almost complex structure of the cylinder, as in the source's section
5.1 with the trivial subgroup of `H¹`; an orientation of a Fredholm operator is given by a framing,
the component of a trajectory is oriented by `∂A/∂t`, and the border of the trajectory is put before
that of its starting point. -/
def IsTrajectorySign (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ)
    (v : Fin 3 → ℍ[ℝ] → ℝ) (fα fβ : Border PairPath PairPath) (A : ℝ → Form) (σ : ℤ) : Prop :=
  let S := cylinderData V G
  let I : PairPath → PairPath := fun u t => complexStructure G v (u t)
  ∃ bA c : Border PairPath PairPath,
    bA.m = 0 ∧ bA.n = 1 ∧ S.IsFraming (linearizedOperator V G f A) bA ∧
      (∀ i, 0 < bA.Q (fun t => (0, fun a x => deriv (fun s => A s a x) t)) i) ∧
      S.IsComplexFraming (transitionOperator V G f v A fun _ => 1) I I c ∧
      S.IsTransportSign
        (fun T r => transitionOperator V G f v (fun t => A (t - T + 2 * r * T))
          fun t => Real.smoothTransition (-(t + T - 2 * r * T)))
        (fun T => (bA.transport (shift T) (shift (-T))).append
          (fα.transport (shift (-T)) (shift T)))
        (fun T => (c.transport (shift (-T)) (shift T)).append
          (fβ.transport (shift T) (shift (-T)))) σ

end SingularInstanton
