/-
Orientations of the trajectories of the perturbed Chern-Simons flow from an almost complex
structure on the cylinder: the sign of a trajectory between two framed critical points.
-/
import Canon.InstantonFloer.Framing
import Canon.InstantonFloer.Trajectory
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The sign of a trajectory

A nowhere vanishing vector field `v` on the 3-sphere, of length one for the orbifold metric,
gives the cylinder `ℝ × S³` an almost complex structure with `J(∂/∂t) = v`.  On pairs `(γ, b)` of
a 0-form and a 1-form it acts by `I(γ, b) = (-b(v), γ v♭ + * (v♭ ∧ b))`, and the symbol of the
linearised operator `d/dt + K_B` is complex linear for `I`.  So `K_B` is joined to a complex
linear operator by the operators

`K^s_B = (1 - s/2) K_B - (s/2) I K_B I + s I`,  `0 ≤ s ≤ 1`.

For `s = 1` this is `K¹_B + I`, where `K¹_B = (K_B - I K_B I) / 2` is the complex linear part of
`K_B`, which is symmetric and commutes with the isometry `I`.  Since `K¹_B` may have a kernel, and
since the Hessian at a base point may have one, the operators act on sections with one weight
`exp(-ε t)`, `ε > 0` small, on the whole cylinder: they decay exponentially as `t → ∞` and grow
less than every exponential as `t → -∞`.  With one weight the indices of glued operators add.
No derivative of a section is bounded near the link, where the complex structure of a smooth
vector field is only Lipschitz on the branched double cover.
A critical point `β` is oriented by a framing of the operator `d/dt + K^{σ(t)}_β` on the cylinder,
which is complex linear at `-∞` and is the linearised operator of `β` at `+∞`.  For a trajectory
`A` from `α` to `β` of index one, the operator of `α` glued to the linearised operator of `A` is
joined, through operators `d/dt + K^{s(t)}_{B(t)}`, to the complex linear operator of `A` glued
to the operator of `β`; the kernel of the linearised operator of `A` is oriented by translation
and complex linear operators are oriented by their complex structure, and the sign of `A` is the
sign by which the framings of `α` and `β` then differ.

## Main definitions

* `SingularInstanton.complexStructure`: the complex structure `I` on pairs of forms.
* `SingularInstanton.pathOperator`: the operator `d/dt + K^{s(t)}_{B(t)}` of a path of
  connections `B` and of a function `s`.
* `SingularInstanton.weightedSections`: the sections on which the framed operators act.
* `SingularInstanton.evalForms`: the linear forms on sections given by evaluation at a point.
* `SingularInstanton.IsFlowLineSign`: the sign of a trajectory for framings of its two ends.
-/

open scoped Quaternion RealInnerProductSpace ContDiff

noncomputable section

namespace SingularInstanton

/-- The complex structure on pairs `(γ, b)` of a function and a 1-form that the vector field
`v = ∑ vₐ e_a` defines for the metric with Gram matrix `G`:
`I(γ, b) = (-b(v), γ v♭ + * (v♭ ∧ b))`, where `v♭ = ǧ(v, ·)` has the components `∑_d G_{ad} v_d`.
Its square is `-1` when `v` has length one. -/
def complexStructure (G : Gram) (v : Fin 3 → ℍ[ℝ] → ℝ) (u : Pair) : Pair :=
  (fun x => -∑ a, v a x • u.2 a x,
    fun a x => (∑ d, G x a d * v d x) • u.1 x +
      starTwo G (fun c y => (∑ d, G y (c + 1) d * v d y) • u.2 (c + 2) y -
        (∑ d, G y (c + 2) d * v d y) • u.2 (c + 1) y) a x)

/-- The operator `K^s_B = (1 - s/2) K_B - (s/2) I K_B I + s I` on pairs of forms, where `K_B` is
the extended Hessian at `B` of the Chern-Simons functional perturbed by `f` and `I` the complex
structure of the vector field `v`: it is `K_B` for `s = 0`, and for `s = 1` it is the complex
linear part of `K_B` plus `I`. -/
def deformedHessian (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ) (v : Fin 3 → ℍ[ℝ] → ℝ) (s : ℝ)
    (B : Form) (u : Pair) : Pair :=
  (1 - s / 2) • perturbedHessian V G f B u -
    (s / 2) • complexStructure G v (perturbedHessian V G f B (complexStructure G v u)) +
    s • complexStructure G v u

/-- The operator `d/dt + K^{s(t)}_{B(t)}` on paths of pairs of forms, for a path `B` of
connections and a real function `s` of the time: it carries `u` to
`t ↦ ∂u/∂t + K^{s(t)}_{B(t)} u(t)`, restricted to `V`. -/
def pathOperator (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ) (v : Fin 3 → ℍ[ℝ] → ℝ)
    (B : ℝ → Form) (s : ℝ → ℝ) (u : PairPath) (t : ℝ) : Pair :=
  restrict V (timeDeriv u t + deformedHessian V G f v (s t) (B t) (u t))

/-- The weighted sections over the cylinder `ℝ × V`: the paths `u` of pairs of a function and a
1-form with values in the imaginary quaternions, zero outside `V` and smooth on `ℝ × V`, whose
pointwise norm for the metric with Gram matrix `G` is bounded on `[0, ∞) × V` by a multiple of
`exp(-δ t)` for some `δ > 0`, and on `(-∞, 0] × V` by a multiple of `exp(η |t|)` for every
`η > 0`. -/
def weightedSections (V : Set ℍ[ℝ]) (G : Gram) : Set PairPath :=
  {u | ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (u p.1).1 (‖p.2‖⁻¹ • p.2))
        {p | ‖p.2‖⁻¹ • p.2 ∈ V} ∧
      (∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (u p.1).2 a (‖p.2‖⁻¹ • p.2))
        {p | ‖p.2‖⁻¹ • p.2 ∈ V}) ∧
      (∀ t x, ((u t).1 x).re = 0 ∧ (x ∉ V → (u t).1 x = 0) ∧
        ∀ a, ((u t).2 a x).re = 0 ∧ (x ∉ V → (u t).2 a x = 0)) ∧
      (∃ δ > 0, ∃ C : ℝ, ∀ t ≥ 0, ∀ x ∈ V, pairNorm G (u t) x ≤ C * Real.exp (-δ * t)) ∧
      ∀ η > 0, ∃ C : ℝ, ∀ t ≤ 0, ∀ x ∈ V, pairNorm G (u t) x ≤ C * Real.exp (-η * t)}

/-- The linear forms on paths of pairs of forms that evaluate at a point of the cylinder
`ℝ × V`: the form of the time `p.1`, the point `p.2` of `V` and the covector `w` sends `u` to
`⟨γ(p), w.1⟩ + ∑ₐ ⟨b_a(p), w.2 a⟩`, where `(γ, b) = u p.1`. -/
def evalForms (V : Set ℍ[ℝ]) : Set (PairPath → ℝ) :=
  {q | ∃ (p : ℝ × ℍ[ℝ]) (w : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])), p.2 ∈ V ∧
    q = fun u => ⟪(u p.1).1 p.2, w.1⟫ + ∑ a, ⟪(u p.1).2 a p.2, w.2 a⟫}

/-- The path `u` of pairs of forms moved by the time `c`: `t ↦ u (t - c)`. -/
def shift (c : ℝ) (u : PairPath) : PairPath := fun t => u (t - c)

/-- The path `u` of pairs of forms conjugated by the gauge transformation `g`: `t ↦ g⁻¹ u(t) g`. -/
def gaugeConj (g : ℍ[ℝ] → ℍ[ℝ]) (u : PairPath) : PairPath := fun t =>
  (fun x => (g x)⁻¹ * (u t).1 x * g x, fun a x => (g x)⁻¹ * (u t).2 a x * g x)

namespace Border

variable {U T : Type*}

/-- The border made of the unknowns and equations of `b` followed by those of `c`: its vectors
and functions are those of `b` and then those of `c`, and its matrix is block diagonal. -/
def append : Border U T → Border U T → Border U T
  | ⟨m, n, ψ, Q, M⟩, ⟨m', n', ψ', Q', M'⟩ =>
    ⟨m + m', n + n', Fin.append ψ ψ', fun u => Fin.append (Q u) (Q' u), Matrix.of fun i j =>
      Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j) (fun i₂ => Fin.addCases 0 (M' i₂) j) i⟩

/-- The border `b` carried along a map `e` of the targets and a map `e'` of the sources: its
vectors are the images under `e` of those of `b`, and its functions are those of `b` composed
with `e'`. -/
def transport (e : T → T) (e' : U → U) : Border U T → Border U T
  | ⟨m, n, ψ, Q, M⟩ => ⟨m, n, fun j => e (ψ j), fun u => Q (e' u), M⟩

/-- The border `b` is a complex framing of the map `D`, for the complex structure `J` and the
sets `U0`, `T0`, `Q0` of admitted unknowns, right-hand sides and forms: it is the real border of
a complex border whose functions are complex linear for `J` on `U0`, and it is a framing of
`D`. -/
def IsComplexFraming [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    (b : Border U T) (D : U → T) (J : U → U) (JT : T → T) (U0 : Set U) (T0 : Set T)
    (Q0 : Set (U → ℝ)) : Prop :=
  ∃ (k l : ℕ) (ψ : Fin k → T) (Q : U → Fin l → ℂ) (M : Matrix (Fin l) (Fin k) ℂ),
    b = ofComplex JT k l ψ Q M ∧ (∀ u ∈ U0, ∀ i, Q (J u) i = Complex.I * Q u i) ∧
      b.IsFraming D U0 T0 Q0

end Border

/-- The trajectory `A` of the perturbed Chern-Simons flow has the sign `σ` for the framing `fα`
of its starting point and the framing `fβ` of its end point.  Here `V` is the complement of the
link and the arc, `G` the Gram matrix of the metric, `f` the perturbation and `v` the vector
field of the complex structure.  The condition is that there are

* a framing `bA` of the linearised operator of `A` with no unknown and one equation, whose
  function is positive on the generator `∂A/∂t` of the translations, and
* a complex framing `c` of the complex linear operator `d/dt + K¹_{A(t)} + I`,

such that for all large `T` the border `bA` moved to the time `T`, followed by `fα` moved to the
time `-T`, is carried to the border `c` moved to `-T`, followed by `fβ` moved to `T`, with the
sign `σ` by transport along the operators `d/dt + K^{s_r(t)}_{A(t - T + 2rT)}`, `0 ≤ r ≤ 1`, where
`s_r(t) = s₀(t + T - 2rT)` for the transition function `s₀` that is `1` for `t ≤ -1` and `0` for
`t ≥ 0`.  The admitted sections are the weighted sections and the admitted forms the
evaluations at points.

Orientations are taken from the almost complex structure of the cylinder, as in the source's section
5.1 with the trivial subgroup of `H¹`; an orientation of a Fredholm operator is given by a framing,
the component of a trajectory is oriented by `∂A/∂t`, and the border of the trajectory is put before
that of its starting point. -/
def IsFlowLineSign (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ)
    (v : Fin 3 → ℍ[ℝ] → ℝ) (fα fβ : Border PairPath PairPath) (A : ℝ → Form) (σ : ℤ) :
    Prop :=
  ∃ bA c : Border PairPath PairPath,
    bA.m = 0 ∧ bA.n = 1 ∧
      bA.IsFraming (linearizedOperator V G f A) (weightedSections V G) (weightedSections V G) (evalForms V) ∧
      (∀ i, 0 < bA.Q (fun t => (0, fun a x => deriv (fun s => A s a x) t)) i) ∧
      c.IsComplexFraming (pathOperator V G f v A fun _ => 1)
        (fun u t => complexStructure G v (u t)) (fun u t => complexStructure G v (u t))
        (weightedSections V G) (weightedSections V G) (evalForms V) ∧
      ∃ T₀ : ℝ, ∀ T ≥ T₀,
        TransportSign
          (fun r => pathOperator V G f v (fun t => A (t - T + 2 * r * T))
            fun t => Real.smoothTransition (-(t + T - 2 * r * T)))
          (weightedSections V G) (weightedSections V G) (evalForms V)
          ((bA.transport (shift T) (shift (-T))).append (fα.transport (shift (-T)) (shift T)))
          ((c.transport (shift (-T)) (shift T)).append (fβ.transport (shift T) (shift (-T))))
          σ

end SingularInstanton
