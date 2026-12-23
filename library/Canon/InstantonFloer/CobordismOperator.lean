/-
Connections over the cylinder `ℝ × S³` that are singular along a surface: the perturbed
anti-self-duality equations and their linearisation with gauge fixing.
-/
import Canon.InstantonFloer.Orientation

/-!
# The anti-self-duality equations over `ℝ × S³` with a singular surface

A cobordism between two links of the 3-sphere is a surface `S` in `ℝ × S³` that is a cylinder
over the first link for `t ≤ 0` and over the second one for `t ≥ 1`.  The 4-manifold `ℝ × S³` is
framed by `∂/∂t` and the left-invariant vector fields `e₁`, `e₂`, `e₃` of the sphere of unit
quaternions, and it is oriented by this frame.  A 1-form `γ dt + b` is a path `t ↦ (γ(t), b(t))`
of pairs of a function and a 1-form on the sphere; a 2-form is `dt ∧ E + β` for a path `E` of
1-forms, its electric part, and a path `β` of 2-forms on the sphere, its magnetic part; a
self-dual 2-form is determined by its electric part.  A metric is given by its Gram matrix in
the frame, a field of `4 × 4` matrices, and it need not be a product.

A connection `d + c dt + B` on the trivial `SU(2)` bundle over the complement of the surface and
of the cylinder over an arc is the path `t ↦ (c(t), B(t))`.  This file writes, in these terms,
the perturbed anti-self-duality equations `F_A⁺ + V̂(A) = 0` with the perturbation carried by the
two ends, the linearised operator `D_A = (-d_A^*, d_A⁺ + DV̂)`, and the connections and sections
on which they act.  The orientation of the solutions is in `Canon.InstantonFloer.CobordismSign`.

## Main definitions

* `SingularInstanton.Gram4`: Gram matrices of metrics on `ℝ × S³`.
* `SingularInstanton.selfDualPart`: the electric part of `ω + * ω`.
* `SingularInstanton.endPerturbation`: the perturbation term of the two ends.
* `SingularInstanton.cobordismOperator`: the linearised operator with gauge fixing.
* `SingularInstanton.cobordismSections`, `SingularInstanton.cobordismTargets`: the sections on
  which it acts and those in which it takes its values.
* `SingularInstanton.IsCobordismInstanton`: the solutions of the perturbed equations between
  two connections of the ends.
* `SingularInstanton.symbolMatrix`: the symbol of the operator on `dt`.
-/

open scoped Quaternion ContDiff RealInnerProductSpace

noncomputable section

namespace SingularInstanton

/-- A field of `4 × 4` real matrices on `ℝ × S³`: the Gram matrix `G_{μν} = g(E_μ, E_ν)` of a
Riemannian metric `g` in the frame `E₀ = ∂/∂t`, `E₁ = e₁`, `E₂ = e₂`, `E₃ = e₃`, at the time `t`
and the unit quaternion `x`.  Also an endomorphism field of the tangent bundle, given by its
matrix in this frame. -/
abbrev Gram4 : Type := ℝ → ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ

/-- The Gram matrix of the product metric `dt² + g`, for the Gram matrix `G` of a metric `g` on
the sphere. -/
def productGram (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    Fin.cases (Fin.cases (1 : ℝ) (fun _ => 0) ν) (fun k => Fin.cases (0 : ℝ) (fun l => G k l) ν) μ

/-- The electric part of the covariant exterior derivative `d_A u` of the 1-form
`u = γ dt + b` for the connection `A = c dt + B`: the path of 1-forms with components
`(d_A u)(∂/∂t, e_k) = ∂b_k/∂t + [c, b_k] - (d_B γ)_k`.  The magnetic part is `d_B b`. -/
def electric (A u : PairPath) (t : ℝ) : Form := fun k x =>
  deriv (fun s => (u s).2 k x) t + ⁅(A t).1 x, (u t).2 k x⁆ - covDeriv (A t).2 (u t).1 k x

/-- The electric part of the curvature of the connection `A = c dt + B`: the path of 1-forms
with components `F_A(∂/∂t, e_k) = ∂B_k/∂t - (d_B c)_k`.  The magnetic part is the curvature
`F_B` of the connection `B(t)` on the sphere. -/
def curvatureElectric (A : PairPath) (t : ℝ) : Form := fun k x =>
  deriv (fun s => (A s).2 k x) t - covDeriv (A t).2 (A t).1 k x

/-- The electric part of the Hodge star of a 2-form at a point, for the metric with Gram matrix
`G` there and the orientation of the frame `(∂/∂t, e₁, e₂, e₃)`.  The 2-form is `dt ∧ E + β`
with `E_l = ω(∂/∂t, e_l)` and `β_l = ω(e_{l+1}, e_{l+2})`, and the value is
`(* ω)(∂/∂t, e_k) = √(det G) ω^{k+1, k+2}`, where the indices of `ω` are raised by the inverse
of `G`.  For a product metric `dt² + g` this is the Hodge star `* β` of the sphere. -/
def starElectric (G : Matrix (Fin 4) (Fin 4) ℝ) (E β : Fin 3 → ℍ[ℝ]) (k : Fin 3) : ℍ[ℝ] :=
  Real.sqrt G.det • ∑ l : Fin 3,
    ((G⁻¹ (k + 1).succ 0 * G⁻¹ (k + 2).succ l.succ -
        G⁻¹ (k + 1).succ l.succ * G⁻¹ (k + 2).succ 0) • E l +
      (G⁻¹ (k + 1).succ (l + 1).succ * G⁻¹ (k + 2).succ (l + 2).succ -
        G⁻¹ (k + 1).succ (l + 2).succ * G⁻¹ (k + 2).succ (l + 1).succ) • β l)

/-- Twice the self-dual part of the 2-form `ω = dt ∧ E + β`, given through its electric part:
the path of 1-forms with components `(ω + * ω)(∂/∂t, e_k)`.  The 2-form `ω` is anti-self-dual
exactly when this vanishes. -/
def selfDualPart (G : Gram4) (E β : ℝ → Form) (t : ℝ) : Form := fun k x =>
  E t k x + starElectric (G t x) (fun l => E t l x) (fun l => β t l x) k

/-- The cut-off function of a cylindrical end `[0, ∞)`: it is `0` on `[0, 1/2]` and `1` on
`[1, ∞)`. -/
def endCutoff (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1)

/-- The bump function of the collar `[0, 1]` of a cylindrical end: it is positive on
`(1/4, 3/4)` and `0` elsewhere. -/
def endBump (s : ℝ) : ℝ := Real.smoothTransition (4 * s - 1) * Real.smoothTransition (3 - 4 * s)

/-- The perturbation term of the anti-self-duality equations on the cobordism at the time `t`,
as a 1-form on the sphere depending on the connection `B` of the slice.  On the incoming end
`t ≤ 0`, with the complement `V₁` of the first link and its arc, the metric `G₁`, the
perturbation `f₁` of the end and a secondary perturbation `f₁'`, it is
`φ(-t) * ν_B(f₁) + ψ(-t) * ν_B(f₁')` for the cut-off function `φ` and the bump function `ψ`,
where `* ν_B(f)` is the gradient of `f`; on the outgoing end `t ≥ 1` it is
`φ(t - 1) * ν_B(f₀) + ψ(t - 1) * ν_B(f₀')`; in between it is `0`.  So the perturbation is that
of the end for `t ≤ -1` and for `t ≥ 2`, and the secondary perturbations act in the collars
`-1 ≤ t ≤ 0` and `1 ≤ t ≤ 2` only. -/
def endPerturbation (V₁ V₀ : Set ℍ[ℝ]) (G₁ G₀ : Gram) (f₁ f₁' f₀ f₀' : Form → ℝ) (t : ℝ)
    (B : Form) : Form :=
  if t ≤ 0 then
    starTwo G₁ (endCutoff (-t) • variation V₁ f₁ B + endBump (-t) • variation V₁ f₁' B)
  else if 1 ≤ t then
    starTwo G₀ (endCutoff (t - 1) • variation V₀ f₀ B + endBump (t - 1) • variation V₀ f₀' B)
  else 0

/-- The vector field dual to the 1-form `u = γ dt + b` for the metric with Gram matrix `G`,
multiplied by the volume density: the component `√(det G) ∑_ν (G⁻¹)_{μν} u_ν` along the frame
vector `E_μ`. -/
def raise (G : Gram4) (u : PairPath) (μ : Fin 4) (t : ℝ) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  Real.sqrt (G t x).det •
    ((G t x)⁻¹ μ 0 • (u t).1 x + ∑ l : Fin 3, (G t x)⁻¹ μ l.succ • (u t).2 l x)

/-- The covariant divergence `-d_A^* u` of the 1-form `u = γ dt + b` for the metric with Gram
matrix `G` and the connection `A = c dt + B`:
`(det G)^(-1/2) ∑_μ ∇_μ (√(det G) (G⁻¹ u)_μ)`, where `∇₀ = ∂/∂t + [c, ·]` and
`∇_k = e_k + [B_k, ·]`. -/
def divergence (G : Gram4) (A u : PairPath) (t : ℝ) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  (Real.sqrt (G t x).det)⁻¹ •
    (deriv (fun s => raise G u 0 s x) t + ⁅(A t).1 x, raise G u 0 t x⁆ +
      ∑ k : Fin 3, (frameDeriv k (raise G u k.succ t) x + ⁅(A t).2 k x, raise G u k.succ t x⁆))

/-- The linearised operator with gauge fixing of the perturbed anti-self-duality equations at
the connection `A = c dt + B` over the cobordism, `D_A u = (-d_A^* u, 2 (d_A u)⁺ + DV̂_A(u))`.
Here `W t` is the complement of the singular set in the slice at the time `t`, `G` the Gram
matrix of the metric and `P t B` the perturbation term of the slice at the time `t`.  The
operator carries a 1-form `u = γ dt + b`, a path of pairs, to the path of pairs whose function is
the covariant divergence of `u` and whose 1-form is the electric part of twice the self-dual
part of `d_A u` plus the derivative of the perturbation term in the direction `b`; the value is
restricted to `W t`.  For a product metric and `c = 0` it is `d/dt + K_{B(t)}`, the operator
`SingularInstanton.linearizedOperator` of a path of connections on the sphere. -/
def cobordismOperator (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (A u : PairPath) :
    PairPath := fun t =>
  restrict (W t) (divergence G A u t, fun k x =>
    selfDualPart G (electric A u) (fun s => covCurl (A s).2 (u s).2) t k x +
      deriv (fun s : ℝ => P t ((A t).2 + s • (u t).2) k x) 0)

/-- The pointwise norm of the 1-form `u = γ dt + b` for the metric with Gram matrix `G`: the
square root of `∑_{μ,ν} (G⁻¹)_{μν} ⟨u_μ, u_ν⟩`. -/
def formNorm (G : Gram4) (u : PairPath) (t : ℝ) (x : ℍ[ℝ]) : ℝ :=
  Real.sqrt ((G t x)⁻¹ 0 0 * ‖(u t).1 x‖ ^ 2 +
    2 * ∑ l : Fin 3, (G t x)⁻¹ 0 l.succ * ⟪(u t).1 x, (u t).2 l x⟫ +
    ∑ k : Fin 3, ∑ l : Fin 3, (G t x)⁻¹ k.succ l.succ * ⟪(u t).2 k x, (u t).2 l x⟫)

/-- The pointwise norm of a pair `(h, ω)` of a function and a self-dual 2-form, for the metric
with Gram matrix `G`; the 2-form is given by its electric part `E_k = ω(∂/∂t, e_k)`, and its
square norm is `2 ∑_{k,l} (G⁻¹)_{kl} ⟨E_k, E_l⟩ / G₀₀`. -/
def selfDualNorm (G : Gram4) (w : PairPath) (t : ℝ) (x : ℍ[ℝ]) : ℝ :=
  Real.sqrt (‖(w t).1 x‖ ^ 2 +
    2 * (∑ k : Fin 3, ∑ l : Fin 3, (G t x)⁻¹ k.succ l.succ * ⟪(w t).2 k x, (w t).2 l x⟫) /
      G t x 0 0)

/-- The path `u` of pairs of forms is a smooth section over the open subset `{(t, x) : x ∈ W t}`
of `ℝ × S³`: its components are smooth there, they have values in the imaginary quaternions,
and they vanish outside this set. -/
def IsSmoothSection (W : ℝ → Set ℍ[ℝ]) (u : PairPath) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (u p.1).1 (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1} ∧
    (∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (u p.1).2 a (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1}) ∧
    ∀ t x, ((u t).1 x).re = 0 ∧ (x ∉ W t → (u t).1 x = 0) ∧
      ∀ a, ((u t).2 a x).re = 0 ∧ (x ∉ W t → (u t).2 a x = 0)

/-- The path `u` decays at both ends in the pointwise norm `N`: for some `δ > 0` and some `C`,
`N u t x ≤ C exp(-δ |t|)` for all times `t` and all `x` in `W t`.  In particular `N u` is
bounded. -/
def IsDecaying (W : ℝ → Set ℍ[ℝ]) (N : PairPath → ℝ → ℍ[ℝ] → ℝ) (u : PairPath) : Prop :=
  ∃ δ > 0, ∃ C : ℝ, ∀ t, ∀ x ∈ W t, N u t x ≤ C * Real.exp (-δ * |t|)

/-- The sections in which the linearised operator takes its values: the smooth sections over
the complement of the singular set, pairs of a function and of the electric part of a self-dual
2-form, that decay at both ends in the norm of the metric `G`. -/
def cobordismTargets (W : ℝ → Set ℍ[ℝ]) (G : Gram4) : Set PairPath :=
  {w | IsSmoothSection W w ∧ IsDecaying W (selfDualNorm G) w}

/-- The sections on which the linearised operator acts: the smooth 1-forms `u` over the
complement of the singular set that decay at both ends in the norm of the metric `G`, and whose
image under the operator `D_{A₀}` of the model connection `A₀` lies in
`SingularInstanton.cobordismTargets`.  Such a form is bounded with `D_{A₀} u` bounded, so it
extends over the orbifold, and the operator of every connection that differs from `A₀` by such
a form has the same kernel and cokernel on these sections as on the Sobolev completions. -/
def cobordismSections (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (A₀ : PairPath) :
    Set PairPath :=
  {u | IsSmoothSection W u ∧ IsDecaying W (formNorm G) u ∧
    cobordismOperator W G P A₀ u ∈ cobordismTargets W G}

/-- A connection on the cobordism that joins the connection `β₁` of the incoming end to the
connection `β₀` of the outgoing end: the model connection `A₀`, which is the model connection
`M₁` of the first link for `t ≤ 0` and the model connection `M₀` of the second link for `t ≥ 1`,
plus `χ(-t) (β₁ - M₁) + χ(t - 1) (β₀ - M₀)` for the transition function `χ`.  It is `β₁` for
`t ≤ -1` and `β₀` for `t ≥ 2`. -/
def reference (A₀ : PairPath) (M₁ M₀ β₁ β₀ : Form) : PairPath := fun t =>
  A₀ t + (0, Real.smoothTransition (-t) • (β₁ - M₁) + Real.smoothTransition (t - 1) • (β₀ - M₀))

/-- The connection `A = c dt + B` over the cobordism is a solution of the perturbed
anti-self-duality equations from the connection `β₁` of the incoming end to the connection `β₀`
of the outgoing end.  That is: the difference of `A` and of the connection
`SingularInstanton.reference` that joins `β₁` to `β₀` is, over the complement of the singular
set, a section in `SingularInstanton.cobordismSections`, so that `A` converges to `β₁` for
`t → -∞` and to `β₀` for `t → +∞`; and `A` solves `F_A⁺ + V̂(A) = 0`: the electric part of
twice the self-dual part of the curvature of `A`, plus the perturbation term `P t (B(t))`,
vanishes on `W t` for every `t`.  For a product metric and `c = 0` the equation is
`∂B/∂t = - * (F_B + ν_B)`, that of `SingularInstanton.IsFlowLine`. -/
def IsCobordismInstanton (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (A₀ : PairPath)
    (M₁ M₀ β₁ β₀ : Form) (A : PairPath) : Prop :=
  (fun t => restrict (W t) (A t - reference A₀ M₁ M₀ β₁ β₀ t)) ∈ cobordismSections W G P A₀ ∧
    ∀ t k, ∀ x ∈ W t,
      selfDualPart G (curvatureElectric A) (fun s => curvatureForm (A s).2) t k x +
        P t (A t).2 k x = 0

/-- The orbit of the connection `A = c dt + B` over the cobordism under the gauge
transformations: the connections that agree, over the complement of the singular set, with
`g⁻¹ A g + g⁻¹ dg` for a smooth function `g` from this complement to the unit quaternions. -/
def cobordismGaugeOrbit (W : ℝ → Set ℍ[ℝ]) (A : PairPath) : Set PairPath :=
  {A' | ∃ g : ℝ → ℍ[ℝ] → ℍ[ℝ],
    ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1} ∧
      (∀ t, ∀ x ∈ W t, ‖g t x‖ = 1) ∧
      ∀ t, ∀ x ∈ W t,
        (A' t).1 x = (g t x)⁻¹ * (A t).1 x * g t x + (g t x)⁻¹ * deriv (fun s => g s x) t ∧
          ∀ a, (A' t).2 a x = gaugeTransform (g t) (A t).2 a x}

/-- The field `M` of `4 × 4` matrices on the sphere applied to a pair `(γ, b)`, read as the
vector `(γ, b₁, b₂, b₃)`. -/
def applyMatrix (M : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (u : Pair) : Pair :=
  (fun x => M x 0 0 • u.1 x + ∑ l : Fin 3, M x 0 l.succ • u.2 l x,
    fun k x => M x k.succ 0 • u.1 x + ∑ l : Fin 3, M x k.succ l.succ • u.2 l x)

/-- The matrix of the symbol of the operator `D_A` on the covector `dt`, at a point where the
metric has the Gram matrix `G`: the coefficients of `∂u/∂t` in `D_A u`.  The first row is the
first row of the inverse of `G`, and the other rows are those of the map `b ↦ b + * (dt ∧ b)`
on electric parts.  It is the identity for a product metric. -/
def symbolMatrix (G : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    Fin.cases (G⁻¹ 0 ν)
      (fun k => Fin.cases (0 : ℝ)
        (fun l => (if k = l then 1 else 0) + Real.sqrt G.det *
          (G⁻¹ (k + 1).succ 0 * G⁻¹ (k + 2).succ l.succ -
            G⁻¹ (k + 1).succ l.succ * G⁻¹ (k + 2).succ 0)) ν) μ

end SingularInstanton
