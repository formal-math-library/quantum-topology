import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Canon.Braid.Basic
import Canon.Lie.InvariantTensor

/-!
# The Knizhnik–Zamolodchikov equations and their monodromy representation

Let `𝔤` be a complex Lie algebra with a symmetric invariant tensor `t` in `𝔤 ⊗ 𝔤`, and let `V` be
a `𝔤`-module. The Knizhnik–Zamolodchikov equations for a function `F` of `n` distinct complex
points with values in `V^{⊗n}` are
`∂F/∂z_a = (ℏ/2πi) ∑_{b ≠ a} t_ab / (z_a - z_b) · F`, where `t_ab` is `t` acting on the factors
`a` and `b`. Along a path `γ` of configurations a solution `G(s) = F(γ(s))` satisfies the linear
differential equation `dG/ds = ℏ ∑_{a ≠ b} c_ab(s) t_ab · G` with
`c_ab = γ_a' / (2πi (γ_a - γ_b))`; its solutions are the horizontal sections along `γ`.

The equations are symmetric under permutations of the points together with the tensor factors,
so they give a flat connection over the space of sets of `n` points, whose fundamental group is
the braid group. Following a horizontal section along the loop of the generator `σ i`, the
half-turn of two neighbouring points, and reading its end value at the base point gives the
monodromy representation.

## Main definitions

* `KZ.IsHorizontal`, `KZ.IsFormalHorizontal`: the horizontal sections along a path, for a complex
  value of `ℏ` and for formal power series in `ℏ`.
* `KZ.halfTurn`: the path in which two neighbouring points of `(0, 1, …, n - 1)` change places by
  a counterclockwise half-turn.
* `KZ.IsMonodromyRep`, `KZ.IsFormalMonodromyRep`: a representation of the braid group on
  `V^{⊗n}`, or on `V^{⊗n}[[ℏ]]`, is the monodromy representation of the Knizhnik–Zamolodchikov
  equations.
-/

namespace KZ

open scoped TensorProduct

variable {n : ℕ}

/-- The coefficient of the operator `t_ab` in the Knizhnik–Zamolodchikov equations restricted to
a path `γ` of `n` points, at time `s`, without the factor `ℏ`: for `p = (a, b)` with `a ≠ b` it
is `γ_a'(s) / (2πi (γ_a(s) - γ_b(s)))`, and it is zero for `a = b`. -/
noncomputable def pathCoeff (γ : ℝ → Fin n → ℂ) (p : Fin n × Fin n) (s : ℝ) : ℂ :=
  if p.1 = p.2 then 0
  else deriv (γ · p.1) s / (2 * Real.pi * Complex.I * (γ s p.1 - γ s p.2))

/-- The half-turn path at the configuration `(0, 1, …, n - 1)`: the points `i` and `i + 1` turn
counterclockwise about their midpoint, by the angle `π s` at time `s`, and the other points
stay fixed. At time `1` the two points have changed places. -/
noncomputable def halfTurn (i : Fin (n - 1)) (s : ℝ) (k : Fin n) : ℂ :=
  if k.val = i.val then (i.val : ℂ) + (1 - Complex.exp (Real.pi * Complex.I * s)) / 2
  else if k.val = i.val + 1 then (i.val : ℂ) + (1 + Complex.exp (Real.pi * Complex.I * s)) / 2
  else (k.val : ℂ)

section TensorPower

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-- An endomorphism of `V` acting on the `a`-th factor of `V^{⊗n}` and as the identity on the
other factors; linear in the endomorphism. -/
noncomputable def legOne (a : Fin n) : Module.End ℂ V →ₗ[ℂ] Module.End ℂ (⨂[ℂ]^n V) :=
  (PiTensorProduct.mapMultilinear ℂ (fun _ : Fin n => V) (fun _ : Fin n => V)).toLinearMap
    (fun _ => LinearMap.id) a

/-- The operator `t_ab` on `V^{⊗n}` of a tensor `t : 𝔤 ⊗ 𝔤`: for `t = x ⊗ y` it is the action
of `x` on the `a`-th factor composed with the action of `y` on the `b`-th factor. -/
noncomputable def leg (t : 𝔤 ⊗[ℂ] 𝔤) (a b : Fin n) : Module.End ℂ (⨂[ℂ]^n V) :=
  TensorProduct.lift
    ((LinearMap.mul ℂ (Module.End ℂ (⨂[ℂ]^n V))).compl₁₂
      (legOne V a ∘ₗ (LieModule.toEnd ℂ 𝔤 V : 𝔤 →ₗ[ℂ] Module.End ℂ V))
      (legOne V b ∘ₗ (LieModule.toEnd ℂ 𝔤 V : 𝔤 →ₗ[ℂ] Module.End ℂ V))) t

/-- The exchange of the tensor factors `i` and `i + 1` of `V^{⊗n}`. -/
noncomputable def swapLeg (i : Fin (n - 1)) : Module.End ℂ (⨂[ℂ]^n V) :=
  (PiTensorProduct.reindex ℂ (fun _ : Fin n => V)
    (Equiv.swap (⟨i.val, by have := i.isLt; omega⟩ : Fin n)
      ⟨i.val + 1, by have := i.isLt; omega⟩)).toLinearMap

/-- The operator of the Knizhnik–Zamolodchikov equations of the tensor `t` along a path `γ` at
time `s`, without the factor `ℏ`: the sum over the pairs `a ≠ b` of
`γ_a'(s) / (2πi (γ_a(s) - γ_b(s)))` times `t_ab`. -/
noncomputable def pathOperator (t : 𝔤 ⊗[ℂ] 𝔤) (γ : ℝ → Fin n → ℂ) (s : ℝ) :
    Module.End ℂ (⨂[ℂ]^n V) :=
  ∑ p : Fin n × Fin n, pathCoeff γ p s • leg V t p.1 p.2

/-- `G` is a horizontal section along the path `γ` of the Knizhnik–Zamolodchikov equations
`∂F/∂z_a = (ħ/2πi) ∑_{b ≠ a} t_ab / (z_a - z_b) · F` on `V^{⊗n}`, for a complex number `ħ` and
a tensor `t` in `𝔤 ⊗ 𝔤`: at every time `s`,
`dG/ds = ħ ∑_{a ≠ b} γ_a'(s) / (2πi (γ_a(s) - γ_b(s))) t_ab · G(s)`, the derivative being taken
after applying any linear functional (for `V` of finite dimension this is the derivative of
`G`). A solution `F` of the equations gives the horizontal section `s ↦ F (γ s)`. -/
def IsHorizontal (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤) (γ : ℝ → Fin n → ℂ) (G : ℝ → ⨂[ℂ]^n V) : Prop :=
  ∀ (φ : Module.Dual ℂ (⨂[ℂ]^n V)) (s : ℝ),
    HasDerivAt (fun u => φ (G u)) (φ (ħ • pathOperator V t γ s (G s))) s

/-- The family `G 0, G 1, …` is a horizontal section along the path `γ` of the
Knizhnik–Zamolodchikov equations of the tensor `t` for formal `ℏ`: the formal power series
`∑ G m · ℏ ^ m` solves `dG/ds = ℏ ∑_{a ≠ b} γ_a'(s) / (2πi (γ_a(s) - γ_b(s))) t_ab · G(s)`
coefficient by coefficient, so `G 0` has derivative zero and the derivative of `G (m + 1)` is the
operator applied to `G m`. Derivatives are taken after applying any linear functional. -/
def IsFormalHorizontal (t : 𝔤 ⊗[ℂ] 𝔤) (γ : ℝ → Fin n → ℂ) (G : ℕ → ℝ → ⨂[ℂ]^n V) : Prop :=
  ∀ (φ : Module.Dual ℂ (⨂[ℂ]^n V)) (s : ℝ),
    HasDerivAt (fun u => φ (G 0 u)) 0 s ∧
      ∀ m, HasDerivAt (fun u => φ (G (m + 1) u)) (φ (pathOperator V t γ s (G m s))) s

/-- The representation `ρ` of the braid group `B_n` on `V^{⊗n}` is the monodromy representation
of the Knizhnik–Zamolodchikov equations
`∂F/∂z_a = (ħ/2πi) ∑_{b ≠ a} t_ab / (z_a - z_b) · F`, for a complex number `ħ`, a complex Lie
algebra `𝔤` with a symmetric invariant tensor `t` in `𝔤 ⊗ 𝔤`, and a `𝔤`-module `V` of finite
dimension.

The equations are a flat connection on the functions of `n` distinct points with values in
`V^{⊗n}`, unchanged when the points and the tensor factors are permuted together, so its parallel
transport along a path of configurations that ends at a permutation of its starting point,
followed by that permutation of the factors, is the transport along a loop of sets of `n` points.
The base point is the set `{0, 1, …, n - 1}`, and the fundamental group is identified with the
braid group by sending the generator `σ i` to the loop in which the points `i` and `i + 1` change
places by a counterclockwise half-turn. The condition is that, for every `i`, every vector of
`V^{⊗n}` is the initial value of a horizontal section along this half-turn, and that `ρ (σ i)`
sends the initial value of every such section to its end value, read through the exchange of the
tensor factors `i` and `i + 1`. Since the `σ i` generate the braid group, this determines `ρ`.

See more: egno-tensor-categories p.286
Convention: base point (0, 1, …, n - 1); `σ i` is the counterclockwise half-turn of the points `i` and `i + 1`, numbered from 0; the end value of a solution is read at the base point through the exchange of the two points and of the two tensor factors. -/
def IsMonodromyRep [FiniteDimensional ℂ V] (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤) (n : ℕ)
    (ρ : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ) : Prop :=
  LieAlgebra.IsSymmInvariantTensor ℂ t ∧
    ∀ i : Fin (n - 1),
      (∀ v, ∃ G, IsHorizontal V ħ t (halfTurn i) G ∧ G 0 = v) ∧
        ∀ G, IsHorizontal V ħ t (halfTurn i) G →
          (ρ (Braid.BraidGroup.σ i)).val (G 0) = swapLeg V i (G 1)

/-- The representation `ρ` of the braid group `B_n` on `V^{⊗n}[[ℏ]]` is the monodromy
representation of the Knizhnik–Zamolodchikov equations for formal `ℏ`, for a complex Lie algebra
`𝔤` with a symmetric invariant tensor `t` in `𝔤 ⊗ 𝔤` and a `𝔤`-module `V` of finite dimension. An
endomorphism of `V^{⊗n}[[ℏ]]` over the power series is given as a power series with coefficients
in `End(V^{⊗n})`.

The base point and the loops of the generators are those of `KZ.IsMonodromyRep`. The condition
is that, for every `i`, every vector `v` of `V^{⊗n}` is the initial value of a formal horizontal
section `∑ G m · ℏ ^ m` along the half-turn of the points `i` and `i + 1`, and that for every
such section the coefficient of `ℏ ^ m` of `ρ (σ i)` sends `v` to the end value of `G m`, read
through the exchange of the tensor factors `i` and `i + 1`.

See more: egno-tensor-categories p.286
Convention: base point (0, 1, …, n - 1); `σ i` is the counterclockwise half-turn of the points `i` and `i + 1`, numbered from 0, read at the base point through the exchange of the two tensor factors; an endomorphism over the power series in `ℏ` is a power series with coefficients in `End(V^{⊗n})`. -/
def IsFormalMonodromyRep [FiniteDimensional ℂ V] (t : 𝔤 ⊗[ℂ] 𝔤) (n : ℕ)
    (ρ : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ) : Prop :=
  LieAlgebra.IsSymmInvariantTensor ℂ t ∧
    ∀ i : Fin (n - 1),
      (∀ v, ∃ G, IsFormalHorizontal V t (halfTurn i) G ∧ G 0 0 = v ∧ ∀ m, G (m + 1) 0 = 0) ∧
        ∀ G, IsFormalHorizontal V t (halfTurn i) G → (∀ m, G (m + 1) 0 = 0) →
          ∀ m, PowerSeries.coeff m (ρ (Braid.BraidGroup.σ i)).val (G 0 0) = swapLeg V i (G m 1)

end TensorPower

end KZ
