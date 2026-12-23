import Canon.KZ.Monodromy

/-!
# The braid group representation given by the Knizhnik–Zamolodchikov equations

Let `𝔤` be a complex Lie algebra with a symmetric invariant tensor `t` in `𝔤 ⊗ 𝔤` and let `V` be
a `𝔤`-module of finite dimension. The Knizhnik–Zamolodchikov equations with parameter `ħ`, for
functions of `n` distinct complex points with values in `V^{⊗n}`, are a flat connection on the
trivial bundle with fibre `V^{⊗n}` over the space of such `n`-tuples. The symmetric group acts
freely on this space by permuting the points, and on the fibre by permuting the tensor factors;
the equations are unchanged, so the connection goes down to the quotient, the space of sets of
`n` points of the plane. The fundamental group of the quotient is the braid group `B_n`, and the
parallel transport along loops is a homomorphism from `B_n` to `GL(V^{⊗n})`.

## Main definition

* `KZ.IsBraidMonodromyRep V ħ t n ρ`: the homomorphism `ρ : B_n → GL(V^{⊗n})` is this
  representation. The parallel transport is spelled out with the horizontal sections of the
  equations along the loops of the generators; `KZ.IsMonodromyRep` is the same condition.

The loops of the generators are `KZ.braidLoop`, the connection along a path is
`KZ.connectionAlong`, and its horizontal sections are given by `KZ.IsParallel`.
-/

namespace KZ

open scoped TensorProduct

variable {n : ℕ}

/-- The loop of the generator `σ i` at the configuration `(0, 1, …, n - 1)`, as a path of `n`
points of the plane: at time `s` the points `i` and `i + 1` have turned counterclockwise about
their midpoint by the angle `π s`, and the other points stay fixed. At time `1` the two points
have changed places, so the path is a loop of sets of `n` points. -/
noncomputable def braidLoop (i : Fin (n - 1)) (s : ℝ) (k : Fin n) : ℂ :=
  if k.val = i.val then (i.val : ℂ) + 2⁻¹ * (1 - Complex.exp (Real.pi * Complex.I * s))
  else if k.val = i.val.succ then
    (i.val : ℂ) + 2⁻¹ * (1 + Complex.exp (Real.pi * Complex.I * s))
  else (k.val : ℂ)

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-- The connection of the Knizhnik–Zamolodchikov equations of the tensor `t` along a path `γ`
of `n` points at time `s`, without the factor `ħ`: the sum over the ordered pairs `a ≠ b` of
`γ_a'(s) / (2πi (γ_a(s) - γ_b(s)))` times `t_ab`, the tensor `t` acting in the factors `a` and
`b` of `V^{⊗n}`. A solution `F` of the equations
`∂F/∂z_a = (ħ/2πi) ∑_{b ≠ a} t_ab / (z_a - z_b) · F` has
`d/ds F(γ(s)) = ħ ·` this operator applied to `F(γ(s))`. -/
noncomputable def connectionAlong (t : 𝔤 ⊗[ℂ] 𝔤) (γ : ℝ → Fin n → ℂ) (s : ℝ) :
    Module.End ℂ (⨂[ℂ]^n V) :=
  ∑ a : Fin n, ∑ b : Fin n,
    if a = b then 0
    else (2⁻¹ * deriv (γ · a) s / (Real.pi * Complex.I * (γ s a - γ s b))) • leg V t a b

/-- `G` is a horizontal section along the path `γ` of the connection of the
Knizhnik–Zamolodchikov equations with parameter `ħ` and tensor `t`: at every time `s`,
`dG/ds = ħ ∑_{a ≠ b} γ_a'(s) / (2πi (γ_a(s) - γ_b(s))) t_ab · G(s)`, the derivative being taken
after applying any linear functional (for `V` of finite dimension this is the derivative of
`G`). The parallel transport along `γ` sends `G 0` to `G 1`. -/
def IsParallel (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤) (γ : ℝ → Fin n → ℂ) (G : ℝ → ⨂[ℂ]^n V) : Prop :=
  ∀ (φ : Module.Dual ℂ (⨂[ℂ]^n V)) (s : ℝ),
    HasDerivAt (φ ∘ G) (φ (ħ • connectionAlong V t γ s (G s))) s

/-- The homomorphism `ρ` from the braid group `B_n` to `GL(V^{⊗n})` is the monodromy
representation of the braid group arising from the Knizhnik–Zamolodchikov equations with
parameter `ħ`, for a complex Lie algebra `𝔤` with a symmetric invariant tensor `t` in `𝔤 ⊗ 𝔤`
and a `𝔤`-module `V` of finite dimension.

The equations `∂F/∂z_a = (ħ/2πi) ∑_{b ≠ a} t_ab / (z_a - z_b) · F` give a flat connection on the
bundle with fibre `V^{⊗n}` over the space of sets of `n` points of the plane, and the braid group
is the fundamental group of that space: `ρ` sends the class of a loop to the parallel transport
of the connection along the loop. The base point is the set `{0, 1, …, n - 1}`, and the
generator `σ i` is the class of the loop in which the points `i` and `i + 1` change places by a
counterclockwise half-turn, `KZ.braidLoop i`. The condition is that the tensor is symmetric and
invariant and that, for every `i`, every vector of `V^{⊗n}` is the initial value of a
horizontal section of the connection along this loop, and `ρ (σ i)` sends the initial value of
every such section to its end value, read at the base point through the exchange of the tensor
factors `i` and `i + 1`. The generators generate the braid group, so this determines `ρ`. Up to
isomorphism the representation does not depend on the base point; with the points
`a k + b`, `a ≠ 0`, in the place of the points `k` the condition is the same one. For `n ≤ 1` the
braid group is trivial, and the condition only says that `t` is symmetric and invariant.

See more: egno-tensor-categories p.286
See more: egno-tensor-categories p.286
Convention: base point (0, 1, …, n - 1); `σ i` is the loop in which the points `i` and `i + 1`, numbered from 0, change places by a counterclockwise half-turn; the end value of a horizontal section is read at the base point through the exchange of the two tensor factors. -/
def IsBraidMonodromyRep [FiniteDimensional ℂ V] (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤) (n : ℕ)
    (ρ : Braid.BraidGroup n →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) : Prop :=
  LieAlgebra.IsSymmInvariantTensor ℂ t ∧
    ∀ i : Fin (n - 1),
      (∀ v, ∃ G, IsParallel V ħ t (braidLoop i) G ∧ G 0 = v) ∧
        ∀ G, IsParallel V ħ t (braidLoop i) G →
          (ρ (Braid.BraidGroup.σ i)).val (G 0) = swapLeg V i (G 1)

end KZ
