/-
Cocycles of a group in every degree, with values in a commutative group written multiplicatively.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Multiplicative cocycles of a group in every degree

Let `G` be a group acting by automorphisms, through `ρ : G →* MulAut M`, on a commutative group
`M` written multiplicatively.  The cochains of degree `n` of the standard complex of `G` with
coefficients in `M` are the functions `ω : (Fin n → G) → M` of `n` elements of the group.

* `groupCohomology.mulCoboundaryOf ρ ω`: the coboundary of `ω`, a cochain of degree `n + 1`.
* `groupCohomology.IsMulCocycleOf ρ ω`: the cochain `ω` is a cocycle, its coboundary is trivial.

The trivial action is `ρ = 1`.  The cocycles of degree `3` for an action `ρ`, as functions of
three arguments, form the group `groupCohomology.mulCocyclesOf₃ ρ` of
`Canon.GroupCohomology.Cocycle3`.
-/

namespace groupCohomology

variable {G M : Type*} [Group G] [CommGroup M]

/-- The coboundary of a cochain `ω` of degree `n` of the group `G` with values in the
commutative group `M`, written multiplicatively, on which `G` acts through `ρ`: the cochain of
degree `n + 1` whose value at `(g₀, …, gₙ)` is the product of `ρ g₀ (ω (g₁, …, gₙ))`, of the
factors `ω (g₀, …, g_j * g_(j+1), …, gₙ) ^ (-1) ^ (j + 1)` for `j = 0, …, n - 1`, and of
`ω (g₀, …, g_(n-1)) ^ (-1) ^ (n + 1)`.  The tuple `Fin.contractNth j (· * ·) g` is `g` with its
entries `j` and `j + 1` multiplied together, and for `j = n` it is `g` without its last entry. -/
def mulCoboundaryOf (ρ : G →* MulAut M) {n : ℕ} (ω : (Fin n → G) → M) (g : Fin (n + 1) → G) : M :=
  ρ (g 0) (ω fun i => g i.succ) *
    ∏ j : Fin (n + 1), ω (Fin.contractNth j (· * ·) g) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1))

/-- A function `ω` of `n` elements of the group `G` with values in the commutative group `M`,
written multiplicatively, on which `G` acts by automorphisms through `ρ`, is a **cocycle** of
degree `n` when its coboundary is trivial: for all `g₀, …, gₙ` in `G`,

`ρ g₀ (ω (g₁, …, gₙ)) * ∏_(j < n) ω (g₀, …, g_j * g_(j+1), …, gₙ) ^ (-1) ^ (j + 1) *
  ω (g₀, …, g_(n-1)) ^ (-1) ^ (n + 1) = 1`.

These are the cocycles of degree `n` of the standard complex of `G` with coefficients in `M`,
the kernel of its differential, in multiplicative notation.  In degree `0` a cocycle is an
element of `M` fixed by `G`, in degree `1` a crossed homomorphism, and for the trivial action
`ρ = 1` a cocycle of degree `3` is a function with
`ω (g₁ g₂, g₃, g₄) ω (g₁, g₂, g₃ g₄) = ω (g₁, g₂, g₃) ω (g₁, g₂ g₃, g₄) ω (g₂, g₃, g₄)`.

Original citation: Milne (2020), Class Field Theory, p.73.
See more: Sharifi, Group and Galois Cohomology, Definitions 1.2.1, 1.2.4; Takeuchi, A Short Course on
Quantum Matrices, Definition 12.1
See more: egno-tensor-categories p.24
Convention: the coefficient group is written multiplicatively, with the action a homomorphism `ρ` to its automorphisms (`ρ = 1`: constant coefficients); a cochain of degree `n` is a function on `Fin n → G`. -/
def IsMulCocycleOf (ρ : G →* MulAut M) {n : ℕ} (ω : (Fin n → G) → M) : Prop :=
  ∀ g : Fin (n + 1) → G, mulCoboundaryOf ρ ω g = 1

end groupCohomology
