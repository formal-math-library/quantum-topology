/-
Quantum dimension, Frobenius–Schur indicator and topological spin in the F- and R-symbol form.
-/
import Canon.Anyon.Basic
import Mathlib.Analysis.Complex.Norm

/-!
# Quantum dimension, Frobenius–Schur indicator and topological spin

For a multiplicity-free fusion theory with labels `M`, fusion rules `N`, vacuum `one`,
antiparticles `dual`, F-symbols `F` and R-symbols `R`, indexed as in `Canon.Anyon.Basic`
(`F a b c u e f` is the coefficient of the tree `a (b c)` with inner label `f` in the tree
`(a b) c` with inner label `e`, and `R a b c` is the scalar of the counterclockwise exchange on
the fusion space of `a b → c`), this file defines the quantum dimension and the Frobenius–Schur
indicator of a label in terms of the F-symbols, and the topological spin in terms of the quantum
dimensions and the R-symbols.

The three invariants are defined when the vacuum fuses with a label `x` to `x` only, on either
side, the F-symbols are unitary (`Anyon.Unitary`) and satisfy the pentagon equation, and the
duality axiom holds (`Anyon.Duality`). The Frobenius–Schur indicator is defined for a label that
is its own antiparticle when moreover the F-symbols satisfy the triangle equations
`Anyon.Triangle`, and the topological spin when they do and the R-symbols are unitary and satisfy
the hexagon equations: these are the axioms of a braided fusion theory with duality.
Outside these cases the invariants take the value `0`.
-/

namespace Anyon

variable {M : Type*}

/-- The duality axiom for fusion rules `N` with vacuum `one`, F-symbols `F` and antiparticles
`dual`. Fusion with the vacuum is trivial: the vacuum fuses with a label `x` to `x` only. For
every label `b`, the process in which the antiparticle of a pair `b, dual b` created from the
vacuum annihilates with another copy of `b` is allowed by the fusion rules (`b` and `dual b` fuse
to the vacuum in both orders, and `b` fuses with the vacuum to `b` on both sides), and its
amplitude `F b (dual b) b b one one` does not vanish. -/
def Duality (N : M → M → M → Prop) (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M) :
    Prop :=
  (∀ x s, N one x s → s = x) ∧
    ∀ b, N b (dual b) one ∧ N (dual b) b one ∧ N b one b ∧ N one b b ∧
      F b (dual b) b b one one ≠ 0

/-- The triangle equations for fusion rules `N` with vacuum `one` and F-symbols `F`: every F-move
on a tree with a vacuum leg is trivial. They say that the basis vectors of the spaces of
`a 1 → a` and `1 a → a` are the canonical vectors `α_a` and `β_a`, so that lines labelled by the
vacuum may be added to a tree and removed from it. -/
def Triangle (N : M → M → M → Prop) (F : M → M → M → M → M → M → ℂ) (one : M) : Prop :=
  ∀ x w u, N x w u → F x one w u x w = 1 ∧ F one x w u x u = 1 ∧ F x w one u u w = 1

variable [Fintype M]

/-- The F-symbols `F` of fusion rules `N` are unitary: for all labels `a b c` with total charge
`u`, the matrix of the F-move, with rows the inner labels `e` of the trees `(a b) c` and columns
the inner labels `f` of the trees `a (b c)`, has orthonormal rows and orthonormal columns. This
says that the associativity relations are unitary maps written in bases of unit vectors of the
fusion spaces. -/
def Unitary (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)]
    (F : M → M → M → M → M → M → ℂ) : Prop :=
  (∀ a b c u e, N a b e → N e c u →
    (∑ f, if N a f u ∧ N b c f then F a b c u e f * star (F a b c u e f) else 0) = 1) ∧
  (∀ a b c u e e', e ≠ e' → N a b e → N e c u → N a b e' → N e' c u →
    (∑ f, if N a f u ∧ N b c f then F a b c u e f * star (F a b c u e' f) else 0) = 0) ∧
  (∀ a b c u f, N a f u → N b c f →
    (∑ e, if N a b e ∧ N e c u then star (F a b c u e f) * F a b c u e f else 0) = 1) ∧
  (∀ a b c u f f', f ≠ f' → N a f u → N b c f → N a f' u → N b c f' →
    (∑ e, if N a b e ∧ N e c u then star (F a b c u e f) * F a b c u e f' else 0) = 0)

open Classical in
/-- The **quantum dimension** `d_a = |u|⁻¹` of a label `a` with antiparticle `dual a`, for fusion
rules `N` with vacuum `one`, which fuses with a label `x` to `x` only, on either side, and
unitary F-symbols `F` that satisfy the pentagon equation and the duality axiom. Here `u = F a (dual a) a a one one` is
the amplitude of the process in which the antiparticle of a pair `a, dual a` created from the
vacuum annihilates with another copy of `a`; the duality axiom says that for every label this
process is allowed by the fusion rules and that its amplitude does not vanish. The triangle
equations are not asked for: a change of unit basis vectors by phases makes them hold and leaves
`|u|` as it is.

See more: kitaev-anyons p.74 ; kitaev-anyons p.68 ; kitaev-anyons p.69
Convention: multiplicity-free rules; unit basis vectors (`F` unitary, (177)). Triangle equations are not asked: fixing phases on the vacuum legs gives them and keeps |u|. Value 0, where the source has none: vacuum not a two-sided unit, or `F` not unitary, or pentagon or duality fail. -/
noncomputable def quantumDim (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)]
    (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M) (a : M) : ℝ :=
  if Pentagon N F ∧ Unitary N F ∧ Duality N F one dual ∧ (∀ x s, N x one s → s = x) then
    ‖F a (dual a) a a one one‖⁻¹
  else 0

open Classical in
/-- The **Frobenius–Schur indicator** `κ_a` of a label `a` that is its own antiparticle, for
fusion rules `N` with vacuum `one`, which fuses with a label `x` to `x` only, on either side,
and unitary F-symbols `F` that satisfy the pentagon equation, the triangle equations and the duality axiom:
the phase with `u = κ_a / d_a`, where `u = F a a a a one one` is the amplitude of the process in
which one particle of a pair `a, a` created from the vacuum annihilates with another copy of `a`,
and `d_a` is the quantum dimension. For a label that is not its own antiparticle the source
defines no indicator: its number `κ_a` then depends on a choice of phases.

See more: kitaev-anyons p.74 ; kitaev-anyons p.75 ; kitaev-anyons p.71
Convention: multiplicity-free rules; the spaces of a 1 → a and 1 a → a carry the source's α_a, β_a, so `F` satisfies the triangle equations (181). Value 0, where the source has none: `dual a ≠ a`, vacuum not a two-sided unit, `F` not unitary, or pentagon, triangle or duality fail. -/
noncomputable def frobeniusSchur (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)]
    (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M) (a : M) : ℂ :=
  if Pentagon N F ∧ Unitary N F ∧ Triangle N F one ∧ Duality N F one dual ∧
      (∀ x s, N x one s → s = x) ∧ dual a = a then
    quantumDim N F one dual a * F a a a a one one
  else 0

open Classical in
/-- The **topological spin** `θ_a = d_a⁻¹ ∑_c d_c R^{aa}_c` of a label `a`, the sum running over
the labels `c` occurring in `a × a`, in a braided fusion theory with duality: fusion rules `N`
with vacuum `one`, which fuses with a label `x` to `x` only, on either side; unitary F-symbols
`F` that satisfy the pentagon equation, the triangle equations and the duality axiom; and
unitary R-symbols `R` that satisfy the hexagon equations with them. Here `d` are the quantum
dimensions of `F`. The R-symbols are unitary when two labels that fuse to a third also fuse to
it in the other order, and the exchange scalar `R a b c` of every allowed vertex has absolute
value `1`: the exchange is then a unitary map of the space of `a b → c` onto the space of
`b a → c`. This is Kitaev's (211) for fusion rules without multiplicities, as those of the
sixteen-fold way are; the spin of a fusion theory with fusion spaces of any dimension, in which
`R^{aa}_c` is a matrix with a trace, is `FusionTheory.topologicalSpin`.

See more: kitaev-anyons p.82
Convention: multiplicity-free rules only (general: `FusionTheory.topologicalSpin`), so the exchange on the space of a a → c has trace `R a a c`; value 0 where the source has no spin: the vacuum fuses a label to another, or `F` or `R` is not unitary, or pentagon, triangle, duality or hexagons fail. -/
noncomputable def topologicalSpin (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)]
    (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M) (R : M → M → M → ℂ) (a : M) : ℂ :=
  if Pentagon N F ∧ Unitary N F ∧ Triangle N F one ∧ Duality N F one dual ∧
      (∀ x s, N x one s → s = x) ∧
      (∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) ∧ Hexagon N F R then
    (quantumDim N F one dual a : ℂ)⁻¹ *
      ∑ c : M, if N a a c then (quantumDim N F one dual c : ℂ) * R a a c else 0
  else 0

end Anyon
