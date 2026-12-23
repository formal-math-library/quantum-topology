/-
Multiplicity-free fusion theories in the F- and R-symbol form, and the Ising anyons.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# Anyon models in the F- and R-symbol form

A fusion theory with all fusion spaces of dimension at most one (a *multiplicity-free* theory) is
described by

* a type `M` of labels (superselection sectors),
* fusion rules `N : M → M → M → Prop`, where `N a b c` says that `c` occurs in `a × b`,
* F-symbols `F : M → M → M → M → M → M → ℂ`, where `F a b c u e f` is the coefficient of the
  tree `a (b c)` with inner label `f` in the expansion of the tree `(a b) c` with inner label `e`
  (both trees with total charge `u`),
* R-symbols `R : M → M → M → ℂ`, where `R a b c` is the scalar by which the counterclockwise
  exchange acts from the fusion space of `a b → c` to that of `b a → c`.

This file defines the pentagon equation and the two hexagon equations, for invertible exchanges,
in these terms, and the data of the Ising anyons: the three superselection sectors `1`, `ε`, `σ`
of the non-abelian phases of Kitaev's honeycomb model, their fusion rules, their associativity
relations (F-symbols) in Kitaev's gauge, which depend on a sign `κ`, and their braiding rules
(R-symbols), which depend on a phase `θ` and signs `α`, `κ`.
-/

namespace Anyon

variable {M : Type*}

/-- The **pentagon equation** for the F-symbols `F` of multiplicity-free fusion rules `N`.

For labels `x y z w` with total charge `u`, the tree `((x y) z) w` with inner labels `p` (of `x y`)
and `q` (of `p z`) can be rewritten as a combination of the trees `x (y (z w))` with inner labels
`t` (of `z w`) and `s` (of `y t`) in two ways: through `(x y) (z w)` by two F-moves, or through
`(x (y z)) w` and `x ((y z) w)` by three F-moves, summing over the inner label `r` of `y z`. The
pentagon equation says that both ways give the same coefficients. Only trees all of whose
vertices are allowed by `N` occur.

See more: kitaev-anyons p.69
Convention: fusion spaces have dimension at most one, so each F-move is a matrix in the inner labels; `F a b c u e f` is the coefficient of the tree a(bc) with inner label f in the tree (ab)c with inner label e. -/
def Pentagon [Fintype M] (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)]
    (F : M → M → M → M → M → M → ℂ) : Prop :=
  ∀ x y z w u p q s t : M,
    N x y p → N p z q → N q w u → N x s u → N y t s → N z w t →
      (if N p t u then F x y t u p s * F p z w u q t else 0) =
        ∑ r : M, if N y z r ∧ N x r q ∧ N r w s then
          F y z w s r t * F x r w u q s * F x y z q p r else 0

/-- The two **hexagon equations** for F-symbols `F` and invertible R-symbols `R` of
multiplicity-free fusion rules `N`.

Every exchange is an invertible map of the fusion space of `a b → c` onto that of `b a → c`: a
label `c` that occurs in `a × b` also occurs in `b × a`, and the scalar `R a b c` is not zero.

For labels `x y z` with total charge `u`, the tree `(x y) z` with inner label `p` is carried to
the trees `y (z x)` with inner label `q` in two ways: exchange `x` and `y`, apply an F-move, then
exchange `x` and `z`; or apply an F-move, exchange `x` with the inner label `r` of `y z`, and
apply another F-move. The first equation says that both ways agree when every exchange is
counterclockwise; the second one is the same with every exchange clockwise, that is, with
`R a b c` replaced by `(R b a c)⁻¹`.

See more: kitaev-anyons p.81
Convention: fusion spaces have dimension at most one; `R a b c` is the scalar of the counterclockwise exchange from the space of a b → c to that of b a → c; `F` is indexed as in `Anyon.Pentagon`; exchanges are asked to be invertible, which the source's unitary exchanges are. -/
def Hexagon [Fintype M] (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)]
    (F : M → M → M → M → M → M → ℂ) (R : M → M → M → ℂ) : Prop :=
  (∀ a b c : M, N a b c → N b a c ∧ R a b c ≠ 0) ∧
  (∀ x y z u p q : M, N x y p → N p z u → N z x q → N y q u →
      R x z q * F y x z u p q * R x y p =
        ∑ r : M, if N y z r ∧ N x r u then
          F y z x u r q * R x r u * F x y z u p r else 0) ∧
  (∀ x y z u p q : M, N x y p → N p z u → N z x q → N y q u →
      (R z x q)⁻¹ * F y x z u p q * (R y x p)⁻¹ =
        ∑ r : M, if N y z r ∧ N x r u then
          F y z x u r q * (R r x u)⁻¹ * F x y z u p r else 0)

set_option backward.isDefEq.respectTransparency false in
/-- The superselection sectors of the Ising anyons: the vacuum `one`, the fermion `ε` and the
vortex `σ`.

See more: kitaev-anyons p.30 ; kitaev-anyons p.32 -/
inductive Ising
  | one
  | ε
  | σ
  deriving DecidableEq, Fintype

namespace Ising

/-- The fusion rules of the Ising anyons, `fusion a b c` saying that `c` occurs in `a × b`:
`1 × x = x × 1 = x`, `ε × ε = 1`, `ε × σ = σ × ε = σ` and `σ × σ = 1 + ε`.

See more: kitaev-anyons p.32 ; kitaev-anyons p.30 -/
def fusion (a b c : Ising) : Prop :=
  a = one ∧ c = b ∨ b = one ∧ c = a ∨ a = ε ∧ b = ε ∧ c = one ∨
    a = ε ∧ b = σ ∧ c = σ ∨ a = σ ∧ b = ε ∧ c = σ ∨ a = σ ∧ b = σ ∧ (c = one ∨ c = ε)

instance fusionDecidable (a b c : Ising) : Decidable (fusion a b c) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The associativity relations (F-symbols) of the Ising anyons in Kitaev's gauge, for a sign
`κ = ±1`: the two bases of the splitting space of `σ` into `σ σ σ` are related by the matrix
`(κ/√2) [[1, 1], [1, -1]]` in the inner labels `1`, `ε`; the two trees splitting `σ` into
`ε σ ε` differ by the sign `-1`, and so do the two trees splitting `ε` into `σ ε σ`; every other
pair of trees with the same leaves and root is related by the coefficient `1`.

See more: kitaev-anyons p.30 ; kitaev-anyons p.36 ; kitaev-anyons p.38
Convention: the source has κ = ±1, and the same expressions are used for every complex number κ, outside the source's domain; the value is 0 when some vertex of one of the two trees is not allowed by the fusion rules, where the source has no symbol. -/
noncomputable def kitaevF (κ : ℂ) (a b c u e f : Ising) : ℂ :=
  if fusion a b e ∧ fusion e c u ∧ fusion b c f ∧ fusion a f u then
    match a, b, c, u, e, f with
    | σ, σ, σ, σ, ε, ε => -(κ / √2)
    | σ, σ, σ, σ, _, _ => κ / √2
    | ε, σ, ε, σ, _, _ => -1
    | σ, ε, σ, ε, _, _ => -1
    | _, _, _, _, _, _ => 1
  else 0

/-- The braiding rules (R-symbols) of the Ising anyons for a phase `θ` and signs `α`, `κ`:
`R^{εε}_1 = -1`, `R^{σε}_σ = R^{εσ}_σ = -iα`, `R^{σσ}_1 = κ θ⁻¹`, `R^{σσ}_ε = κ θ³`, and the
exchange with the vacuum is trivial.

See more: kitaev-anyons p.30 ; kitaev-anyons p.40
Convention: the entries at (σ, σ, 1) and (σ, σ, ε) are κθ⁻¹ and κθ³ for all complex θ, α, κ (the form of Table 1); on the source's domain, the eight combinations (93), where θ² = κe^{iαπ/4}, they equal the values θe^{-iαπ/4}, θe^{iαπ/4} of (92); the value is 0 on triples not allowed by the fusion rules. -/
noncomputable def kitaevR (θ α κ : ℂ) : Ising → Ising → Ising → ℂ
  | one, b, c => if c = b then 1 else 0
  | a, one, c => if c = a then 1 else 0
  | ε, ε, one => -1
  | ε, σ, σ => -(Complex.I * α)
  | σ, ε, σ => -(Complex.I * α)
  | σ, σ, one => κ * θ⁻¹
  | σ, σ, ε => κ * θ ^ 3
  | _, _, _ => 0

end Ising

end Anyon
