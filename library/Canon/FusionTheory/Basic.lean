/-
Fusion theories: unitary fusion categories written in coordinates.
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod

/-!
# Fusion theories

A unitary fusion category can be written down without the language of categories, by choosing
one simple object in each isomorphism class and an orthonormal basis in each space of morphisms
from a simple object to a product of two simple objects. What remains is a finite set of labels,
finite sets of basis vectors, and the matrices of the associativity isomorphisms in these bases
(the F-symbols, or 6j-symbols), subject to the pentagon and triangle equations and a duality
condition. Kitaev calls such data a fusion theory. Fusion multiplicities are allowed: a splitting
space may have any finite dimension.

## Main definitions

* `FusionTheory M`: a fusion theory with label set `M`.
* `FusionTheory.qdim`: the quantum dimension of a label.
-/

/-- A fusion theory with finite label set `M` (a unitary fusion category in coordinates). It
consists of

* for labels `a b c`, a finite set `V a b c`, the chosen orthonormal basis of the space of
  splittings of `c` into `a` and `b` (in categorical terms, of the morphisms `c ⟶ a ⊗ b`); its
  cardinality is the fusion multiplicity;
* the vacuum label `one`, and for each label `a` the label `dual a` of its antiparticle;
* the F-symbols: for labels `a b c u` the matrix `F a b c u` of the associativity isomorphism.
  Its rows are indexed by the left trees `(e, ξ, η)` with `ξ ∈ V a b e` and `η ∈ V e c u`, which
  split `u` into `e c` and then `e` into `a b`; its columns by the right trees `(f, ξ', η')`
  with `ξ' ∈ V a f u` and `η' ∈ V b c f`, which split `u` into `a f` and then `f` into `b c`.
  The entry `F a b c u l r` is the coefficient of the right tree `r` in the expansion of the
  left tree `l`;
* the unit vectors `unitL a ∈ V a one a` and `unitR a ∈ V one a a`, which are the only basis
  vectors of these two spaces, and vectors `cup a ∈ V a (dual a) one`,
  `cupRev a ∈ V (dual a) a one` creating a particle and its antiparticle from the vacuum.

The laws: splitting off the vacuum is trivial (`V a one b` and `V one a b` are empty unless
`a = b`); each matrix `F a b c u` is unitary; the triangle equation, saying that the F-move with
the vacuum in the middle carries the tree of `unitL x` and `ψ` to the tree of `ψ` and `unitR w`;
the pentagon equation, saying that the two chains of F-moves from the trees `((x y) z) w` to
the trees `x (y (z w))` have the same matrix; and the duality axiom, saying that the amplitude
for the antiparticle of a pair created from the vacuum to annihilate a further copy of the
particle does not vanish.

See more: kitaev-anyons p.68 ; kitaev-anyons p.69 ; kitaev-anyons p.74
Convention: each splitting space is given by a finite orthonormal basis, so unitary maps are unitary matrices; the units and the pair creation vectors are basis vectors; for b other than a the spaces of splittings of b into a and the vacuum are zero. -/
structure FusionTheory (M : Type*) [Fintype M] [DecidableEq M] where
  /-- The basis of the space of splittings of `c` into `a` and `b`. -/
  V : M → M → M → Type
  [fintypeV : ∀ a b c, Fintype (V a b c)]
  [decEqV : ∀ a b c, DecidableEq (V a b c)]
  /-- The vacuum label. -/
  one : M
  /-- The label of the antiparticle. -/
  dual : M → M
  /-- The F-symbols: the coefficient of a right tree in a left tree. -/
  F : ∀ a b c u : M, (Σ e, V a b e × V e c u) → (Σ f, V a f u × V b c f) → ℂ
  /-- The unit vector of the splitting of `a` into `a` and the vacuum. -/
  unitL : ∀ a, V a one a
  /-- The unit vector of the splitting of `a` into the vacuum and `a`. -/
  unitR : ∀ a, V one a a
  /-- The basis vector creating `a` and its antiparticle from the vacuum. -/
  cup : ∀ a, V a (dual a) one
  /-- The basis vector creating the antiparticle of `a` and `a` from the vacuum. -/
  cupRev : ∀ a, V (dual a) a one
  unitL_unique : ∀ a (x : V a one a), x = unitL a
  unitR_unique : ∀ a (x : V one a a), x = unitR a
  vacuum_right : ∀ a b, V a one b → a = b
  vacuum_left : ∀ a b, V one a b → a = b
  F_mul_star : ∀ (a b c u : M) (l l' : Σ e, V a b e × V e c u),
    ∑ r, F a b c u l r * star (F a b c u l' r) = if l = l' then 1 else 0
  star_F_mul : ∀ (a b c u : M) (r r' : Σ f, V a f u × V b c f),
    ∑ l, star (F a b c u l r) * F a b c u l r' = if r = r' then 1 else 0
  triangle : ∀ (x w u : M) (ψ : V x w u), F x one w u ⟨x, unitL x, ψ⟩ ⟨w, ψ, unitR w⟩ = 1
  pentagon : ∀ (x y z w u p q s t : M) (a : V x y p) (b : V p z q) (c : V q w u)
      (a' : V x s u) (b' : V y t s) (c' : V z w t),
    ∑ g : V p t u, F p z w u ⟨q, b, c⟩ ⟨t, g, c'⟩ * F x y t u ⟨p, a, g⟩ ⟨s, a', b'⟩ =
      ∑ r : M, ∑ h : V x r q, ∑ i : V y z r, ∑ j : V r w s,
        F x y z q ⟨p, a, b⟩ ⟨r, h, i⟩ * F x r w u ⟨q, h, c⟩ ⟨s, a', j⟩ *
          F y z w s ⟨r, i, j⟩ ⟨t, b', c'⟩
  duality : ∀ a, F a (dual a) a a ⟨one, cup a, unitR a⟩ ⟨one, unitL a, cupRev a⟩ ≠ 0

namespace FusionTheory

variable {M : Type*} [Fintype M] [DecidableEq M]

instance instFintypeV (T : FusionTheory M) (a b c : M) : Fintype (T.V a b c) :=
  T.fintypeV a b c

instance instDecidableEqV (T : FusionTheory M) (a b c : M) : DecidableEq (T.V a b c) :=
  T.decEqV a b c

/-- The quantum dimension `d_a = |u|⁻¹` of a label `a` of a fusion theory, where `u` is the
amplitude of the duality axiom: the entry of the matrix `F a (dual a) a a` between the left tree
of `cup a` and `unitR a` and the right tree of `unitL a` and `cupRev a`.

See more: kitaev-anyons p.74 -/
noncomputable def qdim (T : FusionTheory M) (a : M) : ℝ :=
  ‖T.F a (T.dual a) a a ⟨T.one, T.cup a, T.unitR a⟩ ⟨T.one, T.unitL a, T.cupRev a⟩‖⁻¹

end FusionTheory
