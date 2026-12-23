import Canon.LieSuper.Classical
import Canon.LieSuper.Classical.BasicClassical

/-!
# The classification of the basic classical Lie superalgebras

Kac's intrinsic definition of the basic classical Lie superalgebras and the list of the simple Lie
algebras, `sl(m|n)`, `psl(n|n)`, `osp(m|2n)`, `D(2,1;α)`, `F(4)` and `G(3)` describe the same Lie
superalgebras.
-/

namespace ComparisonTheorems.BasicClassical

universe u v

/-- **The classification of the basic classical Lie superalgebras** (Kac). Let `g` be a Lie
superalgebra over an algebraically closed field of characteristic zero. Then `g` is basic
classical (finite-dimensional and simple, with a reductive even part and a non-degenerate even
supersymmetric invariant form) exactly when it is basic simple in the sense of the list
(finite-dimensional and simple, and either a Lie algebra or isomorphic to `sl(m|n)` with `m ≠ n`,
`psl(n|n)`, `osp(m|2n)`, `D(2,1;α)` with `α ≠ 0, -1`, `F(4)` or `G(3)`).

Catalogue: qt-thm-w-std-bridge-1-36-is-basic-simple
First proved or stated (we believe): Kac (1977), Lie superalgebras, Adv. Math. -/
theorem isBasicClassical_iff_isBasicSimple {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {L : Type v} [AddCommGroup L] [Module K L] (g : LieSuperalgebraB K L) :
    IsBasicClassical g ↔ g.IsBasicSimple :=
  sorry

end ComparisonTheorems.BasicClassical
