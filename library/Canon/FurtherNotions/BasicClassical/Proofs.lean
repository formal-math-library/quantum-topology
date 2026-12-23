import Canon.Lemmas.ComparisonTheorems.BasicClassical.CartanSubspace
import Canon.Lemmas.ComparisonTheorems.BasicClassical.Converse
import Canon.Lemmas.ComparisonTheorems.BasicClassical.Forward
import Canon.FurtherNotions.BasicClassical.Statements

/-!
# The classification of the basic classical Lie superalgebras: proof

A simple Lie superalgebra with a reductive even part and an invariant form has a Cartan subspace;
its root spaces are lines, except for `psl(2|2)`, and its roots are those of one of the listed
algebras, which it is then isomorphic to.  Conversely every listed algebra carries an invariant
form and has a reductive even part.
-/

namespace ComparisonTheorems.BasicClassical

universe u v

/-- **The classification of the basic classical Lie superalgebras** (Kac), proved: a Lie
superalgebra over an algebraically closed field of characteristic zero is basic classical exactly
when it is finite-dimensional, simple and either a Lie algebra or isomorphic to `sl(m|n)` with
`m ≠ n`, `psl(n|n)`, `osp(m|2n)`, `D(2,1;α)` with `α ≠ 0, -1`, `F(4)` or `G(3)`.

Route: the published proof rests on a Cartan subalgebra with its root decomposition, on the
dimension of the root spaces, on the list of the possible roots, and on the fact that the simple
roots determine the algebra. (1) A simple `g` with a reductive even part and an invariant form has
a Cartan subspace: `ComparisonTheorems.BasicClassical.exists_isCartanSubspace`. If the Killing form is
zero, the even part has no centre (`ComparisonTheorems.BasicClassical.evenCenter_eq_bot`), and a Cartan
subalgebra of it acts diagonally by Weyl's theorem. (2) The root spaces are lines, or the roots are
those of `psl(2|2)` (`ComparisonTheorems.BasicClassical.forall_line_or_hasPslTwoRoots`), and then `g` is
`psl(2|2)` (`ComparisonTheorems.BasicClassical.HasPslTwoRoots.isPsl_two`). (3) The list of the roots:
`LieSuperalgebraB.SuperRootDatum.exists_isType`. (4) A base of the roots gives Chevalley generators
(`LieSuperalgebraB.IsCartanSubspace.exists_cartanDatum_of_isBase`), and these determine a simple
Lie superalgebra (`LieSuperalgebraB.CartanDatum.isIsomorphic_of_hasGram`). This recognises
`sl(m|n)`, `osp(m|2n)`, `F(4)`, `G(3)` (`ComparisonTheorems.BasicClassical.isBasicSimple_of_isType`)
and `D(2,1;α)` (`ComparisonTheorems.BasicClassical.isDTwoOneAlpha_of_hasGram`). (5) The simple roots of
`psl(n|n)` are linearly dependent; it is recognised by root vectors that multiply like matrix
units: `ComparisonTheorems.BasicClassical.isPsl_of_rootSet`. (6) Conversely the listed algebras carry
supertrace forms or the explicit forms of their models. On the even part these are combinations of
trace forms, which vanish on brackets with the radical, so the even part is reductive:
`ComparisonTheorems.BasicClassical.exists_isMetrized_of_isBasicSimple`.
Departure: the published proof treats the algebras with Killing form zero apart, through the
representation of the even part on the odd part; here the roots are classified in one step,
without the Killing form. -/
theorem isBasicClassical_iff_isBasicSimple_proved {K : Type u} [Field K] [IsAlgClosed K]
    [CharZero K] {L : Type v} [AddCommGroup L] [Module K L] (g : LieSuperalgebraB K L) :
    IsBasicClassical g ↔ g.IsBasicSimple := by
  constructor
  · rintro ⟨_, hs, _, B, h⟩
    obtain ⟨H, hH⟩ := exists_isCartanSubspace h hs
    exact isBasicSimple_of_isCartanSubspace hs h hH
  · intro h
    obtain ⟨hB, hr⟩ := exists_isMetrized_of_isBasicSimple h
    exact ⟨h.1, h.2.1, hr, hB⟩

end ComparisonTheorems.BasicClassical
