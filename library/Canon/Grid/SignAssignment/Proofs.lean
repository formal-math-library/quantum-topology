import Canon.Grid.SignAssignment.Statements
import Canon.Lemmas.Grid.Gauge
import Canon.Lemmas.Grid.SpinSign

/-!
# Proof of the existence and uniqueness of sign assignments

The statement is `Grid.exists_signAssignment_and_eq_up_to_gauge` (Theorem 4.2 of Manolescu,
Ozsváth, Szabó and Thurston).
-/

namespace Grid

set_option linter.unusedVariables false in
/-- Sign assignments exist and are unique up to gauge.

Route: the published proof cites, for existence, the vertical sign assignment of its Step 4
(Propositions 4.10 and 4.14, with Lemmas 4.12 and 4.13) and Lemmas 4.16, 4.17 and 4.19 (which
rest on Proposition 4.15 and Lemma 4.18); for uniqueness, Lemma 4.6 and the uniqueness part of
Proposition 4.7.
Existence is `Grid.nonempty_signAssignment`.  Departure: the six steps of the source and its
explicit formulas (9), (10) and (13) are not followed, and none of the results that it cites for
existence is used.  Instead the signs come from the spin double cover of the symmetric group,
realised in the Clifford algebra of a negative definite form over the rationals: the
transposition of the columns `a`, `b` lifts to the vector `e_a - e_b` up to a scalar,
`Equiv.Perm.exists_lift_of_coxeter_relations` (the Coxeter presentation of the symmetric group)
gives a homomorphism to the units modulo scalars, and the sign of an empty rectangle from `x`
with sides on `a`, `b` is the sign of the scalar between chosen representatives of `x * swap a b`
and of `x` times that vector (`Grid.exists_spinSign`).  The three properties then follow from
`Grid.SpinSign.vec_mul_self` (vertical annuli), `Grid.SpinSign.vec_swap` (horizontal annuli),
`Grid.SpinSign.vec_mul_vec_of_disjoint` (rectangles on disjoint columns) and
`Grid.SpinSign.stepSign_mul_stepSign_of_headToTail_of_sameSide` (L-shaped domains), once the
decompositions of a domain into two empty rectangles are classified, which the source reads off
its figures: `Grid.juxt_eq_juxt_cases`, `Grid.cols_of_juxt_eq_vAnnulus` and
`Grid.cols_of_juxt_eq_hAnnulus`.
Uniqueness is `Grid.SignAssignment.exists_gauge`.  Lemma 4.6 is `Grid.IsFlat.raw_comm` (squares)
and `Grid.IsFlat.thin_braid` (hexagons), applied to the product of the two sign assignments; the
uniqueness part of Proposition 4.7 is `Equiv.Perm.exists_sign_gauge_of_flat`; the closing
inductions of the source are `Grid.IsFlat.exists_gauge`.  Departure: these inductions run in
another order (the width of the rectangles that do not cross the vertical circle `0`, then the
rectangles of height one through horizontal annuli, then the height).
The hypothesis `1 ≤ n` is not used: a grid of size `0` has no empty rectangle. -/
theorem exists_signAssignment_and_eq_up_to_gauge_proved (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (SignAssignment n) ∧
      ∀ S₁ S₂ : SignAssignment n, ∃ f : State n → ℤˣ,
        ∀ r : EmptyRectB n, S₁.sign r = f r.src * f r.tgt * S₂.sign r :=
  ⟨nonempty_signAssignment n, fun S₁ S₂ => SignAssignment.exists_gauge S₁ S₂⟩

end Grid
