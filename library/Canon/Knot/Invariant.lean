import Canon.Knot.Basic

/-!
# Invariants of knots and links

An invariant of knots with values in a set `S` is a function from the set of isotopy classes of
knots to `S`, and invariants of links are the functions on the set of equivalence classes of
links.

## Main definitions

* `Knot.Link.Class I M n`: the set of equivalence classes of links with `n` components in `M`;
  for `n = 1` the set of isotopy classes of knots.
* `Knot.Link.Invariant I M n S`: the `S`-valued invariants of links with `n` components in `M`;
  the knot invariants are the case `n = 1`.
-/

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (n : ℕ)

/-- The set of equivalence classes of links with `n` components in `M`: the parametrized links
up to the equivalence of oriented links, `Knot.Link.Equivalent`. For `n = 1` this is the set of
isotopy classes of knots. -/
def Class : Type _ :=
  Quot (Equivalent : Link I M n → Link I M n → Prop)

variable {I M n} in
/-- The equivalence class of a parametrized link. -/
def Class.mk (L : Link I M n) : Class I M n :=
  Quot.mk _ L

/-- An invariant of links with `n` components in `M` with values in a set `S`: a function from
the set of equivalence classes of such links to `S`. A knot invariant with values in `S` is the
case `n = 1`, a function from the set of isotopy classes of knots to `S`.
See more: cdm-vassiliev-book p.41
Convention: knots and links are oriented and their components are not numbered, as in `Knot.Link.Equivalent`; the ambient manifold is any `M`, the source's being `ℝ³`. -/
def Invariant (S : Type*) : Type _ :=
  Class I M n → S

end Knot.Link
