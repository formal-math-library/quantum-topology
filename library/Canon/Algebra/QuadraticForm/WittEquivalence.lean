/-
Witt equivalence of metric groups: two metric groups are equivalent when their anisotropic metric
groups are isometric.
-/
import Canon.Algebra.QuadraticForm.MetricGroup

/-!
# Witt equivalence of metric groups

* `MetricGroup.IsWittEquivalent G H`: the metric groups `G` and `H` are Witt equivalent, that is,
  an anisotropic metric group of `G` and an anisotropic metric group of `H` are isometric.

`Sanity.lean` shows that the choice of the two anisotropic metric groups does not matter, that
this is an equivalence relation compatible with orthogonal sums, and that it agrees with
`MetricGroup.WittEquiv`, stated through a chosen maximal isotropic subgroup, with having a common
m-subquotient, and with stable equivalence; the classes of the hyperbolic plane, of the semion
and of its inverse are told apart.
-/

universe u v

namespace MetricGroup

variable {k : Type v} [Field k]

/-- Two metric groups `G` and `H` with values in the units of a field `k` are **Witt equivalent**,
or simply equivalent, when the anisotropic metric group corresponding to `G` and the one
corresponding to `H` are isomorphic as metric groups: there are metric groups `A` and `B`, where
`A` is an anisotropic metric group of `G` and `B` is one of `H`, and an isomorphism of groups
from `A` to `B` which carries the quadratic form of `A` to that of `B`.

The anisotropic metric group of a metric group is determined up to isomorphism only. Any two of
them are isometric, so the condition holds for one choice of `A` and `B` exactly when it holds
for every choice.

Convention: the forms take values in the units of an arbitrary field `k`, where the source takes `k` algebraically closed of characteristic zero.

See more: dgno-braided-fusion-i p.79
See more: dgno-braided-fusion-i p.79 -/
def IsWittEquivalent (G H : MetricGroup.{u} kˣ) : Prop :=
  ∃ A B : MetricGroup.{u} kˣ, A.IsAnisotropicSubquotientOf G ∧ B.IsAnisotropicSubquotientOf H ∧
    Nonempty (A.form.IsometryEquiv B.form)

end MetricGroup
