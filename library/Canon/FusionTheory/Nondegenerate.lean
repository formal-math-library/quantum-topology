/-
Nondegenerate braidings of fusion theories.
-/
import Canon.FusionTheory.Braiding

/-!
# Nondegenerate braidings

A braiding of a fusion theory is nondegenerate when the vacuum alone has trivial monodromy with
every label. A unitary premodular category with this property is modular: its Müger centre is
trivial, and equivalently its S-matrix is invertible.
-/

namespace FusionTheory.Braiding

variable {M : Type*} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A braiding of a fusion theory is nondegenerate when for each label `x` other than the vacuum
there is a label `a` whose monodromy with `x`, the double exchange of `x` and `a`, is not the
identity on some of the splitting spaces of `x` and `a`.

See more: kitaev-anyons p.86 -/
def IsNondegenerate (B : T.Braiding) : Prop :=
  ∀ x, x ≠ T.one → ∃ a c, B.R x a c * B.R a x c ≠ 1

end FusionTheory.Braiding
