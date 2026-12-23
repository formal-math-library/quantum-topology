/-
The class NP of decision problems.
-/
import Canon.Complexity.Decision

/-!
# The class NP

`Complexity.InNP enc size Y` says of a single decision problem that it lies in NP. This file
gathers these problems into a class. The instances `a : α` are written as the words `enc a` and
measured by `size a`; a decision problem on them is given by the set `Y` of the instances whose
answer is yes, and `Complexity.classNP enc size` is the set of those `Y` that lie in NP.

## Main definitions

* `Complexity.classNP enc size`: the class NP, a set of sets of instances.
-/

namespace Complexity

/-- The class NP (non-deterministic polynomial time) for the instances `a : α`, written as the
words `enc a` over the alphabet `Γ` and measured by the sizes `size a`. A decision problem on
these instances is given by the set `Y` of the instances whose answer is yes. It belongs to the
class when `Complexity.InNP enc size Y` holds: some verifying machine and some polynomial `p`
are such that `a` lies in `Y` exactly when the machine, started on `a` followed by a suitable
certificate, answers yes, and such that every run of the machine on an instance `a` followed by
any certificate at all is over after at most `p (size a)` steps. The certificate does not count
towards the size.

See more: lackenby-algorithms-3-manifold-theory p.4
See more: lackenby-algorithms-3-manifold-theory p.4
Convention: a decision problem on given instances, with given codes and sizes, is recorded by its set of positive instances; machines, certificates and running times are those of `Complexity.InNP`. -/
def classNP {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) : Set (Set α) :=
  {Y | InNP enc size Y}

end Complexity
