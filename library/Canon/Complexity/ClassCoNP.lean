/-
The class co-NP of decision problems.
-/
import Canon.Complexity.Decision

/-!
# The class co-NP

`Complexity.InCoNP enc size Y` says of a single decision problem that it lies in co-NP. This file
gathers these problems into a class. The instances `a : α` are written as the words `enc a` and
measured by `size a`; a decision problem on them is given by the set `Y` of the instances whose
answer is yes, and `Complexity.classCoNP enc size` is the set of those `Y` that lie in co-NP,
that is, whose complement is the set of positive instances of a problem in NP.

## Main definitions

* `Complexity.classCoNP enc size`: the class co-NP, a set of sets of instances.
-/

namespace Complexity

/-- The class co-NP for the instances `a : α`, written as the words `enc a` over the alphabet
`Γ` and measured by the sizes `size a`. A decision problem on these instances is given by the
set `Y` of the instances whose answer is yes. Its negation is the problem on the same instances,
with the same codes and sizes, that answers yes where the given problem answers no, and no where
it answers yes; its set of positive instances is the complement of `Y`. The given problem
belongs to the class when its negation lies in NP, which is the statement
`Complexity.InCoNP enc size Y`.

See more: lackenby-algorithms-3-manifold-theory p.5
See more: lackenby-algorithms-3-manifold-theory p.5
Convention: a decision problem on given instances, with given codes and sizes, is recorded by its set of positive instances, and its negation by the complementary set. -/
def classCoNP {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) : Set (Set α) :=
  {Y | InCoNP enc size Y}

end Complexity
