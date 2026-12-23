/-
Object terms over a set of object variables.
-/
import Mathlib.Init

/-!
# The free algebra `Aut(Σ₀)` of object terms

Objects of a free autonomous category are named by terms built from object variables with a
tensor product, a unit and two duals, written as a prefix star and a postfix star.
`CategoryTheory.ObjectTerm X` is the type of these terms on the set `X` of object variables: the
free algebra on `X` for one binary operation, one constant and two unary operations.  The tests
prove its universal property, the absence of equations between terms, and the agreement with the
terms used for the graphical languages of this library.
-/

namespace CategoryTheory

universe u

/-- The set `Aut(Σ₀)` of object terms on a set `X = Σ₀` of object variables: the free algebra on
`X` for the signature with a binary operation `⊗` (`tensor`), a constant `I` (`unit`) and two
unary operations, the prefix star `*s` (`preStar`) and the postfix star `s*` (`postStar`).  A term
is a variable, or `I`, or `s ⊗ t`, `*s` or `s*` for terms `s`, `t`; there are no equations between
terms.

See more: standard textbooks -/
inductive ObjectTerm (X : Type u) : Type u
  /-- An object variable is a term. -/
  | var : X → ObjectTerm X
  /-- The constant `I`. -/
  | unit : ObjectTerm X
  /-- The term `s ⊗ t`. -/
  | tensor : ObjectTerm X → ObjectTerm X → ObjectTerm X
  /-- The term `*s`, with the star before `s`. -/
  | preStar : ObjectTerm X → ObjectTerm X
  /-- The term `s*`, with the star after `s`. -/
  | postStar : ObjectTerm X → ObjectTerm X

end CategoryTheory
