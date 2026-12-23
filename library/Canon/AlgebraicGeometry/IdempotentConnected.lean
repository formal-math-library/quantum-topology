/-
Connected affine group schemes, in terms of idempotent functions.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Yoneda

/-!
# Connected affine group schemes, in terms of idempotent functions

An affine scheme `X` with ring of functions `𝒪(X)` is called connected when `0` and `1` are the
only idempotents of `𝒪(X)`.  An affine group scheme over a commutative ring `k` is a functor from
commutative `k`-algebras to groups that is representable, by its ring of functions; it is called
connected when the affine scheme underlying it, the spectrum of its ring of functions, is
connected.

## Main definitions

* `AlgebraicGeometry.Scheme.HasTrivialIdempotents`: `0` and `1` are the only idempotent global
  functions on the scheme.
* `AlgebraicGeometry.AffineGroupScheme.IsIdempotentConnected`: the affine scheme underlying the
  affine group scheme is connected in this sense.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- The scheme `X` is connected, in the sense of idempotents: `0` and `1` are the only elements
`e` of its ring `𝒪(X) = Γ(X, ⊤)` of global functions with `e * e = e`.  The scheme is not
required to be affine. -/
def Scheme.HasTrivialIdempotents (X : Scheme) : Prop :=
  ∀ e : Γ(X, ⊤), e * e = e → e = 0 ∨ e = 1

namespace AffineGroupScheme

variable {k : Type u} [CommRing k]

/-- The affine group scheme `G` over the commutative ring `k` is connected.

Here an affine group scheme over `k` is a functor `G` from the commutative `k`-algebras to the
groups whose underlying functor to sets is representable, by a commutative `k`-algebra `𝒪(G)`;
the affine scheme underlying `G` is `X = Spec 𝒪(G)`, with ring of functions `𝒪(X) = 𝒪(G)`.  An
affine scheme `X` is called connected when `0` and `1` are the only elements `e` of `𝒪(X)` with
`e * e = e` (`AlgebraicGeometry.Scheme.HasTrivialIdempotents`), and the group scheme `G` is
called connected when the affine scheme underlying it is connected in this sense.

Convention: `𝒪(G)` is the representing algebra that Lean chooses, and any other gives the same answer; `k` and its algebras lie in one universe; over the zero ring every affine group scheme is connected in this sense, although its spectrum is empty.

See more: getz-hahn p.9
See more: getz-hahn p.9 -/
def IsIdempotentConnected (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : Prop :=
  (Spec (.of (G ⋙ forget GrpCat).coreprX)).HasTrivialIdempotents

end AffineGroupScheme

end AlgebraicGeometry
