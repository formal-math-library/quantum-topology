/-
The object of the Morita category given by an algebra.
-/
import Canon.HigherCat.HigherMorita

/-!
# The objects of the Morita category

The objects of the Morita category of an infinity-category with `n` compatible tensor products
and good relative tensor products are its algebras with `n` compatible multiplications.  We
say when an object of a Morita category is the one given by a map `A` from the base
`N((Δⁿ)ᵒᵖ)`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace HigherCat

open InfinityCat NUpleSimplicialSpace

variable {n : ℕ} {C : SSet.{u}}

/-- The object of the uple space of all maps given by a map `A : N((Δⁿ)ᵒᵖ) ⟶ C`: the vertex
at the level `((0, …, 0), [0])` that is the composite of `A` with the projection to the base
from the nerve of the opposite of `Δⁿ_{/([0], …, [0])}`.  This projection is an isomorphism,
as `([0], …, [0])` is a terminal object of `Δⁿ`. -/
noncomputable def algObj (A : NDelta.{u} n ⟶ C) : ((algAmbient n).obj C).Obj :=
  homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _ (NDelta.overProj (zeroIndex n) ≫ A)))

/-- An `(n + 1)`-uple simplicial space `X` with an object `x` of it *is a Morita category of*
`p : C ⟶ N((Δⁿ)ᵒᵖ)` *with its object* `A`, where `A` is a map from the base `N((Δⁿ)ᵒᵖ)` to `C`, if
`p` is a `Δⁿ`-monoidal infinity-category each of whose underlying monoidal infinity-categories has
good relative tensor products, `X` is a completion, through a map `i`, of the `(n + 1)`-fold Segal
space underlying an `(n + 1)`-uple Segal space `Y` of composite algebras of `p`, and `x` is the
image under `i` of an object lying over the object of `Y` that is the algebra `A`, regarded as
an algebra over `Δⁿ_{/([0], …, [0])}`.  We also say that `x` is an object given by `A`.  There is
such a pair only if `A` is an algebra of `p`: the objects of the Morita category are the algebras
with `n` compatible multiplications.

Convention: x is an object given by A, said of the pair (X, x), the Morita category with its object A, up to equivalence: the completion map to X and the embedding of the space of algebras are no data, so A fixes x only up to them, by self-equivalences of X; good relative tensor products asked of each underlying monoidal infinity-category; Y uple Segal follows (`isAlgebraObject_iff`).

Like a Morita category itself, the pair `(X, x)` is determined by `p` and `A` up to equivalence:
for two such pairs there are Dwyer–Kan equivalences from a third space to both spaces that send one
object of it to the two objects, up to equivalence, and a Dwyer–Kan equivalence to another complete
space carries such a pair to such a pair.  The space `Y`, its embedding and the completion map are
not arguments.  In a given `X` the algebra `A` determines `x` once the completion map is chosen, and
what is said of `x` must not depend on that choice.  That `Y` is an uple Segal space is no further
requirement on `p`, `X`, `A` or `x`: it follows from the other clauses, by good relative tensor
products, so the predicate is the same with this clause left out.

See more: haugseng-higher-morita p.5 ; haugseng-higher-morita p.28 ; lurie-classification-tft-cobordism-hypothesis p.88 -/
def IsAlgebraObject (p : C ⟶ NDelta.{u} n) (X : NUpleSimplicialSpace.{u} (n + 1))
    (A : NDelta.{u} n ⟶ C) (x : X.Obj) : Prop :=
  IsDeltaMonoidal n p ∧
    (∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r) ∧
    ∃ (Y : NUpleSimplicialSpace.{u} (n + 1)) (i : (underlyingSegal (n + 1)).obj Y ⟶ X)
      (ι : Y ⟶ (algAmbient n).obj C) (y : ((underlyingSegal (n + 1)).obj Y).Obj),
      IsAlgEmbedding p ι ∧ IsNUpleSegal Y ∧ IsCompletion i ∧ objMap i y = x ∧
        objMap ((underlyingSegalCounit (n + 1)).app Y ≫ ι) y = algObj A

end HigherCat
