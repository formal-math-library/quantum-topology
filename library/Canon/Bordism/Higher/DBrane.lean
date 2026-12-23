import Canon.Bordism.Higher.BoundaryTheory
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.GammaComplete

/-!
# Boundary conditions of a field theory

A field theory `Z` on the bordisms with an `(X, E)`-structure is a symmetric monoidal functor
from their bordism category to a symmetric monoidal higher category.  A boundary condition for
`Z`, also called a D-brane for `Z`, is a symmetric monoidal functor on the bordisms with
coloured boundary, the bordisms between manifolds with boundary, whose composite with the
inclusion of the bordisms without coloured boundary is `Z` up to equivalence of symmetric
monoidal functors.  It assigns invariants also to manifolds with boundary.

When the composite is `Z` itself the functor is a boundary theory of `Z` in the strict sense
(`HigherBord.IsBoundaryTheory`).

## Main definitions

* `HigherBord.IsDBrane Zb Z`: the symmetric monoidal functor `Zb` on the bordisms with coloured
  boundary is a boundary condition for the field theory `Z`.
-/

open CategoryTheory Simplicial Opposite

namespace HigherBord

open HigherCat HigherCat.NUpleSimplicialSpace Bundle

/-- The symmetric monoidal functor `Zb` on the bordisms with coloured boundary is a **boundary
condition**, or **D-brane**, for the field theory `Z`, both with values in `B`: the target `B`
is a symmetric monoidal `(∞, d)`-category, a symmetric monoidal complete d-fold Segal space
(`HigherCat.IsSymmetricMonoidalComplete`), and the composite
of `Zb` with the inclusion of the bordisms with an `(X, E)`-structure among the bordisms with
coloured boundary (`PBordStrBdryGamma.inclusion`), which regards a bordism as a bordism with
empty coloured boundary, is `Z` up to equivalence of symmetric monoidal functors.

The composite is the restriction of the homotopy coherent map `Zb` of `Γ`-objects along the
inclusion (`symmMonoidalFun.precomp`), and it is equivalent to `Z` as an object
(`HigherCat.IsEquivalentObj`) of the n-uple simplicial space of symmetric monoidal functors
from the structured bordisms to `B`: the two are isomorphic in its homotopy category.

See more: lurie-classification-tft-cobordism-hypothesis p.103
See more: lurie-classification-tft-cobordism-hypothesis p.103
Convention: the source's case is d = n with structure BO(n); any number d of directions and any tangential structure (X, E) are allowed. Symmetric monoidal functors are coherent maps of Γ-objects, equivalent when isomorphic in the homotopy category of functors. -/
def IsDBrane {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] {n d : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) B).Obj)
    (Z : (symmMonoidalFun (PBordStrGamma F E n d) B).Obj) : Prop :=
  IsSymmetricMonoidalComplete B ∧
    IsEquivalentObj (symmMonoidalFun (PBordStrGamma F E n d) B)
      (objMap (symmMonoidalFun.precomp (PBordStrBdryGamma.inclusion F E n d) B) Zb) Z

end HigherBord
