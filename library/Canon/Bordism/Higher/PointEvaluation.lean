import Canon.Bordism.Higher.FramedPoint
import Canon.HigherCat.MonoidalFun

/-!
# Evaluation of field theories at the point

A field theory with values in a symmetric monoidal `(∞, n)`-category `C`, presented by a functor
from Segal's category `Γ` to `n`-uple simplicial spaces, is a symmetric monoidal functor from a
bordism category to `C`.  These functors are the objects of the `n`-uple simplicial space
`HigherCat.symmMonoidalFun`, whose level `(0, …, 0)` is the space of field theories.  Evaluation
at the point sends a field theory `Z` to the object `Z(∗)` of `C`; it is a map from the space of
field theories to the space of objects of `C`, the map that the cobordism hypothesis is about.

## Main definitions

* `HigherBord.PBordStrGamma.evalPoint x b C`: evaluation of the field theories on bordisms with
  an `(X, E)`-structure at the point with the structure given by an orthonormal frame `b` of the
  fibre of `E` over `x`.
* `HigherBord.PBordFrGamma.evalPoint n C`: evaluation of the framed field theories at the point
  with its standard framing.
-/

open CategoryTheory Opposite Bundle

namespace HigherBord

open HigherCat

/-- Evaluation of field theories on bordisms with an `(X, E)`-structure at a point with such a
structure.  Here `x` is a point of `X` and `b` an orthonormal basis of the fibre of `E` over `x`,
together a point of the bundle of orthonormal frames of `E`, and `C` is a functor from Segal's
category `Γ` to `n`-uple simplicial spaces.  The map goes from the space of symmetric monoidal
functors from the bordisms with an `(X, E)`-structure to `C`, the space of objects of the
`n`-uple simplicial space of these functors, to the space of objects of `C⟨1⟩`, and it sends a
field theory `Z` to its value on the point with the `(X, E)`-structure determined by `b`.  As
the frame varies, these values are the restriction of the field theory to the manifolds
consisting of one point, an equivariant map on the frames (`PBordStrGamma.restrictFrames`).

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: Remark 2.4.19's restriction at each point (x, b) of the frame bundle, on spaces of objects (levels (0, …, 0)), equivariant by `restrictFrames`; a standard size setting: X, E small, C is any small Γ-object (values in simplicial sets of the bordisms' universe), as in Remark 2.4.2. -/
noncomputable def PBordStrGamma.evalPoint {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core ⟶
      (C.obj (1 : ℕ)).core :=
  symmMonoidalFun.evalObj C (PBordStrGamma.point x b)

/-- Evaluation of framed field theories at the point.  For a functor `C` from Segal's category
`Γ` to `n`-uple simplicial spaces, this is the map from the space of symmetric monoidal functors
from the `n`-framed bordisms to `C`, the space of objects of the `n`-uple simplicial space of
these functors, to the space of objects of `C⟨1⟩` that sends a field theory `Z` to its value
`Z(∗)` on the point with its standard framing.  When the values of `C` are complete `n`-fold
Segal spaces, these spaces of objects are the underlying `∞`-groupoids, and the map is the one
that the evaluation functor at the point induces on them.

See more: ayala-francis-cobordism-hypothesis p.28
See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: ev_∗ on spaces of objects (levels (0, …, 0)), Lurie's φ when the functors form an ∞-groupoid; bordisms and point as in Calaque–Scheimbauer; a standard size setting: C is any small Γ-object (values in simplicial sets of the bordisms' universe), as in Remark 2.4.2. -/
noncomputable def PBordFrGamma.evalPoint (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (symmMonoidalFun (PBordFrGamma n n) C).core ⟶ (C.obj (1 : ℕ)).core :=
  symmMonoidalFun.evalObj C (PBordFrGamma.point n)

end HigherBord
