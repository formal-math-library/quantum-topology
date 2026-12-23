import Canon.DerivedGeometry.ArtinStack
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SectionAlgebra
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints

/-!
# Charts by regular retractions

For `f : V ⟶ X` with a section `s` and `g : U ⟶ V`, a chart consists of smooth algebras `A`, `B`
and `C`, a map `A ⟶ B` with a retraction cut out by a regular sequence, a map `B ⟶ C` and
compatible points of `X`, `V` and `U`, of which the affine of the point of `X` is the base change
of `s` to that of the point of `V`.  The base change to `U` is then the Koszul algebra of the
images of the sequence in `C`.

## Main definitions

* `DerivedGeometry.Prestack.KoszulChart f s g`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X V U : Prestack k}

/-- A chart of `X ×_V U` by a regular retraction and smooth points of `X` and `U`. -/
structure KoszulChart (f : V ⟶ X) (s : X ⟶ V) (g : U ⟶ V) where
  /-- the algebra of the point of `X` -/
  A : CommAlgCat.{u} k
  /-- the algebra of the point of `V` -/
  B : CommAlgCat.{u} k
  /-- the algebra of the point of `U` -/
  C : CommAlgCat.{u} k
  smooth_A : Algebra.Smooth k A
  smooth_B : Algebra.Smooth k B
  smooth_C : Algebra.Smooth k C
  /-- the map of `f` -/
  sigma : A ⟶ B
  /-- the map of `s` -/
  eps : B ⟶ A
  /-- the map of `g` -/
  gamma : B ⟶ C
  /-- the regular sequence -/
  retraction : RegularRetraction sigma eps
  /-- the point of `X` -/
  x : X.points _⦋0⦌
  /-- the point of `V` -/
  v : V.points _⦋0⦌
  /-- the point of `U` -/
  w : U.points _⦋0⦌
  x_proj : X.proj.app _ x = discreteVertex A
  v_proj : V.proj.app _ v = discreteVertex B
  w_proj : U.proj.app _ w = discreteVertex C
  /-- the edge of `f` -/
  a : SSet.Edge x ((Hom.points f).app _ v)
  /-- the edge of `s` -/
  e : SSet.Edge v ((Hom.points s).app _ x)
  /-- the edge of `g` -/
  c : SSet.Edge v ((Hom.points g).app _ w)
  a_over : X.proj.app _ a.edge = (discreteEdge sigma).edge
  e_over : V.proj.app _ e.edge = (discreteEdge eps).edge
  c_over : V.proj.app _ c.edge = (discreteEdge gamma).edge
  smooth_x : IsSmoothPoint X x
  smooth_v : IsSmoothPoint V v
  smooth_w : IsSmoothPoint U w
  exists_initial : ∃ q : (pointFibreProduct (Hom.points s) v : SSet.{u + 1}) _⦋0⦌,
    IsStronglyInitial q ∧ q.1.1 = x ∧ (slicePointEdge q.1.2).edge = e.edge

end DerivedGeometry.Prestack
