import Canon.LanglandsStatement.SatakeFunctor.FactorisationOperad
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing

/-!
# Tuples of points with disjoint clusters

## Main definitions

* `LanglandsStatement.IsClusterDisjoint X c x`: points of different clusters of a colour have
  disjoint graphs.
-/

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- A tuple of points with the labels of a colour in which the points of different clusters have
disjoint graphs.

See more: zhu-intro-affine-grassmannians p.44 ; zhu-intro-affine-grassmannians p.38 -/
def IsClusterDisjoint (c : FactorisationColour.{w}) {R : CommAlgCat.{u} k}
    (x : c.Label → (testScheme R ⟶ X)) : Prop :=
  ∀ i j, ¬ c.cluster i j →
    LiesOffGraphs (fun _ : PUnit.{1} => (x i).left) (𝟙 _) (x j).left

end LanglandsStatement
