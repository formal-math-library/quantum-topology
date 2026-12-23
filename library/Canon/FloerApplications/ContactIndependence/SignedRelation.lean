/-
Maps of Floer groups over the integers that signed relations of generators induce.
-/
import Canon.FloerAnalysis.Naturality.Based
import Canon.FloerAnalysis.Naturality.LevelMap
import Canon.HeegaardFloer.IntegralHomology

/-!
# Signed relations of generators

Let the generators of one diagram be related to those of another, with a sign for each related pair.
A generator goes to the sum of those related to it, each with the sign of the pair.  Where this is a
map of the complexes over the integers, it induces a map of the Floer groups.

## Main definitions

* `FarFloer.ContactIndependence.IsInducedBySignedRelation`: the map of Floer groups.
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.ContactIndependence

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}

/-- A sign at each generator of the first diagram is one for each pair. -/
instance {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {D D' : AnalyticDiagram o} :
    Coe (D.Generator → ℤˣ) (D.Generator → D'.Generator → ℤˣ) :=
  ⟨fun ε x _ => ε x⟩

open Classical in
/-- The coefficient `ε x y` at level difference zero for related generators and zero otherwise. -/
def signedPointCoefficient {G G' : Type*} (r : G → G' → Prop) (ε : G → G' → ℤˣ) (x : G) (y : G')
    (n : ℤ) : ℤ :=
  if n = 0 ∧ r x y then (ε x y : ℤ) else 0

/-- For a relation `r` between the points of two symmetric products, with a sign `ε x y` for each
pair of generators: the linear map `m` of homology over `ℤ[U]` is *induced by the signed relation*,
the map of chains that sends `[x, i]` to the sum of the `ε x y [y, i]`, `y` in `G'` related to `x`.
There is such a map `m`, and then just one, if and only if this map of chains commutes with the
differentials (`FarFloer.ContactIndependence.existsUnique_isInducedBySignedRelation_iff`). For two
coherent orientations of one diagram that differ by the signs `ε` of the generators, the relation of
equality with these signs induces an isomorphism (`StatementNotions.DifferBySigns.exists_equiv`).

See more: standard textbooks
Convention: an auxiliary construction for any relation and any signs; that this map of chains commutes with the differentials is part of being induced; a sum with infinitely many terms is zero. -/
def IsInducedBySignedRelation (r : D.SymProduct → D'.SymProduct → Prop)
    (ε : D.Generator → D'.Generator → ℤˣ) (o : D.Orientations) (o' : D'.Orientations) (f : Flavour)
    (J : D.StructurePath) (J' : D'.StructurePath) (G : Set D.Generator) (G' : Set D'.Generator)
    (m : D.integralHomology o J f G →ₗ[ℤ[X]] D'.integralHomology o' J' f G') : Prop :=
  InducesOnHomology (Finsupp.linearCombination ℤ fun p : G × f.levels =>
    ∑ᶠ q : G' × f.levels, Finsupp.single q
      (signedPointCoefficient (fun (x : G) (y : G') => r x.1.1 y.1.1) (fun x y => ε x.1 y.1) p.1 q.1
        ((p.2 : ℤ) - q.2))) m

end FarFloer.ContactIndependence

end
