/-
The steps of the triangle maps and the basepoint of the manifold.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep

/-!
# Steps with another basepoint of the manifold

The data for triangles and the steps of the triangle maps see the basepoints of the diagrams but not
the chosen point of the manifold, which only the vertices of the system fix.

## Main definitions

* `FloerAnalysis.UpperTriangleStep.withBasepoint`, `LowerTriangleStep.withBasepoint`: the same step
  for another chosen point of the manifold.
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-- The same data for triangles for another chosen point of the manifold. -/
def TripleData.withBasepoint (τ : TripleData D) (b : X.carrier) :
    TripleData (X := { X with basepoint := b }) D :=
  { third := τ.third
    isTripleDiagram := τ.isTripleDiagram
    transverse_lower := τ.transverse_lower
    transverse_upper := τ.transverse_upper
    no_triple_point := τ.no_triple_point
    marked := τ.marked
    basepoint_mem := τ.basepoint_mem
    nearDiagonal := τ.nearDiagonal
    metric := τ.metric
    exists_isNearlySymmetric := τ.exists_isNearlySymmetric
    meetsEveryRegion := τ.meetsEveryRegion
    disjoint_closure := τ.disjoint_closure }

/-- The same change of the upper circles for another chosen point of the manifold. -/
def UpperTriangleStep.withBasepoint (σ : UpperTriangleStep f s D J D' J') (b : X.carrier) :
    UpperTriangleStep (X := { X with basepoint := b }) f s D J D' J' :=
  { toTripleData := σ.toTripleData.withBasepoint b
    surfaceEquiv := σ.surfaceEquiv
    holomorphic := σ.holomorphic
    bodies_eq := σ.bodies_eq
    inclusion_eq := σ.inclusion_eq
    lower_eq := σ.lower_eq
    upper_eq := σ.upper_eq
    isEquivalent := σ.isEquivalent
    isAdmissible := σ.isAdmissible
    output := σ.output
    intertwines := σ.intertwines
    isNearlySymmetric := σ.isNearlySymmetric }

/-- The same change of the lower circles for another chosen point of the manifold. -/
def LowerTriangleStep.withBasepoint (σ : LowerTriangleStep f s D J D' J') (b : X.carrier) :
    LowerTriangleStep (X := { X with basepoint := b }) f s D J D' J' :=
  { toTripleData := σ.toTripleData.withBasepoint b
    surfaceEquiv := σ.surfaceEquiv
    holomorphic := σ.holomorphic
    bodies_eq := σ.bodies_eq
    inclusion_eq := σ.inclusion_eq
    lower_eq := σ.lower_eq
    upper_eq := σ.upper_eq
    isEquivalent := σ.isEquivalent
    isAdmissible := σ.isAdmissible
    output := σ.output
    intertwines := σ.intertwines
    isNearlySymmetric := σ.isNearlySymmetric }

/-- The two steps have the same maps. -/
theorem isMap_withBasepoint_iff (b : X.carrier)
    {m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D'.homology J' f (D'.spinGenerators s)} :
    (∀ σ : UpperTriangleStep f s D J D' J', (σ.withBasepoint b).IsMap m ↔ σ.IsMap m) ∧
      ∀ σ : LowerTriangleStep f s D J D' J', (σ.withBasepoint b).IsMap m ↔ σ.IsMap m :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

end FloerAnalysis

end
