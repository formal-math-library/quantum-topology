import Canon.Geometry.Manifold.Corners


namespace OpenPartialHomeomorph

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

def IsChartAtOfIndex (φ : OpenPartialHomeomorph X (EuclideanQuadrant m)) (x : X) (p : ℕ) :
    Prop :=
  x ∈ φ.source ∧ φ.cornerIndex x = p

end OpenPartialHomeomorph
