import Canon.Geometry.Manifold.Instances.Grassmannian.Stable.Widening.UnionTopology

example (U : Set (BO 1)) (hU : IsOpen U) :
    IsOpen (Grassmannian.toBO (n := 1) (k := 3) ⁻¹' U) :=
  (BO.isOpen_iff_toBO U).1 hU 3

example (f : BO 1 → ℝ) (hf : ∀ k, Continuous (f ∘ Grassmannian.toBO (n := 1) (k := k))) :
    IsOpen {L : BO 1 | 0 < f L} :=
  (BO.isOpen_iff_toBO _).2 fun k ↦ isOpen_lt continuous_const (hf k)
