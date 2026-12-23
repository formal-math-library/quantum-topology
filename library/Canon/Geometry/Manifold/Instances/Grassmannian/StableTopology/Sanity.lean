import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology

section

open Bundle Module

example (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    RealInfinity.ofEuclidean k x i = x i := by
  show Finsupp.mapDomain Fin.val _ (i : ℕ) = _
  rw [Finsupp.mapDomain_apply Fin.val_injective]
  rfl

example (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    RealInfinity.ofEuclidean k x ∈ RealInfinity.stage k := by
  intro i hi
  show Finsupp.mapDomain Fin.val _ i = 0
  exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => absurd (hj ▸ j.2) (not_lt.2 hi)

end
