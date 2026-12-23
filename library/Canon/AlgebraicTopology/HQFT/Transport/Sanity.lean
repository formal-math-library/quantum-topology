import Canon.AlgebraicTopology.HQFT.Transport

noncomputable section

namespace HQFT.Sanity

universe u v

open HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- A transport homotopy of a nonempty X-manifold determines the path it follows: transports of
`M` along `α` and along `β` with the same homotopy force `α = β`. -/
theorem xManifold_transport_path_eq {y : X} {α β : Path x y} {M : XManifold.{u} X x n}
    [Nonempty M.M] (F : M.Transport α) (G : M.Transport β) (h : F.homotopy = G.homotopy) :
    α = β := by
  obtain ⟨m⟩ := ‹Nonempty M.M›
  obtain ⟨p, ⟨hp, _⟩, _⟩ := M.existsUnique_basepoint m
  ext t
  rw [← F.homotopy_basepoint p hp t, ← G.homotopy_basepoint p hp t, h]

/-- The transport `M^α` of an X-manifold is freely homotopic to `M`: the transport homotopy is a
homotopy from the characteristic map of `M` to that of `M^α`. -/
theorem xManifold_transport_homotopic {y : X} {α : Path x y} {M : XManifold.{u} X x n}
    (F : M.Transport α) : M.charMap.Homotopic F.result.charMap :=
  ⟨{ toContinuousMap := F.homotopy.comp ContinuousMap.prodSwap
     map_zero_left := F.homotopy_zero
     map_one_left := fun _ => rfl }⟩

/-- The transport `W^α` of an X-cobordism is freely homotopic to `W`: the transport homotopy is a
homotopy from the characteristic map of `W` to that of `W^α`. -/
theorem xCobordism_transport_homotopic {y : X} {α : Path x y} {W : XCobordism.{u} X x n}
    (G : W.Transport α) : W.charMap.Homotopic G.result.charMap :=
  ⟨{ toContinuousMap := G.homotopy.comp ContinuousMap.prodSwap
     map_zero_left := G.homotopy_zero
     map_one_left := fun _ => rfl }⟩

end HQFT.Sanity
