import Canon.Geometry.Manifold.Instances.Stiefel

noncomputable section

namespace EuclideanSpace

/-- The standard inclusion `ℝⁿ ⊂ ℝⁿ⁺¹` of the `n`-th stage of `ℝ^∞` into the next:
`(x₀, …, x_{n-1}) ↦ (x₀, …, x_{n-1}, 0)`, appending a zero last coordinate. It is a linear
isometry, so it carries orthonormal frames to orthonormal frames. The new coordinate is the last
one, as in `RealInfinity.stage`, so that the expanding union `ℝ¹ ⊂ ℝ² ⊂ ⋯` is `ℝ^∞`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.3.
See more: May, A Concise Course in Algebraic Topology, Chapter 23, §1; Friedman, Singular intersection
homology, B.1.
Catalogue: ht-def-stable-stiefel-manifold. -/
def stageInclusion (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun x := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => x i) 0)
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
  map_smul' c x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp [PiLp.toLp_apply, Fin.snoc_castSucc, Fin.snoc_last]

end EuclideanSpace

namespace OrthonormalStiefelManifold

variable {k : ℕ}

/-- The *stabilization* `V_k(ℝⁿ) → V_k(ℝⁿ⁺¹)`: an orthonormal `k`-frame `(v₁, …, v_k)` of `ℝⁿ`
is sent to the frame `(i(v₁), …, i(v_k))` of `ℝⁿ⁺¹`, where `i = EuclideanSpace.stageInclusion n`
appends a zero last coordinate. It is orthonormal because `i` is a linear isometry. These are the
maps of the sequence whose colimit is `V_k(ℝ^∞)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.3.
See more: May, A Concise Course in Algebraic Topology, Chapter 23, §1; Friedman, Singular intersection
homology, B.1.
Catalogue: ht-def-stable-stiefel-manifold. -/
def stabilize {n : ℕ} (v : OrthonormalStiefelManifold ℝ (EuclideanSpace ℝ (Fin n)) k) :
    OrthonormalStiefelManifold ℝ (EuclideanSpace ℝ (Fin (n + 1))) k :=
  ⟨EuclideanSpace.stageInclusion n ∘ v.1, v.2.comp_linearIsometry _⟩

variable (k) in
/-- The relation generating `V_k(ℝ^∞)`: a frame `v ∈ V_k(ℝⁿ)` is identified with its
stabilization `stabilize v ∈ V_k(ℝⁿ⁺¹)`. The equivalence relation it generates identifies a frame
with all its images in the later stages, and nothing else.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.3.
See more: May, A Concise Course in Algebraic Topology, Chapter 23, §1; Friedman, Singular intersection
homology, B.1.
Catalogue: ht-def-stable-stiefel-manifold. -/
def StabilizationRel (a b : Σ n, OrthonormalStiefelManifold ℝ (EuclideanSpace ℝ (Fin n)) k) :
    Prop :=
  ∃ (n : ℕ) (v : OrthonormalStiefelManifold ℝ (EuclideanSpace ℝ (Fin n)) k),
    a = ⟨n, v⟩ ∧ b = ⟨n + 1, stabilize v⟩

end OrthonormalStiefelManifold

/-- The *stable Stiefel manifold* `V_k(ℝ^∞) = colim_{n → ∞} V_k(ℝⁿ)`: the orthonormal `k`-frames
of the stages `ℝⁿ`, `n ≥ 0`, each frame identified with its stabilization in `ℝⁿ⁺¹`, so that a
point is an orthonormal `k`-frame of some `ℝⁿ ⊂ ℝ^∞`. Its topology is
`StableStiefelManifold.instTopologicalSpace`, the colimit (expanding-union) topology. `V_0(ℝ^∞)`
is a point; for `k ≥ 1` only the stages `n ≥ k` are nonempty.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.3.
See more: May, A Concise Course in Algebraic Topology, Chapter 23, §1; Friedman, Singular intersection
homology, B.1.
Catalogue: ht-def-stable-stiefel-manifold. -/
def StableStiefelManifold (k : ℕ) : Type :=
  Quot (OrthonormalStiefelManifold.StabilizationRel k)

namespace StableStiefelManifold

/-- The topology of `V_k(ℝ^∞)`: the colimit topology, the quotient of the disjoint-union topology
of the `V_k(ℝⁿ)` (each with the subspace topology of `(ℝⁿ)ᵏ`). A set is open exactly when its
preimage in every stage `V_k(ℝⁿ)` is open: the expanding-union topology.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.3.
See more: May, A Concise Course in Algebraic Topology, Chapter 23, §1; Miller, Lectures on Algebraic
Topology, Example 23.10.
Catalogue: ht-def-stable-stiefel-manifold. -/
instance instTopologicalSpace (k : ℕ) : TopologicalSpace (StableStiefelManifold k) :=
  inferInstanceAs (TopologicalSpace (Quot (OrthonormalStiefelManifold.StabilizationRel k)))

/-- The canonical map `V_k(ℝⁿ) → V_k(ℝ^∞)` of the `n`-th stage into the colimit: an orthonormal
`k`-frame of `ℝⁿ`, read as a frame of `ℝ^∞`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.14.3.
See more: May, A Concise Course in Algebraic Topology, Chapter 23, §1; Friedman, Singular intersection
homology, B.1.
Catalogue: ht-def-stable-stiefel-manifold. -/
def ofStage {k : ℕ} (n : ℕ) (v : OrthonormalStiefelManifold ℝ (EuclideanSpace ℝ (Fin n)) k) :
    StableStiefelManifold k :=
  Quot.mk (OrthonormalStiefelManifold.StabilizationRel k) ⟨n, v⟩

end StableStiefelManifold
