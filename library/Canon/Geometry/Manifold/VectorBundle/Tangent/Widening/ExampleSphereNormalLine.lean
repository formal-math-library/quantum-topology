import Canon.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Instances.Sphere

open Bundle Manifold Metric Set
open scoped ContDiff InnerProductSpace

namespace SphereNormalLine

/-- The differential of the inclusion `ι : Sⁿ → ℝⁿ⁺¹` at `v` has image `DSⁿ_v = v^⊥`, the
orthogonal complement of the line through `v`.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Cohen, Bundles, Manifolds, and Homotopy, proof of Theorem 3.10 (T_xS^n); proof of Theorem
6.21; Ch. 6, §4.3.

Catalogue: ht-con-normal-bundle. -/
theorem range_mfderiv_coe (n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    LinearMap.range (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v :
        TangentSpace (𝓡 n) v →ₗ[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1)))) =
      (ℝ ∙ (v : EuclideanSpace ℝ (Fin (n + 1))))ᗮ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  convert! range_mvfderiv_subtypeVal (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) v

/-- The normal fibre of the unit sphere `Sⁿ ⊂ ℝⁿ⁺¹` at `v` is the line `ℝ v` through `v`: a vector
`w` is orthogonal to the tangent space `DSⁿ_v = v^⊥` exactly when `w` is a multiple of `v`.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Cohen, Bundles, Manifolds, and Homotopy, proof of Theorem 3.10 (T_xS^n); proof of Theorem
6.21; Ch. 6, §4.3.
Catalogue: ht-con-normal-bundle. -/
theorem normalSpace_eq_span (n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    normalSpace (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v =
      ℝ ∙ (v : EuclideanSpace ℝ (Fin (n + 1))) := by
  unfold normalSpace Bundle.orthogonalComplement
  beta_reduce
  exact (congrArg (Submodule.orthogonal (𝕜 := ℝ)) (range_mfderiv_coe n v)).trans
    (Submodule.orthogonal_orthogonal (ℝ ∙ (v : EuclideanSpace ℝ (Fin (n + 1)))))

/-- The inclusion `ι : Sⁿ → ℝⁿ⁺¹` is a smooth immersion: it is `C^∞` and its differential is
injective at every point. So the sphere is an honest smooth manifold in `ℝⁿ⁺¹`.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Etingof, Lie groups and Lie algebras, arXiv:2201.09397, Example 1.20; Cohen, Bundles,
Manifolds, and Homotopy, proof of Theorem 3.10 (T_xS^n).

Catalogue: ht-con-normal-bundle. -/
theorem isSmoothImmersion_coe (n : ℕ) :
    IsSmoothImmersion (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨contMDiff_coe_sphere, fun v => ?_⟩
  convert! injective_mvfderiv_subtypeVal_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) v

/-- The inclusion `ι : Sⁿ → ℝⁿ⁺¹` is a topological embedding: the sphere carries the subspace
topology, so it is a subset `Sⁿ ⊂ ℝⁿ⁺¹` in the usual sense.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Etingof, Lie groups and Lie algebras, arXiv:2201.09397, Example 1.20; Cohen, Bundles,
Manifolds, and Homotopy, proof of Theorem 3.10 (T_xS^n).

Catalogue: ht-con-normal-bundle. -/
theorem isEmbedding_coe (n : ℕ) :
    Topology.IsEmbedding
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) :=
  Topology.IsEmbedding.subtypeVal

/-- The normal bundle of `Sⁿ ⊂ ℝⁿ⁺¹` has rank `1` at every point: its fibre is the line `ℝ v`.
This is `(n + 1) - n`, which for n ≥ 1 is neither `0` (the case `ℝⁿ ⊂ ℝⁿ`) nor `n + 1`
(the case of a point).
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Cohen, Bundles, Manifolds, and Homotopy, proof of Theorem 3.10 (T_xS^n); proof of Theorem
6.21; Ch. 6, §4.3.
Catalogue: ht-con-normal-bundle. -/
theorem finrank_euclideanNormalBundle (n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Module.finrank ℝ (EuclideanNormalBundle (𝓡 n) (n + 1)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v) =
      1 := by
  change Module.finrank ℝ ↥(normalSpace (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v) = 1
  rw [normalSpace_eq_span]
  exact finrank_span_singleton (ne_zero_of_mem_unit_sphere v)

/-- A vector `w ∈ ℝⁿ⁺¹` is normal to the sphere at `v` exactly when it is a real multiple of `v`.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Cohen, Bundles, Manifolds, and Homotopy, proof of Theorem 3.10 (T_xS^n); proof of Theorem
6.21; Ch. 6, §4.3.
Catalogue: ht-con-normal-bundle. -/
theorem mem_normalSpace_iff (n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    w ∈ normalSpace (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v ↔
      ∃ a : ℝ, a • (v : EuclideanSpace ℝ (Fin (n + 1))) = w :=
  (SetLike.ext_iff.1 (normalSpace_eq_span n v) w).trans Submodule.mem_span_singleton

/-- The radial vector `v` itself is normal to the sphere at `v`: it lies in the normal fibre, and
it is not zero.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Cohen, Bundles, Manifolds, and Homotopy, proof of Theorem 3.10 (T_xS^n); proof of Theorem
6.21; Ch. 6, §4.3.
Catalogue: ht-con-normal-bundle. -/
theorem coe_mem_normalSpace (n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (v : EuclideanSpace ℝ (Fin (n + 1))) ∈ normalSpace (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v ∧
      (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by
  refine ⟨?_, ne_zero_of_mem_unit_sphere v⟩
  rw [normalSpace_eq_span]
  exact Submodule.mem_span_singleton_self _

/-- No nonzero tangent vector of the sphere is normal: if `u ∈ T_vSⁿ` has `Dι_v u ≠ 0`, then
`Dι_v u` does not lie in the normal fibre at `v`. The orthogonality of the fibre to `DSⁿ_v` is met
in earnest for n ≥ 1; the statement is vacuous at n = 0.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Cohen, Bundles, Manifolds, and Homotopy, proof of Theorem 3.10 (T_xS^n); proof of Theorem
6.21; Ch. 6, §4.3.
Catalogue: ht-con-normal-bundle. -/
theorem mfderiv_not_mem_normalSpace (n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (u : TangentSpace (𝓡 n) v)
    (hu : mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v u ≠
        0) :
    mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v u ∉
      normalSpace (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
        v := by
  intro hmem
  apply hu
  have h1 := LinearMap.mem_range_self (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v :
      TangentSpace (𝓡 n) v →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1)))) u
  rw [range_mfderiv_coe] at h1
  obtain ⟨a, ha⟩ := (mem_normalSpace_iff n v _).1 hmem
  have h2 : inner ℝ (v : EuclideanSpace ℝ (Fin (n + 1))) (a • (v : EuclideanSpace ℝ (Fin (n + 1))))
      = 0 := by
    rw [ha]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h1
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at h2
  have ha0 : a = 0 := by simpa using h2
  rw [← ha, ha0, zero_smul]
  rfl

/-- The normal fibre moves with the point. On the circle `S¹ ⊂ ℝ²`, the fibre at `e₀ = (1, 0)` is
the horizontal axis, which contains `e₀`.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Cohen, Bundles, Manifolds, and Homotopy, proof of Theorem 3.10 (T_xS^n); proof of Theorem
6.21; Ch. 6, §4.3.
Catalogue: ht-con-normal-bundle. -/
theorem single_zero_mem_normalSpace_circle :
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ∈
      normalSpace (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
        ⟨EuclideanSpace.single 0 1, by simp⟩ := by
  rw [normalSpace_eq_span]
  exact Submodule.mem_span_singleton_self _

/-- The normal fibre moves with the point. On the circle `S¹ ⊂ ℝ²`, the fibre at `e₁ = (0, 1)` is
the vertical axis, which does not hold `e₀ = (1, 0)`; so the fibres at `e₀` and `e₁` differ.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Cohen, Bundles, Manifolds, and Homotopy, proof of Theorem 3.10 (T_xS^n); proof of Theorem
6.21; Ch. 6, §4.3.
Catalogue: ht-con-normal-bundle. -/
theorem single_zero_not_mem_normalSpace_circle :
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ∉
      normalSpace (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
        ⟨EuclideanSpace.single 1 1, by simp⟩ := by
  rw [mem_normalSpace_iff]
  rintro ⟨a, ha⟩
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) ha
  simp at h0

/-- On the circle `S¹ ⊂ ℝ²` at `e₀ = (1, 0)`, the vector `e₁ = (0, 1)` is tangent (it lies in the
image of `Dι` at `e₀`) and is not normal (it does not lie in the normal fibre at `e₀`).
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Cohen, Bundles, Manifolds, and Homotopy, proof of Theorem 3.10 (T_xS^n); proof of Theorem
6.21; Ch. 6, §4.3.
Catalogue: ht-con-normal-bundle. -/
theorem single_one_tangent_not_normal_circle :
    (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ∈
      LinearMap.range (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
        ⟨EuclideanSpace.single 0 1, by simp⟩ :
        TangentSpace (𝓡 1) (⟨EuclideanSpace.single 0 1, by simp⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →ₗ[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) ∧
    (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ∉
      normalSpace (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
        ⟨EuclideanSpace.single 0 1, by simp⟩ := by
  refine ⟨?_, ?_⟩
  · rw [range_mfderiv_coe]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2
      (by simp [EuclideanSpace.inner_single_left])
  · rw [mem_normalSpace_iff]
    rintro ⟨a, ha⟩
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) ha
    simp at h1

end SphereNormalLine
