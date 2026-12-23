import Canon.AlgebraicTopology.Manifold.Orientation

open CategoryTheory TopologicalSpace TopCat

universe u

namespace ManifoldOrientationFurtherChecks4

/-- The restrictions `H_n(X | L) → H_n(X | K) → H_n(X | J)` compose to `H_n(X | L) → H_n(X | J)`.
Catalogue: ht-def-orientation-of-a-manifold. -/
theorem localHomologyRestrict_comp {R : Type u} [CommRing R] (X : TopCat.{u}) {J K L : Set X}
    (hJK : J ⊆ K) (hKL : K ⊆ L) (n : ℤ)
    (c : (relativeSingularHomologyFunctor R n).obj (pair X Lᶜ)) :
    (localHomologyRestrict R X hJK n).hom ((localHomologyRestrict R X hKL n).hom c) =
      (localHomologyRestrict R X (hJK.trans hKL) n).hom c := by
  rw [← ModuleCat.comp_apply, localHomologyRestrict, localHomologyRestrict, localHomologyRestrict,
    ← Functor.map_comp]
  rfl

/-- Hatcher's form (p. 234) of local consistency gives the module's: if
each `x` lies in a ball `B'` of
finite radius in a chart `U ≃ ℝⁿ` with a generator `μ_B'` of `H_n(M | B'; ℤ)` restricting to
every `μ_y`, `y ∈ B'`, then each `x` has an open neighbourhood `B` and a class `μ_B` restricting to
every `μ_y`, `y ∈ B` (take `B = B'`).
Catalogue: ht-def-orientation-of-a-manifold. -/
theorem locallyConsistent_of_chartBall (M : TopCat.{0}) (n : ℕ)
    (μ : ∀ x : M, LocalOrientation ℤ M n x)
    (h : ∀ x : M, ∃ (U : Opens M) (φ : U ≃ₜ EuclideanSpace ℝ (Fin n))
      (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧
      x ∈ (Subtype.val '' (φ ⁻¹' Metric.ball c r) : Set M) ∧
      ∃ g : (relativeSingularHomologyFunctor ℤ n).obj
          (pair M (Subtype.val '' (φ ⁻¹' Metric.ball c r) : Set M)ᶜ),
        Function.Bijective (LinearMap.toSpanSingleton ℤ _ g) ∧
        ∀ y (hy : y ∈ (Subtype.val '' (φ ⁻¹' Metric.ball c r) : Set M)),
          (μ y).1 = (localHomologyRestrict ℤ M (Set.singleton_subset_iff.2 hy) n).hom g) :
    ∀ x : M, ∃ B : Opens M, x ∈ B ∧
      ∃ g : (relativeSingularHomologyFunctor ℤ n).obj (pair M (B : Set M)ᶜ),
      ∀ y (hy : y ∈ B), (μ y).1 =
        (localHomologyRestrict ℤ M (Set.singleton_subset_iff.2 hy) n).hom g := by
  intro x
  obtain ⟨U, φ, c, r, -, hx, g, -, hg⟩ := h x
  exact ⟨⟨_, U.isOpen.isOpenMap_subtype_val _ (Metric.isOpen_ball.preimage φ.continuous)⟩,
    hx, g, hg⟩

/-- On a space locally homeomorphic to `ℝⁿ`, the module's local consistency gives chart balls
as in Hatcher's form (p. 234): each `x` lies in a ball `B'` of finite
radius in a chart `U ≃ ℝⁿ` with a class
`μ_B' ∈ H_n(M | B'; ℤ)` restricting to every `μ_y`, `y ∈ B'` (the restriction of `μ_B`).
Not claimed: that `μ_B'` is a generator of `H_n(M | B'; ℤ)`.
Catalogue: ht-def-orientation-of-a-manifold. -/
theorem exists_chartBall_class_of_locallyConsistent (M : TopCat.{0}) (n : ℕ)
    (hM : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)))
    (μ : ∀ x : M, LocalOrientation ℤ M n x)
    (h : ∀ x : M, ∃ B : Opens M, x ∈ B ∧
      ∃ g : (relativeSingularHomologyFunctor ℤ n).obj (pair M (B : Set M)ᶜ),
      ∀ y (hy : y ∈ B), (μ y).1 =
        (localHomologyRestrict ℤ M (Set.singleton_subset_iff.2 hy) n).hom g) :
    ∀ x : M, ∃ (U : Opens M) (φ : U ≃ₜ EuclideanSpace ℝ (Fin n))
      (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧
      x ∈ (Subtype.val '' (φ ⁻¹' Metric.ball c r) : Set M) ∧
      ∃ g : (relativeSingularHomologyFunctor ℤ n).obj
          (pair M (Subtype.val '' (φ ⁻¹' Metric.ball c r) : Set M)ᶜ),
        ∀ y (hy : y ∈ (Subtype.val '' (φ ⁻¹' Metric.ball c r) : Set M)),
          (μ y).1 = (localHomologyRestrict ℤ M (Set.singleton_subset_iff.2 hy) n).hom g := by
  intro x
  obtain ⟨B, hxB, g, hg⟩ := h x
  obtain ⟨U, hxU, ⟨φ⟩⟩ := hM x
  have hV : IsOpen (φ.symm ⁻¹' (Subtype.val ⁻¹' (B : Set M))) :=
    (B.isOpen.preimage continuous_subtype_val).preimage φ.symm.continuous
  have hxV : φ ⟨x, hxU⟩ ∈ φ.symm ⁻¹' (Subtype.val ⁻¹' (B : Set M)) := by
    rw [Set.mem_preimage, Homeomorph.symm_apply_apply]
    exact hxB
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV _ hxV
  have hsub : (Subtype.val '' (φ ⁻¹' Metric.ball (φ ⟨x, hxU⟩) r) : Set M) ⊆ B := by
    rintro _ ⟨z, hz, rfl⟩
    have := hball hz
    simpa only [Set.mem_preimage, Homeomorph.symm_apply_apply] using this
  refine ⟨U, φ, φ ⟨x, hxU⟩, r, hr, ⟨⟨x, hxU⟩, Metric.mem_ball_self hr, rfl⟩,
    (localHomologyRestrict ℤ M hsub n).hom g, fun y hy => ?_⟩
  rw [localHomologyRestrict_comp, hg y (hsub hy)]

end ManifoldOrientationFurtherChecks4
