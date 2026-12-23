import Canon.AlgebraicTopology.Manifold.Orientation

universe u

namespace TopCat.OrientationFurtherChecks3

open CategoryTheory

variable (R : Type u) [CommRing R]

/-- The restrictions compose: `ρ_K^L ∘ ρ_L^N = ρ_K^N` for `K ⊆ L ⊆ N`.
Original citation: Milnor, Stasheff, Characteristic Classes, p. 266.
See more: Powell, Algebraic Topology IV.
Catalogue: ht-def-orientation-of-a-manifold. -/
theorem localHomologyRestrict_comp (X : TopCat.{u}) {K L N : Set X} (hKL : K ⊆ L) (hLN : L ⊆ N)
    (n : ℤ) : localHomologyRestrict R X hLN n ≫ localHomologyRestrict R X hKL n =
      localHomologyRestrict R X (hKL.trans hLN) n := by
  rw [localHomologyRestrict, localHomologyRestrict, localHomologyRestrict, ← Functor.map_comp]
  exact congrArg _ (Arrow.hom_ext _ _ (by ext; rfl) (by ext; rfl))

/-- The restrictions compose, on elements: `ρ_K^L (ρ_L^N z) = ρ_K^N z` for `K ⊆ L ⊆ N`.
Original citation: Milnor, Stasheff, Characteristic Classes, p. 266.
See more: Powell, Algebraic Topology IV.
Catalogue: ht-def-orientation-of-a-manifold. -/
theorem localHomologyRestrict_comp_apply (X : TopCat.{u}) {K L N : Set X} (hKL : K ⊆ L)
    (hLN : L ⊆ N) (n : ℤ) (z : (relativeSingularHomologyFunctor R n).obj (pair X Nᶜ)) :
    (localHomologyRestrict R X hKL n).hom ((localHomologyRestrict R X hLN n).hom z) =
      (localHomologyRestrict R X (hKL.trans hLN) n).hom z := by
  rw [← localHomologyRestrict_comp R X hKL hLN n, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- On a space `M` each point of which has an open neighbourhood homeomorphic to `ℝⁿ`, a family
of local orientations `μ` meets the open-set form of the consistency clause at `x` (an open
`B ∋ x` and `μ_B ∈ H_n(M | B)` with `ρ_y(μ_B) = μ_y` for `y ∈ B`) iff it meets Milnor–Stasheff's
(a compact neighbourhood `N` of `x` and `μ_N ∈ H_n(M | N)` with `ρ_y(μ_N) = μ_y` for `y ∈ N`).
Original citation: Milnor, Stasheff, Characteristic Classes, p. 269.
See more: Powell, Algebraic Topology IV; Cohen, Bundles, Homotopy, and Manifolds, Definition 1.2;
Cohen, Bundles, Manifolds, and Homotopy.
Catalogue: ht-def-orientation-of-a-manifold. -/
theorem exists_open_class_iff_exists_compact_class (M : TopCat.{0}) (n : ℕ)
    (hM : ∀ x : M, ∃ U : TopologicalSpace.Opens M, x ∈ U ∧
      Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)))
    (μ : ∀ x : M, LocalOrientation ℤ M n x) (x : M) :
    (∃ B : TopologicalSpace.Opens M, x ∈ B ∧
      ∃ μB : (relativeSingularHomologyFunctor ℤ n).obj (pair M (B : Set M)ᶜ),
      ∀ y (hy : y ∈ B), (μ y).1 =
        (localHomologyRestrict ℤ M (Set.singleton_subset_iff.2 hy) n).hom μB) ↔
    (∃ N : Set M, IsCompact N ∧ N ∈ nhds x ∧
      ∃ μN : (relativeSingularHomologyFunctor ℤ n).obj (pair M Nᶜ),
      ∀ y (hy : y ∈ N), (μ y).1 =
        (localHomologyRestrict ℤ M (Set.singleton_subset_iff.2 hy) n).hom μN) := by
  constructor
  · rintro ⟨B, hxB, μB, hμ⟩
    obtain ⟨U, hxU, ⟨e⟩⟩ := hM x
    have : LocallyCompactSpace U := e.isOpenEmbedding.locallyCompactSpace
    have hV : IsOpen (Subtype.val ⁻¹' (B : Set M) : Set U) :=
      continuous_subtype_val.isOpen_preimage _ B.isOpen
    obtain ⟨K, hKx, hKV, hKc⟩ := local_compact_nhds (hV.mem_nhds (show (⟨x, hxU⟩ : U).1 ∈ B
      from hxB))
    have hNB : Subtype.val '' K ⊆ (B : Set M) := by
      rintro _ ⟨p, hp, rfl⟩
      exact hKV hp
    refine ⟨Subtype.val '' K, hKc.image continuous_subtype_val,
      U.isOpen.isOpenMap_subtype_val.image_mem_nhds hKx,
      (localHomologyRestrict ℤ M hNB n).hom μB, fun y hy => ?_⟩
    rw [hμ y (hNB hy)]
    exact (localHomologyRestrict_comp_apply ℤ M _ hNB n μB).symm
  · rintro ⟨N, -, hNx, μN, hμ⟩
    refine ⟨⟨interior N, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hNx,
      (localHomologyRestrict ℤ M interior_subset n).hom μN, fun y hy => ?_⟩
    rw [hμ y (interior_subset hy)]
    exact (localHomologyRestrict_comp_apply ℤ M _ interior_subset n μN).symm

end TopCat.OrientationFurtherChecks3
