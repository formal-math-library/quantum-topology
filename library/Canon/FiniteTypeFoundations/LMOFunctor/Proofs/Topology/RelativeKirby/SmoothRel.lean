/-
Homeomorphisms of three-manifolds made smooth relative to a closed set.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular

/-!
# Smoothing a homeomorphism relative to a closed set

A homeomorphism of smooth three-manifolds which is a local diffeomorphism near a closed set whose
complement is relatively compact agrees on that set with a diffeomorphism.  So a homeomorphism of
compact support in an open subset of space agrees near a compact set of regular points with a
diffeomorphism of compact support in the subset.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_diffeomorph_eqOn_of_cover`
* `FiniteTypeFoundations.RelativeKirby.exists_diffeomorph_eqOn_of_support`
-/

open Set Filter Topology Metric
open Canon.Smoothing (regularSet exists_isIsotopicToIdRel_regular)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

section Manifold

variable {M N : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- **A homeomorphism that is regular on a closed set with relatively compact complement agrees
there with a diffeomorphism.** -/
theorem exists_diffeomorph_eqOn_of_cover (f : M ≃ₜ N) {C K : Set M} (hC : IsCompact C)
    (hK : IsClosed K) (hKr : K ⊆ regularSet f) (hcov : C ∪ K = univ) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, EqOn Φ f K := by
  obtain ⟨φ, -, ⟨S, -, hS, hφ⟩, hreg⟩ :=
    exists_isIsotopicToIdRel_regular f hC hK hKr isOpen_univ (subset_univ _)
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ.trans f) := fun p =>
    hreg (hcov.symm ▸ mem_univ p)
  exact ⟨hloc.diffeomorphOfBijective (φ.trans f).bijective,
    fun p hp => congrArg f (hφ fun h => (hS h).2 hp)⟩

end Manifold

/-- **A homeomorphism of compact support in an open set of space agrees on a closed set of
regular points with a diffeomorphism of compact support in the set.** -/
theorem exists_diffeomorph_eqOn_of_support
    (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    {B D A : Set (EuclideanSpace ℝ (Fin 3))} (hB : IsOpen B) (hD : IsCompact D) (hDB : D ⊆ B)
    (hh : ∀ x ∉ D, h x = x) (hA : IsClosed A) (hAr : A ⊆ regularSet h) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
      (L : Set (EuclideanSpace ℝ (Fin 3))),
      IsCompact L ∧ L ⊆ B ∧ (∀ x ∉ L, Φ x = x) ∧ EqOn Φ h A := by
  obtain ⟨L, hL, hDL, hLB⟩ := exists_compact_between hD hB hDB
  have hout : (interior L)ᶜ ⊆ regularSet h := fun x hx =>
    ((Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph x).congr_of_eventuallyEq
      (eventually_of_mem (hD.isClosed.isOpen_compl.mem_nhds fun h' => hx (hDL h')) hh)
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_eqOn_of_cover h hL
    (isOpen_interior.isClosed_compl.union hA) (union_subset hout hAr)
    (eq_univ_of_forall fun x => (em (x ∈ L)).imp id fun hx => .inl fun h' => hx (interior_subset h'))
  refine ⟨Φ, L, hL, hLB, fun x hx => ?_, fun x hx => hΦ (.inr hx)⟩
  rw [hΦ (.inl fun h' => hx (interior_subset h')), hh x fun h' => hx (interior_subset (hDL h'))]

end FiniteTypeFoundations.RelativeKirby

end
