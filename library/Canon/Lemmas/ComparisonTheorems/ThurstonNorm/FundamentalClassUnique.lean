/-
Uniqueness of the relative fundamental class of a compact oriented manifold with boundary.
-/
import Canon.Lemmas.TopManifold.RelativeFundamentalClassExists

/-!
# Uniqueness of relative fundamental classes

Two classes of top degree of a compact manifold modulo its boundary that agree at every interior
point are equal: a collar retracts to the boundary, and a class modulo the collar is detected at the
points of its complement, which is compact.

## Main results

* `ComparisonTheorems.ThurstonNorm.eq_of_isRelativeFundamentalClass`: uniqueness.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold
open scoped unitInterval

universe u v

namespace ComparisonTheorems.ThurstonNorm

variable {R : Type v} [CommRing R] {M : Type u} [TopologicalSpace M]

/-- **Uniqueness of the relative fundamental class.**  A compact manifold has at most one relative
fundamental class for an `R`-orientation of its interior. -/
theorem eq_of_isRelativeFundamentalClass [CompactSpace M] {n : ℕ}
    (hM : IsTopologicalManifold (n + 1) M)
    {μ : ROrientation R (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ}
    {z z' : relativeHomology R (univ : Set M) (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)}
    (hz : IsRelativeFundamentalClass μ z) (hz' : IsRelativeFundamentalClass μ z') : z = z' := by
  have := hM.t2Space
  let Y : Set M := manifoldBoundary (n + 1) M
  obtain ⟨k, hk, hk0, -, hop⟩ : ∃ k : C(Y × I, M), IsClosedEmbedding k ∧
      (∀ q, k (q, 0) = q) ∧ (∀ q t, k (q, t) ∈ Y → t = 0) ∧
        IsOpen (k '' {p | (p.2 : ℝ) < 1}) := exists_boundaryCollar hM
  let V : Set M := k '' {p | (p.2 : ℝ) < 1}
  have hYV : MapsTo (ContinuousMap.id M) Y Vᶜᶜ := fun w hw h =>
    h ⟨(⟨w, hw⟩, 0), show ((0 : I) : ℝ) < 1 from one_pos, hk0 _⟩
  have hdet : IsDetectedAlong R (n + 1) Vᶜ :=
    (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R (fun x => by
      obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart x
      exact ⟨Φ.source, fun z => Φ z, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩)
      hop.isClosed_compl.isCompact).2
  have := relativeHomology.isIso_map_of_quasiIso R (ContinuousMap.id M) (subset_univ Y)
    (subset_univ Vᶜᶜ) (mapsTo_univ _ _) hYV (quasiIso_singularChainMap_restrictPair_id_self R _)
    (quasiIso_inclusion_collar_lt hk.toIsEmbedding hk0 one_pos (compl_compl V) _) (n + 1)
  refine (ConcreteCategory.bijective_of_isIso (relativeHomology.map R (ContinuousMap.id M)
    (subset_univ Y) (subset_univ Vᶜᶜ) (mapsTo_univ _ _) hYV (n + 1))).1
      (sub_eq_zero.1 (hdet _ fun y hy => ?_))
  have hyY : y ∉ Y := fun h => hYV h hy
  have e := fun w : relativeHomology R (univ : Set M) Y (subset_univ _) (n + 1) =>
    congrArg (fun φ => φ.hom w) (relativeHomology.map_id_comp_map_id R (subset_univ Y)
      (subset_univ Vᶜᶜ) (subset_univ ({y}ᶜ : Set M)) (mapsTo_univ _ _) hYV (mapsTo_univ _ _)
      (fun _ hw => compl_subset_compl.2 (singleton_subset_iff.2 hy) hw) (mapsTo_univ _ _)
      (mapsTo_id_compl_singleton_val ⟨y, hyY⟩) (n + 1))
  rw [map_sub]
  exact sub_eq_zero.2 (((e z).trans (hz ⟨y, hyY⟩)).trans ((e z').trans (hz' ⟨y, hyY⟩)).symm)

end ComparisonTheorems.ThurstonNorm
