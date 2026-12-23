/-
Poincaré duality for the intersection numbers of a closed manifold.
-/
import Canon.Lemmas.RelativeCohomology.CupCover
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.MixedLemmas.Duality.Number

/-!
# Dual classes

On a closed oriented manifold of dimension `2k` every homomorphism from the homology in degree `k`
to the integers is the intersection with a class.

## Main results

* `FurtherNotions.Wall.exists_dualClass`
-/

open AlgebraicTopology CategoryTheory Set TopManifold

noncomputable section

namespace FurtherNotions.Wall

/-- **Poincaré duality.**  On a closed manifold every homomorphism from the middle homology to the
integers is the intersection with a class. -/
theorem exists_dualClass {X : Type} [TopologicalSpace X] [CompactSpace X] {k : ℕ}
    (hX : IsTopologicalManifold (k + k) X) (hk : 0 < k)
    (hb : ∀ p : X, p ∈ manifoldInterior (k + k) X) (o : Orientation (k + k) X)
    (ψ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) →ₗ[ℤ] ℤ) :
    ∃ x, ∀ y, MixedLemmas.IsIntersectionNumber o x y (ψ y) := by
  have := hX.2.1
  have : NeZero (k + k) := ⟨by omega⟩
  obtain ⟨O, hO, hOo⟩ := MixedLemmas.exists_isOrientation_manifoldInterior hX hk o
  have : CompactSpace ↥(manifoldInterior (k + k) X) := isCompact_iff_compactSpace.1 (by
    rw [eq_univ_of_forall hb]
    exact isCompact_univ)
  obtain ⟨μ, hμ⟩ := exists_isOrientedFundamentalChain hO isCompact_univ
  let i := (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
    (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(manifoldInterior (k + k) X), X)))).hom
  obtain ⟨φ, hφ⟩ := exists_singularCocycleEval_eq (ψ ∘ₗ i)
  have hα : φ.1 ∈ relativeCocycles ℤ ↥(manifoldInterior (k + k) X) ℤ univᶜ k :=
    ⟨compl_univ ▸ mem_relativeCochains_empty _, φ.2⟩
  have hcap := MixedLemmas.isCapClass_of_sub_mem_boundariesIn hα hμ.1
    (singularChainBoundary_capChain_of_mem_relativeCocycles k k _ rfl hα hμ.1)
    (by rw [sub_self]; exact zero_mem _)
  refine ⟨i (MixedLemmas.chainClass (capChain k k (k + k) φ.1 μ)), fun y => ?_⟩
  obtain ⟨y', rfl⟩ := (MixedLemmas.bijective_homologyMap_manifoldInterior hX k).2 y
  exact ⟨_, y', univ, μ, ⟨φ.1, hα⟩, rfl, rfl, isCompact_univ, hμ.1,
    fun p hp => ((hOo μ p).1 (hμ.2 p hp)).2, hcap, LinearMap.congr_fun hφ y'⟩

end FurtherNotions.Wall
