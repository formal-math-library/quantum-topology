import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Surface.LoopCondition
import Canon.Manifold3.EssentialTorus
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.TorusEnd
import Canon.Other.Proofs.Lemmas.Manifold.EssentialTorus
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Compressing

/-!
# Essential tori in the two parts of the library

In a compact 3-manifold `Manifold3.IsEssentialTorus` and `Canon.IsEssentialTorus` agree
(`Manifold3.isEssentialTorus_iff_isEssentialTorus`). A collar with parameter on the line is a
bicollar, and on a bicollared torus the loop condition is injectivity on fundamental groups by
the loop theorem.
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {T : Set M}

/-- A collar of a torus with parameter on the line is a homeomorphism with the standard torus
together with a bicollar. -/
theorem exists_torusCollar_iff :
    (∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧ c '' {p | p.2 = 0} = T) ↔
      Nonempty (T ≃ₜ Canon.Torus) ∧ Canon.IsTwoSided T := by
  let h : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have h0 : h 0 = ⟨0, by simp⟩ := Subtype.ext (by
    simp [h, orderIsoIooNegOneOne, Set.codRestrict])
  constructor
  · rintro ⟨c, hc, hT⟩
    rw [TorusSlice.image_level_zero] at hT
    have he : IsEmbedding fun x : Circle × Circle => c (x, 0) :=
      hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
    let φ : T ≃ₜ Circle × Circle :=
      ((Homeomorph.setCongr hT).symm.trans he.toHomeomorph.symm)
    refine ⟨⟨φ⟩, fun p => c (φ p.1, h.symm p.2),
      hc.comp (φ.isOpenEmbedding.prodMap h.symm.isOpenEmbedding), fun x => ?_⟩
    show c (φ x, h.symm ⟨0, by simp⟩) = x
    rw [← h0, h.symm_apply_apply]
    exact congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ((Homeomorph.setCongr hT).symm x))
  · rintro ⟨⟨φ⟩, c, hc, hc0⟩
    refine ⟨fun p => c (φ.symm p.1, h p.2),
      hc.comp (φ.symm.isOpenEmbedding.prodMap h.isOpenEmbedding), ?_⟩
    rw [TorusSlice.image_level_zero]
    simp only [h0, hc0]
    exact (range_comp Subtype.val φ.symm).trans (by simp)

/-- A bicollared torus off the boundary is a properly embedded surface. -/
theorem isProperlyEmbeddedSurface_of_torus [T2Space M] (φ : T ≃ₜ Canon.Torus)
    (hts : Canon.IsTwoSided T) (hint : T ⊆ Canon.manifoldInterior 3 M) :
    Canon.IsProperlyEmbeddedSurface T := by
  have := φ.symm.compactSpace
  have hd : T ∩ Canon.manifoldBoundary 3 M = ∅ :=
    disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun x hx h => h (hint hx))
  exact ⟨(isCompact_iff_compactSpace.2 this).isClosed,
    Canon.isTopologicalManifoldWithBoundary_torus.of_homeomorph φ.symm,
    by rw [Canon.manifoldBoundary_eq_empty_of_homeomorph_torus φ, image_empty, hd],
    hts.isLocallyBicollared⟩

/-- On a bicollared torus in the interior the loop condition is π₁-injectivity. -/
theorem isLoopIncompressible_iff_isPi1Injective_of_torus
    (hM : TopManifold.IsTopologicalManifold 3 M) (φ : T ≃ₜ Canon.Torus)
    (hts : Canon.IsTwoSided T) (hint : T ⊆ Canon.manifoldInterior 3 M) :
    IsLoopIncompressible T ↔ Canon.IsPi1Injective T := by
  have := hM.2.1
  exact isLoopIncompressible_iff_isPi1Injective_of_isTwoSided hM.toOther
    (isProperlyEmbeddedSurface_of_torus φ hts hint) hts

/-- In a manifold, on a torus in the interior, the two notions of boundary parallel agree. -/
theorem isBoundaryParallel_iff_of_torus (hM : TopManifold.IsTopologicalManifold 3 M)
    (φ : T ≃ₜ Canon.Torus) (hint : T ⊆ Canon.manifoldInterior 3 M) :
    IsBoundaryParallel T ↔ Canon.IsBoundaryParallel T := by
  have := hM.2.1
  have := φ.symm.compactSpace
  unfold IsBoundaryParallel IsBoundaryParallelRel Canon.IsBoundaryParallel
  rw [hM.boundary_eq_other, Canon.manifoldBoundary_eq_empty_of_homeomorph_torus φ]
  exact ⟨fun ⟨g, hg, g0, g1, _⟩ => ⟨g, hg.continuous.isClosedEmbedding hg.injective, g0, g1,
      fun x hx => hx.elim⟩,
    fun ⟨g, hg, g0, g1, _⟩ => ⟨g, hg.isEmbedding, g0, g1, fun s hs => (hs (hint s.2)).elim⟩⟩

/-- In a compact 3-manifold the two notions of an essential torus agree. -/
theorem isEssentialTorus_iff_isEssentialTorus [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    IsEssentialTorus T ↔ Canon.IsEssentialTorus T := by
  constructor
  · rintro ⟨hc, hd, hi, hp, -⟩
    obtain ⟨⟨φ⟩, hts⟩ := exists_torusCollar_iff.1 hc
    have hint : T ⊆ Canon.manifoldInterior 3 M := fun x hx =>
      hM.compl_boundary_eq_other ▸ disjoint_left.1 hd hx
    exact ⟨⟨⟨φ⟩, hint, hts,
      (isLoopIncompressible_iff_isPi1Injective_of_torus hM φ hts hint).1 hi.2.2.2.2.2.2.2.2⟩,
      fun h => hp ((isBoundaryParallel_iff_of_torus hM φ hint).2 h),
      Canon.not_isCuspParallel_of_compactSpace ⟨φ.symm (1, 1), (φ.symm (1, 1)).2⟩⟩
  · rintro ⟨⟨⟨φ⟩, hint, hts, hinj⟩, hp, -⟩
    have hc := exists_torusCollar_iff.2 ⟨⟨φ⟩, hts⟩
    exact ⟨hc, TorusBoundary.disjoint_boundary_of_collar hc,
      ((isLoopIncompressible_iff_isPi1Injective_of_torus hM φ hts hint).2
        hinj).isIncompressible_of_torus hM ⟨φ⟩,
      fun h => hp ((isBoundaryParallel_iff_of_torus hM φ hint).1 h),
      TorusEnd.not_exists_isClosedEmbedding_of_compactSpace T⟩

end Manifold3
