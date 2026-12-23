/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.SmoothCompression
import Canon.Lemmas.FloerAnalysis.CLS.SmallGenus
import Canon.Lemmas.Links3.Proofs.Manifold.Orientable
import Canon.Lemmas.Links3.Proofs.Manifold.SmoothIrreducible
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.Proofs.SurfaceSmoothing.Main
import Canon.Manifold3.Haken
import Canon.StandardForms.ClosedSmall.Proofs.Genus

/-!
# Closed Haken manifolds, with smooth and with topological surfaces

`Manifold3.IsClosedHaken` asks for a smooth incompressible surface of positive genus,
`Manifold3.IsHaken` for a two-sided topological one.  On closed connected manifolds the two agree: a
two-sided surface is carried to a smooth one by a homeomorphism.

## Main results

* `Checks.ClosedHaken.exists_homeomorph_isSmoothSurface`: two-sided surfaces can be made smooth.
* `Checks.ClosedHaken.isClosedHaken_iff_isHaken`: the two notions of a closed Haken manifold.
-/

open Set Metric Filter Function Topology Manifold3 Published3.Links
open scoped Manifold ContDiff

namespace Checks.ClosedHaken

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- **Two-sided surfaces can be made smooth**: a compact surface without boundary that is the middle
of a product neighbourhood in a smooth three-manifold is carried to a smooth surface by a
homeomorphism of the manifold. -/
theorem exists_homeomorph_isSmoothSurface [CompactSpace N] {S : Set N} (hS : IsCompact S)
    (hS2 : ∀ x : S, ∃ φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ φ.source)
    {c : S × ℝ → N} (hc : IsOpenEmbedding c) (hc0 : ∀ x, c (x, 0) = x) :
    ∃ g : N ≃ₜ N, IsSmoothSurface (g '' S) := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  set P : Set N := c '' (univ ×ˢ Icc 0 1)
  have hP : IsClosed P := ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  have hflat := TopManifold.isFlatSideAt_prod (n := 1) (P := (univ : Set S)) hS2
    (fun _ => ⟨((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph).toOpenPartialHomeomorph,
        mem_univ _⟩) isClosed_univ (isClosed_Icc (a := (0 : ℝ)) (b := 1)) (by simp)
    (TopManifold.isFlatSideAt_Icc one_pos)
  have hflatP := TopManifold.isFlatSideAt_image hc hP hflat
  obtain ⟨g, -, -, -, -, hg⟩ := exists_homeomorph_isSmoothSideAt hP hflatP isCompact_univ
    isOpen_univ subset_rfl fun x _ hx => absurd (mem_univ x) hx
  -- the surface is the part of the frontier below the upper copy
  set W : Set N := c '' (univ ×ˢ Iio 1)
  have hW : IsOpen W := hc.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
  have hSP : frontier P ∩ W = S := by
    refine Subset.antisymm ?_ fun x hx => ⟨?_, (⟨x, hx⟩, 0), ⟨mem_univ _, mem_Iio.2 one_pos⟩, hc0 _⟩
    · rintro _ ⟨hx, ⟨x, t⟩, ⟨-, ht : t < 1⟩, rfl⟩
      have h0 : 0 ≤ t := by
        obtain ⟨q, hq, h⟩ := hP.frontier_subset hx
        exact (hc.injective h ▸ hq).2.1
      rcases h0.eq_or_lt with rfl | h0
      · exact hc0 x ▸ x.2
      · refine absurd (mem_interior.2 ⟨c '' (univ ×ˢ Ioo 0 1), ?_, ?_, ?_⟩) hx.2
        exacts [image_mono (prod_mono subset_rfl Ioo_subset_Icc_self),
          hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo), ⟨(x, t), ⟨mem_univ _, h0, ht⟩, rfl⟩]
    · have h := hflat ((⟨x, hx⟩, 0) : S × ℝ) (by
        rw [frontier_univ_prod_eq, frontier_Icc zero_le_one]
        exact ⟨mem_univ _, .inl rfl⟩)
      rw [← preimage_image_eq (univ ×ˢ Icc 0 1) hc.injective] at h
      have h' := (h.of_isOpenEmbedding hc).mem_frontier
      rwa [hc0] at h'
  have hgSP : frontier (g '' P) ∩ g '' W = g '' S := by
    rw [← g.image_frontier, ← image_inter g.injective, hSP]
  obtain ⟨f, hf, hfS⟩ := Manifold.exists_side_equation (n := 3) (P := g '' P)
    (hS.image g.continuous).isClosed (by
      rintro _ ⟨x, hx, rfl⟩
      exact hg x (hSP.ge hx).1)
  have key : g '' S = {y | y ∈ interior {y | y ∈ frontier (g '' P) ↔ f y = 0} ∩ g '' W ∧
      f y = 0} := by
    ext y
    constructor
    · intro hy
      have h := (hfS y hy).2
      have hy' := hgSP.ge hy
      exact ⟨⟨mem_interior_iff_mem_nhds.2 (h.mono fun z hz => hz.2), hy'.2⟩,
        h.self_of_nhds.2.1 hy'.1⟩
    · rintro ⟨⟨h, hyW⟩, h0⟩
      exact hgSP.le ⟨(interior_subset h).2 h0, hyW⟩
  refine ⟨g, key ▸ SmoothIrreducible.isSmoothSurface_regularZeros
    (isOpen_interior.inter (g.isOpenMap _ hW)) hf.contMDiffOn fun y hy h0 => (hfS y ?_).1⟩
  exact key.ge ⟨hy, h0⟩

/-- **Closed Haken manifolds.**  A smooth three-manifold without boundary is a closed Haken
manifold, with a smooth surface that no smooth disc compresses, exactly when it is connected and a
Haken manifold in the sense for manifolds with boundary, with a two-sided topological surface.  The
charts on the half-space may belong to any other differentiable structure of the same space. -/
theorem isClosedHaken_iff_isHaken [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) 1 N] :
    IsClosedHaken N ↔ ConnectedSpace N ∧ IsHaken N := by
  have hor : CompactSpace N → (Manifold.IsOrientableB (𝓡 3) N ↔ Canon.IsOrientableManifold 3 N) ∧
      (Manifold.IsOrientableB (𝓡∂ 3) N ↔ Canon.IsOrientableManifold 3 N) ∧
      TopManifold.IsTopologicalManifold 3 N ∧ TopManifold.boundary 3 N = ∅ := fun _ => by
    have : SecondCountableTopology N :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
    have hN : TopManifold.IsTopologicalManifold 3 N := .of_chartedSpace_euclideanSpace
    have := IsManifold.of_le (I := 𝓡 3) (M := N) (m := 1) (n := ∞) (by simp)
    exact ⟨(Orientable.isOrientableManifold_iff_isOrientableB (by simp) (𝓡 3) hN.toOther).symm,
      (Orientable.isOrientableManifold_iff_isOrientableB (by simp) (𝓡∂ 3) hN.toOther).symm, hN,
      eq_empty_of_forall_notMem fun x => TopManifold.notMem_boundary_of_mem_source
        (chartAt (EuclideanSpace ℝ (Fin 3)) x) (mem_chart_source _ x)⟩
  constructor
  · rintro ⟨hK, hconn, ho, hirr, S, hS⟩
    obtain ⟨h1, h2, hN, hb⟩ := hor hK
    obtain ⟨hSs, ⟨g, hg, hT⟩, hinc⟩ :=
      (SmoothCompression.isClosedIncompressibleSurface_iff_isIncompressible ho).1 hS
    have hSc : IsCompact S := isCompact_iff_compactSpace.2 hT.compactSpace
    refine ⟨hconn, hK, h2.2 (h1.1 ho), hirr, S, hSc, isConnected_iff_connectedSpace.2
      hT.connectedSpace, ⟨by norm_num, hSc.isClosed, fun x hx => ?_⟩,
      (SmoothCompression.isTwoSided_of_isSmoothSurface ho hSs hT).toManifold3, hinc,
      isBoundaryIncompressible_of_boundary_eq_empty hb _⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := hSs x hx
    exact .inl ⟨Φ.toOpenPartialHomeomorph, hxΦ, hΦ⟩
  · rintro ⟨hconn, hK, ho, hirr, S, hSc, hSn, hSp, h2, hinc, -⟩
    obtain ⟨h1, h3, hN, hb⟩ := hor hK
    have ho' := h3.1 ho
    have hS2 := hSp.isTopologicalManifold hN
    have hSb : TopManifold.boundary 2 S = ∅ :=
      eq_empty_of_forall_notMem fun x hx => (hb.subset (hinc.2.2.1 x hx)).elim
    obtain ⟨c, hc, hc0⟩ := h2.toOther hN hS2
    let z : ℝ := (orderIsoIooNegOneOne ℝ).symm ⟨0, by simp⟩
    let φ : S × ℝ ≃ₜ S × Ioo (-1 : ℝ) 1 := (Homeomorph.refl S).prodCongr
      ((Homeomorph.addRight z).trans (orderIsoIooNegOneOne ℝ).toHomeomorph)
    have hφ : ∀ x : S, φ (x, 0) = (x, ⟨0, by simp⟩) := fun x => Prod.ext rfl
      ((congrArg (orderIsoIooNegOneOne ℝ) (zero_add z)).trans (OrderIso.apply_symm_apply _ _))
    have hcφ := hc.comp φ.isOpenEmbedding
    obtain ⟨g, hg⟩ := exists_homeomorph_isSmoothSurface hSc
      (fun x => (hS2.2.2 x).resolve_right fun ⟨_, h⟩ => (hSb.subset h).elim) hcφ
      fun x => (congrArg c (hφ x)).trans (hc0 x)
    have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
    have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hSn
    have : Nonempty (S × ℝ) := inferInstance
    obtain ⟨k, hk⟩ := StandardForms.ClosedSmall.exists_isOfType
      (Canon.isOrientableManifold_two_of_prod_real hS2.toOther (ho'.of_isOpenEmbedding hcφ))
      (hS2.boundary_eq_other.symm.trans hSb)
    have hk1 : 1 ≤ k := by
      refine Nat.one_le_iff_ne_zero.2 ?_
      rintro rfl
      obtain ⟨e⟩ := FloerAnalysis.SmallGenus.nonempty_homeomorph_standard hk
      obtain ⟨x, hx⟩ := hSn.nonempty
      refine hinc.2.2.2.2.2.1 x hx ?_
      rw [hSn.isPreconnected.connectedComponentIn hx]
      exact ⟨e.trans (Homeomorph.setCongr Surface.standard_zero_eq_sphere)⟩
    exact ⟨hK, hconn, h1.2 ho', hirr, g '' S,
      (SmoothCompression.isClosedIncompressibleSurface_iff_isIncompressible (h1.2 ho')).2
        ⟨hg, ⟨k, hk1, hk.of_homeomorph (g.image S)⟩, hinc.image g⟩⟩

end Checks.ClosedHaken
