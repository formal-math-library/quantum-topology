/-
Essential surfaces: isotopic to a boundary component, or parallel into the boundary.
-/
import Canon.Lemmas.Manifold3.BoundaryComponent
import Canon.Lemmas.Manifold3.DiameterParallel
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Manifold3.EssentialSystem

/-!
# Essential surfaces and isotopies to a boundary component

Aschenbrenner, Friedl and Wilton (p. 41) call an incompressible surface of a 3-manifold essential
if it is not isotopic to a component of the boundary.  `Manifold3.IsEssentialSystem` is the notion
of Culler and Shalen, in which no component of the surface is parallel into the boundary.

For a closed surface the two conditions say the same: a closed surface that is parallel into the
boundary is isotopic to a component of the boundary, and a surface that an ambient homeomorphism
moves to the inner end of a collar of a boundary component is parallel into the boundary.  For a
surface with boundary they do not: the annulus `{re z = 0}` of the solid torus `D² × S¹` is
incompressible and, having a boundary, is not isotopic to the boundary torus, but it is parallel
into that torus.

## Main results

* `Checks.EssentialSystem.isEssentialSystem_of_not_isIsotopicToComponent`: a closed connected
  surface that is essential in the sense of the page is an essential system.
* `Checks.EssentialSystem.ne_image_collarEnd`: a closed essential system is not the image of the
  inner end of a collar of a boundary component under a homeomorphism of the manifold.
* `Checks.EssentialSystem.diameterAnnulus_separates`: the annulus that separates the two notions.
-/

open Set Topology Metric Manifold3

open scoped unitInterval

namespace Checks.EssentialSystem

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- The subset `S` of the 3-manifold `M` is isotopic to a component of the boundary: its inclusion
moves through embeddings to an embedding onto a component of the boundary. -/
def IsIsotopicToComponent (S : Set M) : Prop :=
  ∃ H : S × I → M, Continuous H ∧ (∀ t, IsEmbedding fun s : S => H (s, t)) ∧
    (∀ s : S, H (s, 0) = s) ∧ ∃ x ∈ TopManifold.boundary 3 M,
      (range fun s : S => H (s, 1)) = connectedComponentIn (TopManifold.boundary 3 M) x

/-- **A closed surface that is parallel into the boundary is isotopic to a boundary component.**
The far end of the product region is open in the boundary by invariance of domain, and closed. -/
theorem isIsotopicToComponent_of_isBoundaryParallel [T2Space M]
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hc : IsCompact S) (hconn : IsConnected S)
    (hB : Disjoint S (TopManifold.boundary 3 M)) (h : IsBoundaryParallel S) :
    IsIsotopicToComponent S := by
  obtain ⟨H, hH, h0, h1, -⟩ := h
  have he : IsEmbedding fun s : S => H (s, 1) := hH.comp (isEmbedding_prodMkLeft (1 : I))
  refine ⟨H, hH.continuous, fun t => hH.comp (isEmbedding_prodMkLeft t), h0, ?_⟩
  obtain ⟨s, hs⟩ := hconn.nonempty
  have := isCompact_iff_compactSpace.1 hc
  have := isConnected_iff_connectedSpace.1 hconn
  let ψ : S → TopManifold.boundary 3 M := fun s => ⟨H (s, 1), h1 s⟩
  have hψ : Continuous ψ := he.continuous.subtype_mk _
  have hopen : IsOpenMap ψ := by
    refine TopManifold.isOpenMap_of_injective_of_euclidean_charts (n := 2) (fun s => ?_)
      (fun q => TopManifold.exists_chart_boundary (n := 2) q) hψ
      fun a b hab => he.injective (congrArg Subtype.val hab)
    exact ((hS.hasFlatChartAt_iff_notMem_boundary s.2).2
      (disjoint_left.1 hB s.2)).exists_chart_subtype (by norm_num) s.2
  have hclopen : IsClopen (range ψ) := ⟨(isCompact_range hψ).isClosed, hopen.isOpen_range⟩
  have hcomp : connectedComponent (ψ ⟨s, hs⟩) = range ψ :=
    Subset.antisymm (hclopen.connectedComponent_subset (mem_range_self _))
      ((isConnected_range hψ).isPreconnected.subset_connectedComponent (mem_range_self _))
  refine ⟨H (⟨s, hs⟩, 1), h1 _, ?_⟩
  rw [connectedComponentIn_eq_image (h1 ⟨s, hs⟩), hcomp, ← range_comp]
  rfl

/-- **The notion of the page implies that of the library** for closed connected surfaces: a closed
connected two-sided surface that is incompressible and not isotopic to a boundary component is an
essential system. -/
theorem isEssentialSystem_of_not_isIsotopicToComponent [T2Space M]
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hc : IsCompact S) (hconn : IsConnected S)
    (hB : Disjoint S (TopManifold.boundary 3 M)) (h2 : IsTwoSided S) (hi : IsIncompressible S)
    (hn : ¬ IsIsotopicToComponent S) : IsEssentialSystem S := by
  refine ⟨hS, hconn.nonempty, h2, fun s hs => ?_⟩
  have h := hi.2.2.2.2.2.1 s hs
  rw [hconn.isPreconnected.connectedComponentIn hs] at h ⊢
  exact ⟨hi, h, fun hp => hn (isIsotopicToComponent_of_isBoundaryParallel hS hc hconn hB hp)⟩

/-- **The notion of the library implies that of the page** for closed surfaces: an essential
system off the boundary is not carried by a homeomorphism of the manifold to the inner end of a
collar of a boundary component. -/
theorem ne_image_collarEnd (h : IsEssentialSystem S) (hB : Disjoint S (TopManifold.boundary 3 M))
    {x : M} (hx : x ∈ TopManifold.boundary 3 M)
    {c : connectedComponentIn (TopManifold.boundary 3 M) x × I → M} (hc : IsEmbedding c)
    (hc0 : ∀ y, c (y, 0) = y) (φ : M ≃ₜ M) : S ≠ φ '' range fun y => c (y, 1) := by
  rintro rfl
  have he : IsEmbedding fun y => φ (c (y, 1)) :=
    φ.isEmbedding.comp (hc.comp (isEmbedding_prodMkLeft (1 : I)))
  have hr : (φ '' range fun y => c (y, 1)) = range fun y => φ (c (y, 1)) := (range_comp _ _).symm
  rw [hr] at h hB
  have hconn : IsConnected (range fun y => φ (c (y, 1))) := by
    have := isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
    exact isConnected_range he.continuous
  obtain ⟨s, hs⟩ := hconn.nonempty
  have h3 := (h.2.2.2 s hs).2.2
  rw [hconn.isPreconnected.connectedComponentIn hs] at h3
  let e := he.toHomeomorph
  have hes : ∀ s, φ (c (e.symm s, 1)) = s := fun s => congrArg Subtype.val (e.apply_symm_apply s)
  refine h3 ⟨fun p => φ (c (e.symm p.1, unitInterval.symm p.2)), ?_, fun s => ?_, fun s => ?_,
    fun s hs => absurd hs (disjoint_left.1 hB s.2)⟩
  · exact φ.isEmbedding.comp (hc.comp (e.symm.isEmbedding.prodMap
      unitInterval.symmHomeomorph.isEmbedding))
  · simp only [unitInterval.symm_zero, hes]
  · simp only [unitInterval.symm_one, hc0]
    exact (TopManifold.image_boundary φ).subset
      (mem_image_of_mem φ (connectedComponentIn_subset _ _ (e.symm s).2))

/-- **A surface with boundary that separates the two notions.**  The annulus `{re z = 0}` of the
solid torus `D² × S¹` is a properly embedded, two-sided, compact and connected surface, it is
incompressible and injective on fundamental groups, and it is not isotopic to a component of the
boundary, so it is essential in the words of the page.  It is not an essential system, being
parallel into the boundary torus. -/
theorem diameterAnnulus_separates :
    TopManifold.IsProperSubmanifold 3 2 BoundaryArcs.diameterAnnulus ∧
      IsTwoSided BoundaryArcs.diameterAnnulus ∧ IsCompact BoundaryArcs.diameterAnnulus ∧
      IsConnected BoundaryArcs.diameterAnnulus ∧ IsIncompressible BoundaryArcs.diameterAnnulus ∧
      IsPi1Injective BoundaryArcs.diameterAnnulus ∧
      ¬ IsIsotopicToComponent BoundaryArcs.diameterAnnulus ∧
      ¬ IsEssentialSystem BoundaryArcs.diameterAnnulus := by
  have hconn : IsConnected BoundaryArcs.diameterAnnulus := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have : ConnectedSpace (Icc (-1 : ℝ) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_Icc (by norm_num))
    exact isConnected_of_homeomorph BoundaryArcs.diameterAnnulusHomeomorph
  refine ⟨BoundaryArcs.isProperSubmanifold_diameterAnnulus, BoundaryArcs.isTwoSided_diameterAnnulus,
    BoundaryArcs.isClosed_diameterAnnulus.isCompact, hconn,
    BoundaryArcs.isIncompressible_diameterAnnulus,
    isPi1Injective_of_retraction _ BoundaryArcs.continuous_diameterRetract
      BoundaryArcs.diameterRetract_mem fun x hx => BoundaryArcs.diameterRetract_of_mem hx, ?_, ?_⟩
  · rintro ⟨H, -, hH, -, x, hx, hr⟩
    obtain ⟨y, hy, hc⟩ := exists_eq_component_solidTorus
    have hxy : x ∈ connectedComponentIn
        (TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle)) y := by
      rw [← hc, ← TopManifold.boundary_solidTorus]
      exact hx
    rw [← connectedComponentIn_eq hxy, ← hc, ← range_torusToSolidTorus] at hr
    have e := (hH 1).toHomeomorph.trans ((Homeomorph.setCongr hr).trans
      isEmbedding_torusToSolidTorus.toHomeomorph.symm)
    have hp : (⟨(⟨Complex.I, by simp⟩, 1), Complex.I_re⟩ : BoundaryArcs.diameterAnnulus) ∈
        TopManifold.boundary 2 BoundaryArcs.diameterAnnulus := by
      rw [BoundaryArcs.boundary_diameterAnnulus]
      exact Complex.norm_I
    have hq := mem_image_of_mem e hp
    rw [TopManifold.image_boundary] at hq
    obtain ⟨Ψ, hΨ⟩ := TopManifold.exists_chart_circle_prod_circle (e _)
    exact TopManifold.notMem_boundary_of_mem_source Ψ hΨ hq
  · intro h
    obtain ⟨s, hs⟩ := hconn.nonempty
    have h3 := (h.2.2.2 s hs).2.2
    rw [hconn.isPreconnected.connectedComponentIn hs] at h3
    exact h3 BoundaryArcs.isBoundaryParallel_diameterAnnulus

end Checks.EssentialSystem
