/-
The prism over a surface in its collar represents the orientation up to sign.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision
import Canon.Lemmas.Checks.DualSurface.Crossings
import Canon.Lemmas.Checks.Manifold3.CollarChain
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.ProductLineDescent

/-!
# The sign of a surface in its collar

A surface `S` in an oriented `3`-manifold `N` with a collar `S × ℝ`, and a `2`-chain of `S` that
generates the local homology of the surface at the points of a connected part of its interior.
The prism over the chain, pushed into `N`, then represents the orientation of `N` along this part,
up to one sign.

## Main results

* `Checks.HomologicalDual.apply_mem_boundary_iff`: the lines of the collar over the boundary of the
  surface are those in the boundary of the manifold.
* `Checks.HomologicalDual.exists_isLocalCycleAt_prism`: the sign at one point.
* `Checks.HomologicalDual.exists_forall_isLocalCycleAt_prism`: one sign on a connected part.
-/

open AlgebraicTopology Set Topology Checks.DualSurface Checks.SurfaceDuality TopManifold
open scoped Manifold

noncomputable section

namespace Checks.HomologicalDual

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] {S : Set N}
  {c : ↥S × ℝ → N}

/-- The lines of a collar over the boundary of the surface lie in the boundary of the manifold, and
the other lines in its interior. -/
theorem apply_mem_boundary_iff (hc : IsTwoSidedCollar c)
    (hS : ∀ s : ↥S, ∃ ψ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), s ∈ ψ.source)
    (s : ↥S) (r : ℝ) : c (s, r) ∈ (𝓡∂ 3).boundary N ↔ s ∈ boundary 2 ↥S := by
  rw [← boundary_eq_modelBoundary, mem_boundary_iff_of_isOpenEmbedding hc.isOpenEmbedding]
  exact mem_boundary_prod_iff (k := 2) (m := 1) (hS s)
    ⟨(PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm.toHomeomorph.toOpenPartialHomeomorph,
      mem_univ _⟩

/-- The prism over a chain that generates the local homology of a surface at a point generates that
of the product with the line. -/
theorem exists_homologousRel_zsmul_prism {F : Type} [TopologicalSpace F] [T2Space F] {x : F}
    (hx : ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)), x ∈ e.source)
    {z : singularChain F 2} (hz : singularChainBoundary F 2 z ∈ singularChainsIn F {x}ᶜ 1)
    (hgen : Submodule.span ℤ {relChainClass {x}ᶜ 2 z} = ⊤) {b : singularChain (F × ℝ) 3}
    (hb : singularChainBoundary (F × ℝ) 3 b ∈ singularChainsIn (F × ℝ) {(x, (0 : ℝ))}ᶜ 2) :
    ∃ m : ℤ, HomologousRel {(x, (0 : ℝ))}ᶜ b (m • prismOperator (slab F) 2 z) := by
  obtain ⟨e, hx⟩ := hx
  have hT : ({(x, (0 : ℝ))} : Set (F × ℝ)) ⊆ {x} ×ˢ Ioo (-1 : ℝ) 1 :=
    singleton_subset_iff.2 ⟨rfl, by norm_num⟩
  obtain ⟨κ, hκ⟩ := (ProductLine.bijective_lineProd e hx).2 (relChainClass {(x, (0 : ℝ))}ᶜ 3 b)
  obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 (hgen ▸ Submodule.mem_top (x := κ))
  obtain rfl := (int_smul_eq_zsmul _ m _).symm.trans hm
  have hP := ProductLine.boundary_prism_mem hT hz
  refine ⟨m, homologousRel_of_relChainClass_eq hb ?_ ?_⟩
  · rw [map_zsmul]
    exact zsmul_mem hP m
  · have h1 := ProductLine.lineProd_zsmul hT m (relChainClass {x}ᶜ 2 z)
    rw [ProductLine.lineProd_relChainClass hT hz, ← relChainClass_zsmul (n := 3) hP] at h1
    exact hκ.symm.trans h1

variable [IsManifold (𝓡∂ 3) 1 N] [T2Space N] {o : Manifold.Orientation (𝓡∂ 3) N}
  {μ : singularChain N 3}

/-- At an interior point of the surface the prism over a generating chain represents the
orientation, up to sign. -/
theorem exists_isLocalCycleAt_prism (hμ : Manifold.IsFundamentalCycle o μ)
    (hc : IsTwoSidedCollar c) {s : ↥S} (hs : (𝓡∂ 3).IsInteriorPoint (s : N))
    (hchart : ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), s ∈ e.source)
    {z : singularChain S 2} (hz : singularChainBoundary S 2 z ∈ singularChainsIn S {s}ᶜ 1)
    (hgen : Submodule.span ℤ {relChainClass {s}ᶜ 2 z} = ⊤) :
    ∃ e : ℤˣ, Manifold.IsLocalCycleAt o ((e : ℤ) • singularChainPush 3
      ⟨c, hc.isOpenEmbedding.continuous⟩ (prismOperator (slab S) 2 z)) s := by
  let C : C(↥S × ℝ, N) := ⟨c, hc.isOpenEmbedding.continuous⟩
  have hCs : C '' {(s, (0 : ℝ))} = {(s : N)} := by
    rw [image_singleton]
    exact congrArg _ (hc.apply_zero s)
  have hμs : Manifold.IsLocalCycleAt o μ s := hμ.2.2 s hs
  have hμb : singularChainBoundary N 3 μ ∈ singularChainsIn N {(s : N)}ᶜ 2 :=
    singularChainsIn_mono (fun x hx h => by
      rw [mem_singleton_iff.1 h] at hx
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 hs hx) _ hμ.2.1
  obtain ⟨b, hb, h1⟩ := exists_homologousRel_singularChainPush (f := C) hc.isOpenEmbedding
    (K := {(s, (0 : ℝ))}) (by rw [hCs]; exact isClosed_singleton) μ (by rwa [hCs])
  obtain ⟨m, hm⟩ := exists_homologousRel_zsmul_prism hchart hz hgen hb
  have h2 := h1.trans (hm.singularChainPush_compl (f := C) hc.isOpenEmbedding.injective)
  rw [hCs, map_zsmul] at h2
  set Q := singularChainPush 3 C (prismOperator (slab S) 2 z)
  have hQ : singularChainBoundary N 3 Q ∈ singularChainsIn N {(s : N)}ᶜ 2 := by
    have hT : ({(s, (0 : ℝ))} : Set (↥S × ℝ)) ⊆ {s} ×ˢ Ioo (-1 : ℝ) 1 :=
      singleton_subset_iff.2 ⟨rfl, by norm_num⟩
    rw [singularChainBoundary_singularChainPush, ← hCs]
    refine singularChainPush_mem_singularChainsIn 2 C ?_ (ProductLine.boundary_prism_mem hT hz)
    rintro p hp ⟨q, hq, h⟩
    exact hp (hc.isOpenEmbedding.injective h ▸ hq)
  obtain ⟨k, hk⟩ := hμs.exists_homologousRel_zsmul hμ.1 hs hQ
  have h3 := (h2.trans (hk.zsmul m).symm).symm.add (HomologousRel.refl _ (-μ))
  have h4 : m * k - 1 = 0 := by
    by_contra hne
    refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero hμ.1 hs hμs hne ?_
    convert h3 using 1
    · module
    · module
  obtain ⟨e, rfl⟩ := IsUnit.of_mul_eq_one k (sub_eq_zero.1 h4)
  exact ⟨e, hμs.of_homologousRel h2⟩

/-- **One sign on a connected part.**  On a connected open part of the interior of the surface the
prism over a generating chain represents the orientation up to one sign. -/
theorem exists_forall_isLocalCycleAt_prism (hμ : Manifold.IsFundamentalCycle o μ)
    (hc : IsTwoSidedCollar c)
    (hS : ∀ s : ↥S, ∃ ψ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), s ∈ ψ.source)
    {C : Set ↥S} (hC : IsOpen C) (hCc : IsPreconnected C) (hCb : Disjoint C (boundary 2 ↥S))
    {z : singularChain S 2} (hz : singularChainBoundary S 2 z ∈ singularChainsIn S Cᶜ 1)
    (hgen : ∀ s ∈ C, Submodule.span ℤ {relChainClass {s}ᶜ 2 z} = ⊤) :
    ∃ e : ℤˣ, ∀ s ∈ C, Manifold.IsLocalCycleAt o ((e : ℤ) • singularChainPush 3
      ⟨c, hc.isOpenEmbedding.continuous⟩ (prismOperator (slab S) 2 z)) s := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨1, fun s hs => hs.elim⟩
  have hint : ∀ s ∈ C, ∀ r, (𝓡∂ 3).IsInteriorPoint (c (s, r)) := fun s hs r =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h =>
      disjoint_left.1 hCb hs ((apply_mem_boundary_iff hc hS s r).1 h)
  have hint₀ : ∀ s ∈ C, (𝓡∂ 3).IsInteriorPoint (s : N) := fun s hs => by
    simpa only [hc.apply_zero] using hint s hs 0
  obtain ⟨Φ, hΦ⟩ := hS s₀
  obtain ⟨e, he⟩ := exists_isLocalCycleAt_prism hμ hc (hint₀ s₀ hs₀)
    ((exists_chart_of_mem_source Φ hΦ).resolve_right fun h => disjoint_left.1 hCb hs₀ h)
    (singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hs₀)) _ hz) (hgen s₀ hs₀)
  refine ⟨e, fun s hs => Manifold.IsLocalCycleAt.of_isPreconnected hμ.1
    (Ω := c '' (C ×ˢ Ioo (-1 : ℝ) 1)) (hc.isOpenEmbedding.isOpenMap _ (hC.prod isOpen_Ioo))
    ((hCc.prod isPreconnected_Ioo).image _ hc.isOpenEmbedding.continuous.continuousOn) ?_ ?_
    ⟨(s₀, 0), ⟨hs₀, by norm_num⟩, hc.apply_zero s₀⟩ ⟨(s, 0), ⟨hs, by norm_num⟩, hc.apply_zero s⟩ he⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hint p.1 hp.1 p.2
  · rw [map_zsmul, singularChainBoundary_singularChainPush]
    refine zsmul_mem (singularChainPush_mem_singularChainsIn 2 _ ?_
      (ProductLine.boundary_prism_mem subset_rfl hz)) _
    rintro p hp ⟨q, hq, h⟩
    exact hp (hc.isOpenEmbedding.injective h ▸ hq)

end Checks.HomologicalDual
