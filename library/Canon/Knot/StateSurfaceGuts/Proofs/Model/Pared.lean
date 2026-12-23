/-
A manifold cut along an incompressible surface is pared by its boundary tori.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Interface
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Annuli
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Boundary
import Canon.Knot.StateSurfaceGuts.Proofs.Model.CutSurface

/-!
# The cut manifold is pared

Let the boundary of a compact 3-manifold be made of tori that meet a surface `S` in graphs, let
`S` be injective on fundamental groups with connected complement, none of its loops homotopic to
a meridian and the graphs injective in it. If the manifold cut along `S` is irreducible, it is
pared by the part over `S`.

## Main results

* `SkeinStructure.Guts.exists_parabolicAnnuli`
* `SkeinStructure.Guts.isPared_preimage`
-/

open Set Topology Manifold3
open scoped unitInterval

namespace SkeinStructure.Guts

variable {M X : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [TopologicalSpace X]
  {S : Set M} {π : X → M} {k : ℕ}

omit [CompactSpace M] in
/-- The cut manifold is connected if the complement of the surface is. -/
theorem connectedSpace_of_isCutAlongSurface (hπ : IsCutAlongSurface S π)
    (hconn : IsConnected Sᶜ) : ConnectedSpace X := by
  obtain ⟨hcpt, hX, hcont, hsurj, hinj, hsub, -, -⟩ := hπ
  have := hX.2.1
  have hD : Dense (π ⁻¹' Sᶜ) :=
    (TopManifold.dense_compl_boundary_of_forall_exists_chart hX.exists_halfSpace_chart).mono
      (show (TopManifold.boundary 3 X)ᶜ ⊆ π ⁻¹' Sᶜ from fun x hx hxS => hx (hsub hxS))
  -- off the surface the cut map is a homeomorphism
  let f : ↥(π ⁻¹' Sᶜ) → ↥Sᶜ := fun x => ⟨π x, x.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨⟨x, show π x ∈ Sᶜ from hx ▸ y.2⟩, Subtype.ext hx⟩
  have hclosed : IsClosedMap f :=
    (hcont.isClosedMap.restrictPreimage Sᶜ :)
  let e : ↥(π ⁻¹' Sᶜ) ≃ₜ ↥Sᶜ := (Equiv.ofBijective f hf).toHomeomorphOfContinuousClosed
    ((hcont.comp continuous_subtype_val).subtype_mk _) hclosed
  have : ConnectedSpace ↥Sᶜ := Subtype.connectedSpace hconn
  have : ConnectedSpace ↥(π ⁻¹' Sᶜ) := e.symm.surjective.connectedSpace e.symm.continuous
  have h := (isConnected_iff_connectedSpace.2 this).closure
  rw [hD.closure_eq] at h
  exact connectedSpace_iff_univ.2 h

/-- Boundary tori that meet the surface in graphs open up into the disjoint annuli that make up
the part of the cut manifold over the boundary. -/
theorem exists_parabolicAnnuli (hM : TopManifold.IsTopologicalManifold 3 M) (hS : IsClosed S)
    (hflat : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source) (hπ : IsCutAlongSurface S π)
    (T : Fin k → C(Circle × Circle, M)) (u : Fin k → C(Circle, Circle))
    (hT : Function.Injective fun q : Fin k × Circle × Circle => T q.1 q.2)
    (hB : TopManifold.boundary 3 M = ⋃ i, range (T i))
    (hgraph : ∀ i, T i ⁻¹' S = {p | p.2 = u i p.1}) :
    ∃ A : Fin k → Circle × I → X, (∀ i, IsEmbedding (A i)) ∧
      (∀ i, range (A i) = π ⁻¹' range (T i)) ∧
      (Pairwise fun i j => Disjoint (range (A i)) (range (A j))) ∧
      (∀ i p, π (A i p) = T i (p.1, u i p.1 * Circle.exp (2 * Real.pi * p.2))) ∧
      ∀ i p, A i p ∈ π ⁻¹' S ↔ p.2 = 0 ∨ p.2 = 1 := by
  have hTi : ∀ i, Function.Injective (T i) := fun i p q h =>
    (Prod.ext_iff.1 (hT (a₁ := (i, p)) (a₂ := (i, q)) h)).2
  have hdisj : Pairwise fun i j => Disjoint (range (T i)) (range (T j)) := fun i j hij =>
    disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ =>
      hij (Prod.ext_iff.1 (hT (a₁ := (i, p)) (a₂ := (j, q)) (hp.trans hq.symm))).1
  have hann : ∀ i, ∃ A : Circle × I → X, IsEmbedding A ∧ range A = π ⁻¹' range (T i) ∧
      (∀ p, π (A p) = T i (p.1, u i p.1 * Circle.exp (2 * Real.pi * p.2))) ∧
      ∀ p, A p ∈ π ⁻¹' S ↔ p.2 = 0 ∨ p.2 = 1 := fun i => by
    refine StateSurface.exists_parabolicAnnulus hM hS hflat hπ (hTi i)
      (O := (⋃ j ∈ {j | j ≠ i}, range (T j))ᶜ) ?_ ?_ (hgraph i)
    · exact ((toFinite _).isClosed_biUnion fun j _ =>
        (isCompact_range (T j).continuous).isClosed).isOpen_compl
    · ext x
      simp only [hB, mem_inter_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists]
      refine ⟨fun ⟨h, j, hj⟩ => ?_, fun h => ⟨fun j hji hj => disjoint_left.1 (hdisj hji) hj h,
        i, h⟩⟩
      by_contra hx
      exact h j (fun hji => hx (hji ▸ hj)) hj
  choose A hA hAr hπA hAP using hann
  exact ⟨A, hA, hAr, fun i j hij => by
    show Disjoint (range (A i)) (range (A j))
    rw [hAr, hAr]
    exact (hdisj hij).preimage π, hπA, hAP⟩

/-- **The cut manifold is pared.** -/
theorem isPared_preimage (hM : TopManifold.IsTopologicalManifold 3 M) (hS : IsClosed S)
    (hflat : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source) (hπ : IsCutAlongSurface S π)
    (hirr : IsIrreducible X) (hconn : IsConnected Sᶜ) (hinj : IsPi1Injective S)
    (T : Fin k → C(Circle × Circle, M)) (u : Fin k → C(Circle, Circle))
    (hT : Function.Injective fun q : Fin k × Circle × Circle => T q.1 q.2)
    (hB : TopManifold.boundary 3 M = ⋃ i, range (T i))
    (hgraph : ∀ i, T i ⁻¹' S = {p | p.2 = u i p.1}) (g : Fin k → C(Circle, S))
    (hg : ∀ i z, (g i z : M) = T i (z, u i z))
    (hcore : ∀ i z, Function.Injective (FundamentalGroup.map (g i) z))
    (hmer : ∀ i (s : S) (γ : Path s s) (δ : Path (s : M) s) (p : Circle × Circle),
      (∀ t, δ t = T i (p.1, p.2 * Circle.exp (2 * Real.pi * t))) →
      ¬ (γ.map continuous_subtype_val).Homotopic δ) :
    IsPared (π ⁻¹' S) := by
  obtain ⟨hcpt, hX, hcont, -, -, hsub, -, -⟩ := id hπ
  have := hX.2.1
  obtain ⟨A, hA, hAr, hAd, hπA, hAP⟩ := exists_parabolicAnnuli hM hS hflat hπ T u hT hB hgraph
  refine ⟨inferInstance, hcpt, connectedSpace_of_isCutAlongSurface hπ hconn, hX, hirr,
    hS.preimage hcont, hsub, isPi1Injective_preimage hS hπ hinj, k,
    fun i => ⟨A i, (hA i).continuous⟩, hA, hAd, ?_, fun i p => hAP i p,
    fun i => isPi1Injective_range_annulus (A := ⟨A i, (hA i).continuous⟩) hcont (hA i) (hπA i)
      (hg i) hinj (hcore i),
    fun i => not_exists_spanning_disc (A := ⟨A i, (hA i).continuous⟩) hcont (hA i) (hπA i)
      (hgraph i) (hmer i)⟩
  show parabolic (π ⁻¹' S) = ⋃ i, range (A i)
  simp only [hAr]
  rw [← preimage_iUnion, ← hB, parabolic,
    StateSurface.boundary_eq_of_isCutAlongSurface hM hS hflat hπ, union_sdiff_left,
    ← preimage_sdiff]
  refine Subset.antisymm (closure_minimal (preimage_mono sdiff_subset) ?_)
    (StateSurface.preimage_boundary_subset_closure hM hS hflat hπ)
  exact IsClosed.preimage hcont
    (hB ▸ isClosed_iUnion_of_finite fun i => (isCompact_range (T i).continuous).isClosed)

end SkeinStructure.Guts
