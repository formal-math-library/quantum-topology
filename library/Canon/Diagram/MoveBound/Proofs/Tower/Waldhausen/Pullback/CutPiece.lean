/-
The piece of space left by a list that collapses the bands about a surface.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.CutProducer
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.NumbersSurface
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CollapseLift

/-!
# The piece of a pulled cut

A piece of space is triangulated by a linear map of weights, and a list is placed on what the open
bands about a surface with sides leave, with a linear map of weights that closes the bands.  If
every component of the surface meets the frontier and the piece is irreducible, the placed list is
again an irreducible piece of space, and the map back is a cut for every map of the new frontier
that reads it off.

## Main results

* `LowDimensionalTopology.Tower.exists_cut_piece`: the piece and its map back.

This file contains auxiliary lemmas only.
-/

open Set Function Topology Manifold3 NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken.Hierarchy Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The piece of a pulled cut.**  A list of at most `w` tetrahedra placed on what the open bands
about a two-sided surface with edge on every component leave is a piece of space: a polyhedron, the
closure of its interior, an irreducible manifold with frontier over the surface and the old
frontier, and the map that closes the bands gives cuts. -/
theorem exists_cut_piece {w : ℕ} {d d₁ : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {x : Fin (tetraList d).length × Fin 10 → ℕ}
    {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
    (hd : IsTetrahedronList d)
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = Vd t b)
    (hx : IsLabelledNumbers Vd x) (hν : ∃ ν, IsEdgeSideChoice Vd x ν)
    (hP : InjOn P (tetrahedraSpace d)) (hX : P '' tetrahedraSpace d = X)
    (hreg : X ⊆ closure (interior X))
    (hfront : ∀ u ∈ tetrahedraSpace d, ∀ v ∈ tetrahedraSpace d,
      (∀ i, u i = 0 → v i = 0) → P u ∈ frontier X → P v ∈ frontier X)
    (hman : TopManifold.IsTopologicalManifold 3 X) (hirr : Manifold3.IsIrreducible X)
    (hmeet : ∀ z ∈ placedBand Vd x {0},
      (connectedComponentIn (placedBand Vd x {0}) z ∩ P ⁻¹' frontier X).Nonempty)
    (hd₁ : IsTetrahedronList d₁) (hlen : (tetraList d₁).length ≤ w)
    (hc : IsBandCollapse d Vd x d₁ L q) :
    IsPolyhedronWith w ((P ∘ L) '' tetrahedraSpace d₁) ∧
    (P ∘ L) '' tetrahedraSpace d₁ ⊆ closure (interior ((P ∘ L) '' tetrahedraSpace d₁)) ∧
    TopManifold.IsTopologicalManifold 3 ↥((P ∘ L) '' tetrahedraSpace d₁) ∧
    Manifold3.IsIrreducible ↥((P ∘ L) '' tetrahedraSpace d₁) ∧
    frontier ((P ∘ L) '' tetrahedraSpace d₁) = (P ∘ L) ''
      {u | u ∈ tetrahedraSpace d₁ ∧ (q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X)} ∧
    ∃ r : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ u ∈ tetrahedraSpace d₁, r (P (L u)) = P (q u)) ∧
      ∀ {W : Type} (g g₁ G : EuclideanSpace ℝ (Fin 3) → W) (p : W → W) (B : Set W),
        InjOn G (frontier X ∪ P '' placedBand Vd x {0}) → EqOn G g (frontier X) →
        (∀ z ∈ frontier X ∪ P '' placedBand Vd x {0}, G z ∈ B ↔ z ∈ frontier X) →
        (∀ u ∈ tetrahedraSpace d₁, q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X →
          p (g₁ (P (L u))) = G (P (q u))) →
        IsCutOver w B p X g ((P ∘ L) '' tetrahedraSpace d₁) g₁ r := by
  classical
  have hS : (⋃ t, placeMap Vd t '' stdSimplex ℝ (Fin 4)) = tetrahedraSpace d :=
    iUnion_placeMap_eq_space hd hlab
  have hband : ∀ R, placedBand Vd x R ⊆ tetrahedraSpace d := fun R z hz => by
    obtain ⟨t, v, -, rfl⟩ := mem_iUnion.1 hz
    exact hS.subset (mem_iUnion.2 ⟨t, _, v.2, rfl⟩)
  obtain ⟨r, hr, hpoly, hpieces, hcont, hmaps, hsec, hfr, hinj, -⟩ :=
    exists_cut_map hx (hS.symm ▸ hP) (hS.symm ▸ hX) hreg (hS.symm ▸ hfront) hd₁ hlen
      hc.injOn_place hc.image_place (hS.symm ▸ hc.mapsTo) (hS.symm ▸ hc.surjOn) hc.injOn hc.two
      hc.supp hc.band
  -- the piece as an image of what the open bands leave
  have hcS := compactSpace_tetrahedraSpace (d := d)
  let Φ : tetrahedraSpace d ≃ₜ X :=
    Continuous.homeoOfEquivCompactToT2 (f := (Equiv.Set.imageOfInjOn P _ hP).trans
      (Equiv.setCongr hX))
      ((P.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)
  have hΦ : ∀ u, (Φ u : EuclideanSpace ℝ (Fin 3)) = P u := fun _ => rfl
  have hemb : IsEmbedding fun u : tetrahedraSpace d => (Φ u : EuclideanSpace ℝ (Fin 3)) :=
    IsEmbedding.subtypeVal.comp Φ.isEmbedding
  have hmanY := hman.of_homeomorph Φ.symm
  have hirrY := hirr.transfer_homeomorph Φ.symm
  obtain ⟨ν, hν⟩ := hν
  obtain ⟨c, hb, hcut, -⟩ := exists_bandFamily_flat_of_sides (w := ∑ i, x i) hd hmanY hlab hx
    (fun t => by
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun t => ∑ k : Fin 10, x (t, k)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ t))
    (isCompact_flatSet Vd x) hν
  have hmanW := isTopologicalManifold_compl_band hd hmanY ⟨_, hemb⟩ hlab hx hν hcut
  have hedge : ∀ p : flatSet Vd x, ∃ v ∈ connectedComponent p,
      (v : tetrahedraSpace d) ∈ edgeSet (univ : Set (tetrahedraSpace d)) := by
    intro p
    have hflat : flatSet Vd x = Subtype.val ⁻¹' placedBand Vd x {0} :=
      flatSet_eq_preimage_placedBand Vd x
    set A := connectedComponentIn (placedBand Vd x {0}) (p : tetrahedraSpace d).1
    have hpB : (p : tetrahedraSpace d).1 ∈ placedBand Vd x {0} := hflat.subset p.2
    obtain ⟨v, hvA, hvX⟩ := hmeet _ hpB
    have hvB : v ∈ placedBand Vd x {0} := connectedComponentIn_subset _ _ hvA
    have hA : A ⊆ placedBand Vd x {0} := connectedComponentIn_subset _ _
    let f : flatSet Vd x → Fin (d.1 + 1) → ℝ := Subtype.val ∘ Subtype.val
    have himg : f '' (f ⁻¹' A) = A := image_preimage_eq_iff.2 fun z hz =>
      ⟨⟨⟨z, hband _ (hA hz)⟩, hflat.symm.subset (hA hz)⟩, rfl⟩
    have hpre : IsPreconnected (f ⁻¹' A) :=
      ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).isInducing.isPreconnected_image
        (f := f)).1
        (by rw [himg]; exact isPreconnected_connectedComponentIn)
    refine ⟨⟨⟨v, hband _ hvB⟩, hflat.symm.subset hvB⟩,
      hpre.subset_connectedComponent (mem_connectedComponentIn hpB) hvA, ?_⟩
    rw [edgeSet_univ, ← TopManifold.image_boundary Φ.symm,
      boundary_eq_preimage_frontier hman]
    exact ⟨Φ ⟨v, hband _ hvB⟩, hvX, Φ.symm_apply_apply _⟩
  have hirrW := hb.isIrreducible_compl hmanY hirrY hedge
  have himage : (fun u : tetrahedraSpace d => (Φ u : EuclideanSpace ℝ (Fin 3))) ''
      (c '' {p | |p.2| < 1})ᶜ = (P ∘ L) '' tetrahedraSpace d₁ := by
    rw [image_comp P L, hc.image_place, ← hcut, ← image_comp]
    exact image_congr fun u _ => hΦ u
  let e := (hemb.homeomorphImage (c '' {p | |p.2| < 1})ᶜ).trans (Homeomorph.setCongr himage)
  have hmanX : TopManifold.IsTopologicalManifold 3 ↥((P ∘ L) '' tetrahedraSpace d₁) :=
    hmanW.of_homeomorph e
  have hfront' : frontier ((P ∘ L) '' tetrahedraSpace d₁) = (P ∘ L) ''
      {u | u ∈ tetrahedraSpace d₁ ∧ (q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X)} := by
    rw [hfr]
    ext a
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, ha⟩
      rw [mem_preimage, comp_apply, hr u hu, mem_union, hP.mem_image_iff (hband _)
        (hc.mapsTo hu)] at ha
      exact ⟨u, ⟨hu, ha.symm⟩, rfl⟩
    · rintro ⟨u, ⟨hu, ha⟩, rfl⟩
      refine ⟨⟨u, hu, rfl⟩, ?_⟩
      rw [mem_preimage, comp_apply, hr u hu, mem_union, hP.mem_image_iff (hband _) (hc.mapsTo hu)]
      exact ha.symm
  refine ⟨hpoly, subset_closure_interior_of_manifold hmanX, hmanX, hirrW.transfer_homeomorph e,
    hfront', r, hr, fun g g₁ G p B hG hGg hGB hg₁ =>
      isCutOver_of_frontier hpoly hpieces hcont hmaps hsec hfr hinj hG hGg hGB fun a ha => ?_⟩
  rw [hfront'] at ha
  obtain ⟨u, ⟨hu, hqu⟩, rfl⟩ := ha
  exact (hg₁ u hu hqu).trans (congrArg G (hr u hu).symm)

end LowDimensionalTopology.Tower
