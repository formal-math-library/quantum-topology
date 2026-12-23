/-
The two forms of the notion of a Haken manifold agree.
-/
import Canon.Bridge.Proofs.JSJ.Cut
import Canon.Lemmas.Checks.Manifold3.Proofs.Incompressible
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Links2.Proofs.ThreeManifold.BoundaryParallel
import Canon.Lemmas.Links3.Proofs.Manifold3.BoundaryParallelDisc
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.NormalEfficiency.Proofs.TwoSidedOrientable
import Canon.Manifold3.TopologicalHaken

/-!
# Haken manifolds by compressing discs and by fundamental groups

A Haken manifold contains an incompressible surface.  In one form of the notion compressing discs
test the surface, and it may have several components; in the other the surface is connected and its
fundamental group injects.  The two forms give the same manifolds, and already the same connected
surfaces: by the loop theorem, since an orientable manifold has no two-sided projective plane, and
since in an irreducible manifold a disc that moves into the boundary is parallel to it.

## Main results

* `Manifold3.isWitness_pi1_iff`: the connected surfaces admitted by the two forms are the same.
* `Manifold3.isPi1Haken_iff_isTopologicalHaken`: the two forms agree.
-/

open Set Topology

namespace Manifold3

variable {M : Type} [TopologicalSpace M]

/-- A two-sided incompressible surface injects on fundamental groups, by the loop theorem. -/
theorem IsIncompressible.isPi1Injective_of_isTwoSided {S : Set M} (h : IsIncompressible S)
    (h2 : IsTwoSided S) : IsPi1Injective S := by
  obtain ⟨hM, hS, hbd, hcl, hne, hsph, hproj, hdisc, -⟩ := id h
  exact (Checks.StronglyIncompressible.isIncompressible_iff hM hS hbd hcl hne hsph hproj hdisc
    h2).1 h

/-- **The connected surfaces of the two forms of the notion of a Haken manifold agree**: in a
compact orientable irreducible 3-manifold a surface is admitted by the form by fundamental groups
exactly when it is connected and admitted by the form by compressing discs. -/
theorem isWitness_pi1_iff [CompactSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (o : Nonempty (TopManifold.Orientation 3 M)) (hirr : IsIrreducible M) {S : Set M} :
    IsPi1Haken.IsWitness S ↔ IsConnected S ∧ IsTopologicalHaken.IsWitness S := by
  refine ⟨fun ⟨hc, hp, h2, hs, hi, hd⟩ => ⟨hc, hp, h2, ?_⟩, fun ⟨hc, hp, h2, hi⟩ => ?_⟩
  · obtain ⟨-, hS, hbd, hcl⟩ := IsSurfaceIn.of_isProperSubmanifold hM hp
    have hcomp : ∀ x ∈ S, connectedComponentIn S x = S := fun x hx =>
      hc.isPreconnected.connectedComponentIn hx
    refine Checks.StronglyIncompressible.isIncompressible hM hS hbd hcl hc.nonempty
      (fun x hx => ?_) (fun x hx hP => ?_) (fun x hx => ?_) hi
    · rwa [hcomp x hx]
    · rw [hcomp x hx] at hP
      obtain ⟨_, -, _, ⟨_⟩⟩ := Checks.ClosedSurfaces.exists_chartedSpace hP
      exact (ComparisonTheorems.NormalEfficiency.isTwoSided_iff_of_isClosedManifold hM o
        .of_chartedSpace hp).2 (.inl hP) h2
    · rw [hcomp x hx]
      rintro ⟨⟨φ⟩, hiso⟩
      exact hd ⟨⟨φ⟩, (Published2.Links.ThreeManifold.isBoundaryParallel_iff hM hp
        hcl.isCompact).1 ((Published3.Links.isIsotopicIntoBoundary_iff_isBoundaryParallel
          (hirr.toOther hM) (h2.isProperlyEmbeddedSurface hM hS hcl) φ).1 hiso)⟩
  · exact ⟨hc, hp, h2, ((isIncompressible_iff_of_isConnected hc).1 hi).2.1,
      hi.isPi1Injective_of_isTwoSided h2, fun h =>
        not_isIncompressible_of_disc_of_isBoundaryParallel h.1 h.2 hi⟩

/-- **The two forms of the notion of a Haken manifold agree**: a compact, connected, orientable and
irreducible 3-manifold contains a two-sided surface without compressing discs exactly when it
contains a connected two-sided one whose fundamental group injects. -/
theorem isPi1Haken_iff_isTopologicalHaken : IsPi1Haken M ↔ IsTopologicalHaken M := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hM =>
    and_congr_right fun o => and_congr_right fun hirr => ⟨fun ⟨S, h⟩ =>
      ⟨S, ((isWitness_pi1_iff hM o hirr).1 h).2⟩, fun ⟨S, hp, h2, hi⟩ => ?_⟩
  obtain ⟨x, hx⟩ := hi.2.2.2.2.1
  refine ⟨connectedComponentIn S x, (isWitness_pi1_iff hM o hirr).2
    ⟨isConnected_connectedComponentIn_iff.2 hx, hp.connectedComponentIn x,
      h2.connectedComponentIn hp x, ?_⟩⟩
  obtain ⟨-, -, -, -, -, hsph, hproj, hdisc, -⟩ := id hi
  obtain ⟨-, hC, hbd, hcl⟩ := IsSurfaceIn.of_isProperSubmanifold hM (hp.connectedComponentIn x)
  have hsub := connectedComponentIn_subset S x
  have hpi : IsPi1Injective (connectedComponentIn S x) := fun y a b h => by
    have hm := FundamentalGroup.map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))
      ⟨inclusion hsub, continuous_inclusion hsub⟩ y
    exact (Canon.bijective_map_inclusion_of_connectedComponentIn_subset hsub y.2
      (connectedComponentIn_eq y.2).ge).1 (hi.isPi1Injective_of_isTwoSided h2 _
        ((hm a).symm.trans (h.trans (hm b))))
  have hcomp : ∀ y ∈ connectedComponentIn S x,
      connectedComponentIn (connectedComponentIn S x) y = connectedComponentIn S x := fun y hy =>
    isPreconnected_connectedComponentIn.connectedComponentIn hy
  refine Checks.StronglyIncompressible.isIncompressible hM hC hbd hcl
    ⟨x, mem_connectedComponentIn hx⟩ (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
    hpi <;>
    rw [hcomp y hy]
  exacts [hsph x hx, hproj x hx, hdisc x hx]

end Manifold3
