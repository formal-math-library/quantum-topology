/-
Double branched covers along mirror images and along equivalent links.
-/
import Canon.Diagram.Presents
import Canon.Knot.SphereMirror
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.FloerAnalysis.BDC.HomeomorphTransport
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror

/-!
# Transfer of double branched covers

A homeomorphism of the 3-sphere carries a double cover branched along a set to one branched along
the image.  The mirror of a diagram of a link is a diagram of the image of the link under a
reflection, so the double covers of the two links are the same spaces; and links that differ by an
isotopy, a numbering of the components, their directions or a homeomorphism of the sphere have
the same hat homologies of their double covers.

## Main results

* `FloerAnalysis.BDC.exists_isDiagramOfSphere_mirror_isDoubleBranchedCover`;
* `FloerAnalysis.BDC.coarseEquivalent_carrier_of_unorientedEquivalent`;
* `FloerAnalysis.BDC.isHatHomology_of_coarseEquivalent`.
-/

open scoped Manifold
open Set Metric Manifold3 Diagram HeegaardFloer

namespace FloerAnalysis.BDC

variable {k : ℕ}

/-- A double cover followed by a homeomorphism of the sphere is a double cover branched along the
image. -/
theorem exists_isDoubleBranchedCover_of_coarseEquivalent {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {B B' : Set X} {π : Y → X} (h : Knot.CoarseEquivalent B B')
    (hπ : IsDoubleBranchedCover π B) : ∃ π' : Y → X, IsDoubleBranchedCover π' B' := by
  obtain ⟨φ, rfl⟩ := h
  exact ⟨φ ∘ π, BranchedCover.isDoubleBranchedCover_homeomorph_comp hπ φ⟩

/-- The mirror of a diagram of a link is a diagram of a link that a homeomorphism of the sphere
carries to the first. -/
theorem exists_isDiagramOfSphere_mirror_coarseEquivalent {D : PD} {o : D.Orientation}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : D.IsDiagramOfSphere o L) :
    ∃ (o' : D.mirror.Orientation)
      (Lk : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
      D.mirror.IsDiagramOfSphere o' Lk ∧ Knot.CoarseEquivalent Lk.carrier L.carrier := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨L₀, hL, hD⟩ := h
  refine ⟨_, L.sphereMirror, ⟨L₀.mirror, ?_, hD.mirror⟩, ?_⟩
  · rw [LinkPoly.MortonCromwell.toSphere_mirror]
    exact LinkPoly.MortonCromwell.isotopic_sphereMirror hL
  refine ⟨(Manifold.sphereDiffeomorph (n := 3) Knot.sphereMirrorMap).toHomeomorph.symm, ?_⟩
  rw [Knot.Link.sphereMirror, Knot.Link.carrier_rotate]
  exact (Manifold.sphereEquiv Knot.sphereMirrorMap).symm_image_image _

/-- The mirror of a diagram of a link is a diagram of a link whose double covers cover the sphere
branched along the first link too. -/
theorem exists_isDiagramOfSphere_mirror_isDoubleBranchedCover {D : PD} {o : D.Orientation}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : D.IsDiagramOfSphere o L) :
    ∃ (o' : D.mirror.Orientation)
      (Lk : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
      D.mirror.IsDiagramOfSphere o' Lk ∧
        ∀ (Y : Type*) [TopologicalSpace Y]
          (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          IsDoubleBranchedCover π Lk.carrier →
            ∃ π' : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
              IsDoubleBranchedCover π' L.carrier := by
  obtain ⟨o', Lk, hD, hc⟩ := exists_isDiagramOfSphere_mirror_coarseEquivalent h
  exact ⟨o', Lk, hD, fun _ _ _ hπ => exists_isDoubleBranchedCover_of_coarseEquivalent hc hπ⟩

/-- Links that are isotopic after a numbering of the components and a choice of directions have
coarsely equivalent images. -/
theorem coarseEquivalent_carrier_of_unorientedEquivalent
    {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : L.UnorientedEquivalent L') : Knot.CoarseEquivalent L.carrier L'.carrier := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨σ, ε, h⟩ := h
  simpa using h.coarseEquivalent_carrier_sphere

/-- Links with coarsely equivalent images have the same hat homologies of their double covers. -/
theorem isHatHomology_of_coarseEquivalent {Y Y' V : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Y'] [T2Space Y'] [AddCommGroup V] [Module (ZMod 2) V] {k' : ℕ} (hk : 1 ≤ k')
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k'}
    (h : Knot.CoarseEquivalent L.carrier L'.carrier)
    {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {π' : Y' → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hπ : IsDoubleBranchedCover π L.carrier) (hπ' : IsDoubleBranchedCover π' L'.carrier)
    (hV : IsHatHomology Y V) : IsHatHomology Y' V := by
  obtain ⟨ρ, hρ⟩ := exists_isDoubleBranchedCover_of_coarseEquivalent h hπ
  exact isHatHomology_of_isDoubleBranchedCover hk L' hρ hπ' hV

end FloerAnalysis.BDC
