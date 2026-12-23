/-
Moves around interior marks.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Move

/-!
# Moves at a mark

An interior mark carries a bulk field, so nets may be changed around it only in a restricted way:
in a small disc centred at the mark in which each of the two nets links everything to the mark; the
old net leaves one radius free, the new one meets it once at most, along a concentric arc, and
still links everything to the mark with that radius removed.

## Main definitions

* `DefectTQFT.Net.IsMarkMove Z M G G' D`: such a move, in a disc concentric with the given one
  around the mark and smaller.
* `DefectTQFT.Net.RelatedNear Z M G G'`: related by moves away from the interior marks and by
  moves at marks.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The open radius of the disc in the direction `t`. -/
def Disc.radial (D : Disc X) (t : ℝ) : Set X :=
  D.coord ⁻¹' ((fun ρ => polar D.centre ρ t) '' Ioi 0)

/-- A move at an interior mark: the disc is centred at it, concentric with the disc given for it
and smaller, each of the nets links all its points in the disc to the mark.  Some radius misses
`G`, meets `G'` in one point at most, near which `G'` is the concentric circle, and `G'` without
that radius still links all its points to the mark. -/
structure IsMarkMove (Z : X → Disc X) (M G G' : Set X) (D : Disc X) : Prop where
  isMove : IsMove M G G' D
  centre_mem : D.centrePt ∈ M
  off_boundary : D.radius < D.centre 0
  concentric : D.chart = (Z D.centrePt).chart ∧ D.centre = (Z D.centrePt).centre ∧
    D.radius < (Z D.centrePt).radius
  linked_left : ∀ x ∈ G ∩ D.carrier, Linked G D D.centrePt x
  linked_right : ∀ x ∈ G' ∩ D.carrier, Linked G' D D.centrePt x
  gap : ∃ t, Disjoint (G ∩ D.carrier) (D.radial t) ∧
    (G' ∩ D.carrier ∩ D.radial t).Subsingleton ∧
    (∀ x ∈ G' ∩ D.carrier ∩ D.radial t,
      ∀ᶠ y in 𝓝 x, y ∈ G' ↔ dist (D.coord y) D.centre = dist (D.coord x) D.centre) ∧
    ∀ x ∈ (G' \ D.radial t) ∩ D.carrier, Linked (G' \ D.radial t) D D.centrePt x

/-- Nets related by moves away from the interior marks and moves at marks. -/
def RelatedNear (Z : X → Disc X) (M : Set X) : Set X → Set X → Prop :=
  Relation.EqvGen fun G G' => ∃ D : Disc X,
    (IsMove M G G' D ∧ M ∩ D.carrier ⊆ (𝓡∂ 2).boundary X) ∨ IsMarkMove Z M G G' D

/-- Moves away from the marks are moves near them. -/
theorem Related.relatedNear {Z : X → Disc X} {M G G' : Set X} (h : Related M G G') :
    RelatedNear Z M G G' :=
  h.mono fun _ _ ⟨D, hD⟩ => ⟨D, Or.inl hD⟩

/-- **A move at a mark from linking to it.** Two nets that agree outside a small disc around an
interior mark, cross its circle cleanly, link everything in the disc to the mark and have a radius
as asked differ by a move at the mark. -/
theorem IsMarkMove.of_linked {Z : X → Disc X} {M G G' : Set X} {D : Disc X} (hG : IsNet G)
    (hG' : IsNet G') (hagree : G \ D.openPart = G' \ D.openPart)
    (hM : M ∩ D.carrier ⊆ {D.centrePt}) (hMG : M ⊆ G) (hMG' : M ⊆ G')
    (hc : CutsCleanly M G D) (hc' : CutsCleanly M G' D) (hcm : D.centrePt ∈ M)
    (hoff : D.radius < D.centre 0) (hZ : D.chart = (Z D.centrePt).chart ∧ D.centre = (Z D.centrePt).centre ∧
      D.radius < (Z D.centrePt).radius)
    (hl : ∀ x ∈ G ∩ D.carrier, Linked G D D.centrePt x)
    (hl' : ∀ x ∈ G' ∩ D.carrier, Linked G' D D.centrePt x) (hrim : (G ∩ D.rim).Nonempty)
    (hgap : ∃ t, Disjoint (G ∩ D.carrier) (D.radial t) ∧
      (G' ∩ D.carrier ∩ D.radial t).Subsingleton ∧
      (∀ x ∈ G' ∩ D.carrier ∩ D.radial t,
        ∀ᶠ y in 𝓝 x, y ∈ G' ↔ dist (D.coord y) D.centre = dist (D.coord x) D.centre) ∧
      ∀ x ∈ (G' \ D.radial t) ∩ D.carrier, Linked (G' \ D.radial t) D D.centrePt x) :
    IsMarkMove Z M G G' D := by
  obtain ⟨p, hpG, hp⟩ := hrim
  have hr : G ∩ D.rim = G' ∩ D.rim := by
    have key : ∀ S : Set X, S ∩ D.rim = (S \ D.openPart) ∩ D.rim := fun S => Set.ext fun x =>
      ⟨fun hx => ⟨⟨hx.1, fun h => (mem_ball.1 h.2).ne (mem_sphere.1 hx.2.2)⟩, hx.2⟩,
        fun hx => ⟨hx.1.1, hx.2⟩⟩
    rw [key G, key G', hagree]
  have hpG' : p ∈ G' := (hr ▸ ⟨hpG, hp⟩ : p ∈ G' ∩ D.rim).1
  have hterm : ∀ a ∈ G ∩ D.rim ∪ M ∩ D.carrier,
      a ∈ G ∩ D.carrier ∧ a ∈ G' ∩ D.carrier := by
    rintro a (ha | ha)
    · exact ⟨⟨ha.1, D.rim_subset_carrier ha.2⟩, (hr ▸ ha : a ∈ G' ∩ D.rim).1,
        D.rim_subset_carrier ha.2⟩
    · exact ⟨⟨hMG ha.1, ha.2⟩, hMG' ha.1, ha.2⟩
  refine ⟨⟨hG, hG', hagree, hM, hMG, hMG', hc, hc', fun x hx => ⟨p, ⟨hpG, hp⟩, ?_⟩,
    fun x hx => ⟨p, ⟨hpG', hp⟩, ?_⟩, fun a ha b hb => ⟨fun _ => ?_, fun _ => ?_⟩⟩,
    hcm, hoff, hZ, hl, hl', hgap⟩
  · exact (hl x hx).symm.trans (hl p ⟨hpG, D.rim_subset_carrier hp⟩)
  · exact (hl' x hx).symm.trans (hl' p ⟨hpG', D.rim_subset_carrier hp⟩)
  · exact (hl' a (hterm a ha).2).symm.trans (hl' b (hterm b hb).2)
  · exact (hl a (hterm a ha).1).symm.trans (hl b (hterm b hb).1)

end

end DefectTQFT.Net
