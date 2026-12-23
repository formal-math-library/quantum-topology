/-
Pieces over larger regions and over sets agreeing near their parts.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Piece

/-!
# Changing the set and the region of a piece

A piece is one over any larger region, and one of any set with the same points under its part.

## Main definitions

* `DefectTQFT.FRS.Piece.enlarge`: the piece over a larger region.
* `DefectTQFT.FRS.Piece.congrCarrier`: the piece of the other set.
-/

open CategoryTheory Set
open scoped ContDiff Manifold Topology
open RibbonGraphB (unitSquare)
open Metric (sphere)

noncomputable section

universe w v u

namespace DefectTQFT

namespace Net

/-- A square sits on a set as on any set with the same points in it. -/
theorem Fills.congr {X : Type*} [TopologicalSpace X] {G G' K : Set X} (h : Fills G K)
    (hG : G ∩ K = G' ∩ K) : Fills G' K := by
  obtain ⟨g, hg, hinj, hopen, rfl, h⟩ := h
  have hmem : ∀ y ∈ g '' unitSquare, (y ∈ G' ↔ y ∈ G) := fun y hy =>
    ⟨fun h => (hG.symm.subset ⟨h, hy⟩).1, fun h => (hG.subset ⟨h, hy⟩).1⟩
  have hsphere : sphere squareCentre (1 / 2) ⊆ unitSquare :=
    closedBall_squareCentre ▸ Metric.sphere_subset_closedBall
  refine ⟨g, hg, hinj, hopen, rfl, h.imp ?_ ?_⟩
  · intro h'
    have he : G' ∩ g '' sphere squareCentre (1 / 2) = G ∩ g '' sphere squareCentre (1 / 2) :=
      Set.ext fun y => and_congr_left fun hy => hmem y (image_mono hsphere hy)
    rwa [he]
  · rintro ⟨h1, h2⟩
    refine ⟨fun y hy => (hmem _ (mem_image_of_mem g ⟨⟨le_rfl, zero_le_one⟩, hy⟩)).2 (h1 y hy),
      h2.subset fun t ht => ⟨ht.1, (hmem _ (mem_image_of_mem g ?_)).1 ht.2⟩⟩
    exact hsphere (threeSides_mem (Ioo_subset_Icc_self ht.1))

end Net

namespace FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {c : BoundaryCollar X.carrier} {G U : Set X.carrier} {B : Set X.Bulk} {q : X.carrier}
  {W : Net.Disc X.carrier} {n : ℕ} {θ : Fin n → ℝ → ℝ}

namespace Piece

/-- A piece is one over a larger region. -/
def enlarge (P : Piece c G U B q W θ) {U' : Set X.carrier} (h : U ⊆ U') : Piece c G U' B q W θ :=
  { P with
    image_subset := P.image_subset.trans
      (union_subset_union (image_mono h) fun _ hx => ⟨hx.1, h hx.2⟩) }

/-- A piece of a set is one of any set with the same points under the part. -/
def congrCarrier (P : Piece c G U B q W θ) {G' : Set X.carrier}
    (h : ∀ x, c.push x ∈ P.part.image → (x ∈ G ↔ x ∈ G')) : Piece c G' U B q W θ :=
  { P with
    meet := fun x hx hxP => P.meet x ((h x hxP).2 hx) hxP
    inner := fun r => by
      rcases P.inner r with h1 | h1 | ⟨h1, h2, h3⟩
      · exact .inl h1
      · exact .inr (.inl h1)
      · refine .inr (.inr ⟨h1, h2, fun s hs => ⟨?_, (h3 s hs).2⟩⟩)
        obtain ⟨x, hx, he⟩ := (h3 s hs).1
        exact ⟨x, (h x (he ▸ P.part.core_mem_image r hs)).1 hx, he⟩
    fills := fun d => (P.fills d).congr (Set.ext fun x => and_congr_left fun hx =>
      h x (by obtain ⟨z, hz, he⟩ := hx; exact he ▸ P.part.plaque_mem_image d hz)) }

end Piece

end FRS

end DefectTQFT
