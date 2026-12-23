/-
Plane charts of a decomposed surface in a three-manifold.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze

/-!
# Plane charts of a decomposed surface

A surface in a three-manifold `M` that is cut into annuli, discs and bands is described here by
maps of the plane into `M`, one for each annulus and each disc, which embed the standard annulus or
disc with its bands.  In the star charts of `Clasper.IsAtlas` these pieces are thickened, and
oriented by the manifold.

## Main definitions

* `Clasper.CrossesAt`: a set crosses a piece of surface transversally at a point.
* `Clasper.IsPlaneAtlas`: plane charts of a decomposed surface.
* `Clasper.halfStar`: the part of a standard star up to the middle of the bands.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {nl nd nn ne : ℕ}

/-- The part of the standard star of a constituent up to the middle lines of its bands. -/
def halfStar (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : Set (ℝ × ℂ) :=
  {p | p ∈ stdStar c ∧ ∀ k, (slotRotInv k p).2.re ≤ 13 / 5}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The set `γ` crosses the piece of surface `p` transversally at the point `p ζ`: near this point
it is a smooth curve whose velocity is not tangent to the surface. -/
def CrossesAt (γ : Set M) (p : ℂ → M) (ζ : ℂ) : Prop :=
  ∃ c : ℝ → M, (∀ᶠ t in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c t) ∧ c 0 = p ζ ∧
    map c (𝓝 0) = 𝓝[γ] (p ζ) ∧ mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ) ∉ range (mfderiv 𝓘(ℝ, ℂ) I p ζ)

/-- The maps `φ c` of the plane are charts of the decomposed surface made of the sets `leaf l`,
`diskLeaf d`, `node v` and `edge e`.

* Near the standard disc with its bands `φ c` is a smooth immersion into the interior of `M`.
* A leaf is the image of the standard annulus, a disk-leaf and a node are images of the standard
  disc, and an edge is the image of the standard band, seen from each of its two ends.
* The charts at the two ends of an edge agree near its band, up to a half turn or a reflection
  that exchanges the ends of the band, and apart from this the charts are injective and disjoint.
* The set `γ` is disjoint from the leaves, the nodes and the edges, and it crosses the disk-leaves
  transversally, at interior points. -/
structure IsPlaneAtlas (γ : Set M) (leaf : Fin nl → Set M)
    (diskLeaf : Fin nd → Set M) (node : Fin nn → Set M) (edge : Fin ne → Set M)
    (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (twist : Fin ne → Bool)
    (φ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ → M) : Prop where
  /-- The charts are smooth near the stars. -/
  contMDiffAt : ∀ c, ∀ p ∈ stdStar c, ∀ᶠ ζ in 𝓝 p.2, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ (φ c) ζ
  /-- The charts are immersions. -/
  injective_mfderiv : ∀ c, ∀ p ∈ stdStar c, Injective (mfderiv 𝓘(ℝ, ℂ) I (φ c) p.2)
  /-- The surface lies in the interior of the manifold. -/
  mem_interior : ∀ c, ∀ p ∈ stdStar c, φ c p.2 ∈ I.interior M
  /-- The leaves are annuli. -/
  leaf_eq : ∀ l, leaf l = (fun p => φ (Sum.inl l) p.2) '' stdAnnulus
  /-- The disk-leaves are discs. -/
  diskLeaf_eq : ∀ d, diskLeaf d = (fun p => φ (Sum.inr (Sum.inl d)) p.2) '' stdDisc
  /-- The nodes are discs. -/
  node_eq : ∀ v, node v = (fun p => φ (Sum.inr (Sum.inr v)) p.2) '' stdDisc
  /-- The edges are bands. -/
  edge_eq : ∀ x, edge (ends x).1 =
    (fun p => φ (endConstituent x) (slotRot (endSlot x) p).2) '' stdBand
  /-- The charts at the two ends of an edge agree near its band. -/
  eventually_eq : ∀ x y, x ≠ y → (ends x).1 = (ends y).1 → ∀ q ∈ stdBand, ∀ᶠ ζ in 𝓝 q.2,
    φ (endConstituent x) (slotRot (endSlot x) (0, ζ)).2 =
      φ (endConstituent y) (slotRot (endSlot y) (stdFlip (twist (ends x).1) (0, ζ))).2
  /-- Apart from this the charts are injective and disjoint. -/
  eq_or_exists : ∀ c c', ∀ p ∈ stdStar c, ∀ p' ∈ stdStar c', φ c p.2 = φ c' p'.2 →
    (c = c' ∧ p = p') ∨ ∃ x y, x ≠ y ∧ (ends x).1 = (ends y).1 ∧ endConstituent x = c ∧
      endConstituent y = c' ∧ ∃ q ∈ stdBand, p = slotRot (endSlot x) q ∧
        p' = slotRot (endSlot y) (stdFlip (twist (ends x).1) q)
  /-- The leaves are disjoint from `γ`. -/
  disjoint_leaf : ∀ l, Disjoint (leaf l) γ
  /-- The nodes are disjoint from `γ`. -/
  disjoint_node : ∀ v, Disjoint (node v) γ
  /-- The edges are disjoint from `γ`. -/
  disjoint_edge : ∀ e, Disjoint (edge e) γ
  /-- The disk-leaves cross `γ` transversally at interior points. -/
  crossesAt : ∀ d ζ, (0, ζ) ∈ stdDisc → φ (Sum.inr (Sum.inl d)) ζ ∈ γ →
    ζ ∈ interior {ζ | (0, ζ) ∈ stdDisc} ∧ CrossesAt I γ (φ (Sum.inr (Sum.inl d))) ζ

end Clasper
