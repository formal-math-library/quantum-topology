/-
The edge from a leaf to a disk-leaf: a graph clasper with one leaf, one disk-leaf and one edge in
`ℝ × ℂ`, and surgery on it.
-/
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.HexLattice
import Canon.Lemmas.Clasper.HopfClasp

/-!
# The edge from a leaf to a disk-leaf

The simplest admissible graph clasper that is not strict has one leaf, one disk-leaf and one
edge.  In the standard model `ℝ × ℂ` the leaf is the standard annulus, the disk-leaf is the image
of the standard disc under the half turn of the band, and the edge is the standard band.  Its
framed link is the same clasp of two solid tori as for the edge between two disk-leaves, and the
surgery map `Clasper.claspSurgery` of the clasp moves no point of the cylinder through the hole
of the annulus, so it realises surgery on this clasper as well.

## Main definitions and results

* `Clasper.leafEdge γ hl hd`: the graph clasper, for every set `γ` that misses the chart of the
  leaf and meets the chart of the disk-leaf in vertical segments.
* `Clasper.leafEdge_carrier`, `Clasper.isConnected_leafEdge_carrier`,
  `Clasper.isAdmissible_leafEdge`: its surface is connected, and it is admissible.
* `Clasper.isSurgeryTube_leafEdge`, `Clasper.isSurgeryMap_leafEdge_claspSurgery`: its two solid
  tori, and the surgery map.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-! ### The charts -/

/-- The incidences of the edge from a leaf to a disk-leaf: the edge joins the leaf, at its end
`false`, with the disk-leaf, at its end `true`. -/
def leafEdgeEnds : Fin 1 ⊕ Fin 1 ⊕ Fin 0 × Fin 3 ≃ Fin 1 × Bool where
  toFun := Sum.elim (fun _ => (0, false)) (Sum.elim (fun _ => (0, true)) (fun vs => vs.1.elim0))
  invFun eb := if eb.2 then Sum.inr (Sum.inl 0) else Sum.inl 0
  left_inv := by decide
  right_inv := by decide

/-- The directions of the two charts: the leaf is in standard position and the disk-leaf faces
it. -/
def leafEdgeDir : Fin 1 ⊕ Fin 1 ⊕ Fin 0 → ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 3) (fun v => v.elim0))

/-- The first lattice coordinate of the centres of the two charts: the leaf lies at the origin
and the disk-leaf at the point `26/5`. -/
def leafEdgeRe : Fin 1 ⊕ Fin 1 ⊕ Fin 0 → ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun v => v.elim0))

/-- The second lattice coordinate of the centres of the two charts. -/
def leafEdgeIm : Fin 1 ⊕ Fin 1 ⊕ Fin 0 → ℤ := fun _ => 0

/-- The chart of the leaf is the identity. -/
theorem leafEdgeChart_leaf (l : Fin 1) (p : ℝ × ℂ) :
    hexChart (leafEdgeDir (Sum.inl l)) (leafEdgeRe (Sum.inl l)) (leafEdgeIm (Sum.inl l)) p =
      p := by
  show hexChart 0 0 0 p = p
  rw [hexChart_zero]
  rfl

/-- The chart of the disk-leaf is the half turn of the band. -/
theorem leafEdgeChart_diskLeaf (d : Fin 1) (p : ℝ × ℂ) :
    hexChart (leafEdgeDir (Sum.inr (Sum.inl d))) (leafEdgeRe (Sum.inr (Sum.inl d)))
      (leafEdgeIm (Sum.inr (Sum.inl d))) p = stdFlip false p := by
  show (p.1, hexDir 3 * p.2 + hexPoint 2 0) = _
  have h : hexPoint 2 0 = 26 / 5 := by
    apply Complex.ext <;> simp [hexPoint]
    norm_num
  rw [hexDir_three, stdFlip_false, h]
  refine Prod.ext rfl ?_
  show -1 * p.2 + 26 / 5 = 26 / 5 - p.2
  ring

/-! ### The clasper -/

/-- The edge from a leaf to a disk-leaf: the flat graph clasper in `ℝ × ℂ` with one leaf, the
standard annulus, one disk-leaf, the image of the standard disc under the half turn of the
band, and one edge, the standard band.  It is a graph clasper for every set `γ` which misses the
chart of the leaf and meets the chart of the disk-leaf in vertical segments; `γ` may run through
the hole of the leaf. -/
def leafEdge (γ : Set (ℝ × ℂ)) (hl : ∀ p ∈ leafDomain, p ∉ γ)
    (hd : ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, stdFlip false p ∈ γ ↔ p.2 ∈ F) :
    GraphClasper (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      γ :=
  hexLatticeClasper γ leafEdgeEnds leafEdgeDir leafEdgeRe leafEdgeIm (by decide)
    (fun l p hp => by rw [leafEdgeChart_leaf]; exact hl p hp) (fun v => v.elim0)
    (fun d => by simp only [leafEdgeChart_diskLeaf]; exact hd)

section

variable {γ : Set (ℝ × ℂ)} {hl : ∀ p ∈ leafDomain, p ∉ γ}
  {hd : ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, stdFlip false p ∈ γ ↔ p.2 ∈ F}

/-- The leaf is the standard annulus. -/
theorem leafEdge_leaf (l : Fin 1) : (leafEdge γ hl hd).leaf l = stdAnnulus :=
  (Set.image_congr fun p _ => leafEdgeChart_leaf l p).trans (Set.image_id' _)

/-- The disk-leaf is the image of the standard disc under the half turn of the band. -/
theorem leafEdge_diskLeaf (d : Fin 1) :
    (leafEdge γ hl hd).diskLeaf d = stdFlip false '' stdDisc :=
  Set.image_congr fun p _ => leafEdgeChart_diskLeaf d p

/-- The edge is the standard band. -/
theorem leafEdge_edge (e : Fin 1) : (leafEdge γ hl hd).edge e = stdBand := by
  have h : (leafEdge γ hl hd).edge e = hexChart 0 0 0 '' (slotRot 0 '' stdBand) := rfl
  rw [h, hexChart_zero, Set.image_id, (funext slotRot_zero : slotRot 0 = id), Set.image_id]

/-- The surface of the edge from a leaf to a disk-leaf: the standard annulus, the band and the
disc at its far end. -/
theorem leafEdge_carrier :
    (leafEdge γ hl hd).carrier = stdAnnulus ∪ stdFlip false '' stdDisc ∪ stdBand := by
  unfold GraphClasper.carrier
  ext p
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (((⟨l, h⟩ | ⟨d, h⟩) | ⟨v, -⟩) | ⟨e, h⟩)
    · exact Or.inl (Or.inl ((leafEdge_leaf l).subset h))
    · exact Or.inl (Or.inr ((leafEdge_diskLeaf d).subset h))
    · exact v.elim0
    · exact Or.inr ((leafEdge_edge e).subset h)
  · rintro ((h | h) | h)
    · exact Or.inl (Or.inl (Or.inl ⟨(0 : Fin 1), (leafEdge_leaf 0).superset h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨(0 : Fin 1), (leafEdge_diskLeaf 0).superset h⟩))
    · exact Or.inr ⟨(0 : Fin 1), (leafEdge_edge 0).superset h⟩

/-- The surface of the edge from a leaf to a disk-leaf is connected. -/
theorem isConnected_leafEdge_carrier : IsConnected (leafEdge γ hl hd).carrier := by
  rw [leafEdge_carrier]
  have h2 : ((0 : ℝ), (2 : ℂ)) ∈ stdAnnulus := ⟨two_mem_stdDisc, by
    show 1 / 2 ≤ ‖(2 : ℂ)‖
    norm_num⟩
  have hB : IsPreconnected stdBand := convex_stdBand.isPreconnected
  have hD : IsPreconnected (stdFlip false '' stdDisc) :=
    convex_stdDisc.isPreconnected.image _ contMDiff_stdFlip_false.continuous.continuousOn
  have hAB : IsPreconnected (stdAnnulus ∪ stdBand) :=
    IsPreconnected.union _ h2 two_mem_stdBand isPreconnected_stdAnnulus hB
  have h3 : stdFlip false (0, 2) ∈ stdBand := stdFlip_mem_stdBand false two_mem_stdBand
  have e : stdAnnulus ∪ stdFlip false '' stdDisc ∪ stdBand =
      (stdAnnulus ∪ stdBand) ∪ stdFlip false '' stdDisc := Set.union_right_comm _ _ _
  rw [e]
  exact ⟨⟨_, Or.inl (Or.inl h2)⟩, IsPreconnected.union _ (Or.inr h3)
    (Set.mem_image_of_mem _ two_mem_stdDisc) hAB hD⟩

/-- The edge from a leaf to a disk-leaf is admissible: its one component contains the
disk-leaf. -/
theorem isAdmissible_leafEdge : (leafEdge γ hl hd).IsAdmissible := by
  intro x hx
  refine ⟨(0 : Fin 1), ?_⟩
  rw [isConnected_leafEdge_carrier.isPreconnected.connectedComponentIn hx, leafEdge_carrier,
    leafEdge_diskLeaf]
  exact fun p hp => Or.inl (Or.inr hp)

/-- The union of the charts of the leaf and of the disk-leaf. -/
theorem leafEdge_nhd :
    leafDomain ∪ stdFlip false '' diskLeafDomain =
      ⋃ c : Fin 1 ⊕ Fin 1 ⊕ Fin 0,
        hexChart (leafEdgeDir c) (leafEdgeRe c) (leafEdgeIm c) '' chartDomain c := by
  ext p
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact ⟨Sum.inl 0, p, h, leafEdgeChart_leaf 0 p⟩
    · exact ⟨Sum.inr (Sum.inl 0), q, hq, leafEdgeChart_diskLeaf 0 q⟩
  · rintro ⟨(l | d | v), q, hq, rfl⟩
    · left
      rw [leafEdgeChart_leaf]
      exact hq
    · exact Or.inr ⟨q, hq, (leafEdgeChart_diskLeaf d q).symm⟩
    · exact v.elim0

/-- The two solid tori of the edge from a leaf to a disk-leaf are the standard solid torus,
around the leaf, and its image under the half turn of the band, around the disk-leaf: the same
clasp as for the edge between two disk-leaves.  They lie in the union of the chart of the leaf,
which leaves out the cylinder through the hole of the annulus, and of the chart of the
disk-leaf. -/
theorem isSurgeryTube_leafEdge :
    (leafEdge γ hl hd).IsSurgeryTube (leafDomain ∪ stdFlip false '' diskLeafDomain)
      (fun x : Fin 1 × Bool => if x.2 then stdFlip false ∘ stdTube else stdTube) := by
  refine ⟨leafEdgeEnds, fun _ => false,
    fun c => hexChart (leafEdgeDir c) (leafEdgeRe c) (leafEdgeIm c),
    isAtlas_hexLattice γ leafEdgeEnds leafEdgeDir leafEdgeRe leafEdgeIm (by decide)
      (fun l p hp => by rw [leafEdgeChart_leaf]; exact hl p hp) (fun v => v.elim0)
      (fun d => by simp only [leafEdgeChart_diskLeaf]; exact hd), leafEdge_nhd, ?_⟩
  rintro (l | d | ⟨v, k⟩) t w -
  · refine Eq.trans ?_ (leafEdgeChart_leaf l (slotRot 0 (stdTube (t, w)))).symm
    rw [slotRot_zero]
    rfl
  · refine Eq.trans ?_ (leafEdgeChart_diskLeaf d (slotRot 0 (stdTube (t, w)))).symm
    rw [slotRot_zero]
    rfl
  · exact v.elim0

end

/-! ### Surgery -/

/-- The coordinates `claspXi` take their values in the union of the chart of a leaf at the first
core and of the chart of a disk-leaf at the second core: the thin tube around the first core
stays away from the vertical axis. -/
theorem claspXi_mem_leafEdge_nhd {p : ℝ × ℂ} (hp : p ∈ claspDom) :
    claspXi p ∈ leafDomain ∪ stdFlip false '' diskLeafDomain := by
  by_cases h1 : ‖p.2‖ < 21 / 20
  · rw [claspXi_eq_polar h1]
    left
    exact (stdTube_mem_leafDomain_of_norm_le_two _
      (by rw [norm_claspPolar_arg]; linarith)).1
  · right
    rw [claspXi_eq_bridge (mem_claspSector_of_le_norm hp.2 (not_lt.1 h1))]
    exact claspBridge_mem (mem_claspSector_of_le_norm hp.2 (not_lt.1 h1))

/-- The surgery map of the clasp is the identity outside a compact subset of the union of the
chart of a leaf at the first core and of the chart of a disk-leaf at the second core; in
particular it fixes the cylinder `‖ζ‖ ≤ 2/5` through the hole of the leaf. -/
theorem exists_isCompact_claspSurgery_leafEdge_nhd :
    ∃ K : Set (ℝ × ℂ), IsCompact K ∧ K ⊆ leafDomain ∪ stdFlip false '' diskLeafDomain ∧
      ∀ q, q ∉ K → claspSurgery q = q := by
  obtain ⟨S, hS, hmove, hsub⟩ := exists_isCompact_claspSurgery
  refine ⟨S, hS, fun q hq => ?_, fun q hq => by_contra fun h => hq (hmove q h)⟩
  rcases hsub q hq with ⟨p, hp, rfl⟩ | ⟨t, rfl⟩
  · exact claspXi_mem_leafEdge_nhd hp
  · exact Or.inl (stdTube_mem_leafDomain_of_norm_le_two t (by simp)).1

/-- **Surgery on the edge from a leaf to a disk-leaf.**  The surgery map `claspSurgery` of the
clasp realises surgery on the edge from a leaf to a disk-leaf, for every set `γ` in standard
position: the clasper is tame.  The map drags what runs through the disk-leaf once around the
leaf. -/
theorem isSurgeryMap_leafEdge_claspSurgery (γ : Set (ℝ × ℂ)) (hl : ∀ p ∈ leafDomain, p ∉ γ)
    (hd : ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, stdFlip false p ∈ γ ↔ p.2 ∈ F) :
    (leafEdge γ hl hd).IsSurgeryMap claspSurgery :=
  .of_isTubeRegluing isSurgeryTube_leafEdge
    ⟨exists_isCompact_claspSurgery_leafEdge_nhd, isTubeRegluing_of_t2 claspSurgery_spec.2⟩

end Clasper
