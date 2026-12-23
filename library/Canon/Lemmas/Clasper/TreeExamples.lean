/-
Flat graph claspers in `ℝ × ℂ` that serve as examples and counterexamples of tree claspers: the
edge from a leaf to a disk-leaf, the edge between two disk-leaves for vertical lines through
chosen points, and the hexagonal ring.
-/
import Canon.Lemmas.Clasper.CylinderEdge
import Canon.Lemmas.Clasper.HexLattice
import Canon.Lemmas.Clasper.YTree

/-!
# Examples for tree claspers

## Main results

* `Clasper.isTree_leafEdge`, `Clasper.not_simplyConnectedSpace_leafEdge_carrier`,
  `Clasper.isSimple_leafEdge`: the edge from a leaf to a disk-leaf is a tree clasper, its surface
  is not simply connected, and it is simple if the set crosses the disk-leaf once; the case
  `Clasper.stdLeafEdge` of the two lines.
* `Clasper.edgeLines`, `Clasper.exChart_mem_edgeLines`: vertical lines through chosen points of
  the two disk-leaves of `Clasper.edgeTree`, in standard position.
* `Clasper.isSimple_edgeTree_edgeLines_iff`: the edge is simple for these lines exactly when one
  line crosses each disk-leaf.
* `Clasper.isConnected_carrier_hexRing`: the surface of the hexagonal ring is connected.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### The edge from a leaf to a disk-leaf -/

section LeafEdge

variable {γ : Set (ℝ × ℂ)} {hl : ∀ p ∈ leafDomain, p ∉ γ}
  {hd : ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, stdFlip false p ∈ γ ↔ p.2 ∈ F}

/-- The edge from a leaf to a disk-leaf is a tree clasper: its surface is connected, and it has
no node, so that its nodes and edges form the standard band, which is convex. -/
theorem isTree_leafEdge : (leafEdge γ hl hd).IsTree := by
  refine ⟨isConnected_leafEdge_carrier, ?_⟩
  have h : (⋃ v, (leafEdge γ hl hd).node v) ∪ ⋃ e, (leafEdge γ hl hd).edge e = stdBand := by
    ext p
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨v, -⟩ | ⟨e, he⟩)
      · exact v.elim0
      · exact (leafEdge_edge e).subset he
    · exact fun h => Or.inr ⟨(0 : Fin 1), (leafEdge_edge 0).superset h⟩
  rw [h]
  have := convex_stdBand.contractibleSpace ⟨_, two_mem_stdBand⟩
  infer_instance

/-- The surface of the edge from a leaf to a disk-leaf is not simply connected: the unit circle
lies in the leaf and winds once around the vertical axis, which the surface does not meet. -/
theorem not_simplyConnectedSpace_leafEdge_carrier :
    ¬ SimplyConnectedSpace ↥(leafEdge γ hl hd).carrier := by
  refine not_simplyConnectedSpace_of_circle (r := 1) one_pos ?_ fun θ => ?_
  · intro p hp h0
    rw [leafEdge_carrier] at hp
    rcases hp with (hp | ⟨q, hq, rfl⟩) | hp
    · have h1 : (1 / 2 : ℝ) ≤ ‖p.2‖ := hp.2
      rw [h0, norm_zero] at h1
      norm_num at h1
    · rw [stdFlip_false] at h0
      have h2 : q.2 = 26 / 5 := (sub_eq_zero.1 h0).symm
      have h3 : q.2.re ≤ ‖q.2‖ := Complex.re_le_norm _
      have h4 : ‖q.2‖ ≤ 29 / 10 := hq.2.1
      have h5 : q.2.re = 26 / 5 := by
        rw [h2]
        norm_num
      linarith
    · have h3 : 2 ≤ p.2.re := hp.2.1
      rw [h0] at h3
      norm_num at h3
  · rw [leafEdge_carrier]
    have hn : ‖((1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ = 1 := by
      rw [Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]
    refine Or.inl (Or.inl ⟨stdDisc_mem_of_norm_le_two ?_, ?_⟩)
    · rw [hn]
      norm_num
    · show 1 / 2 ≤ ‖((1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖
      rw [hn]
      norm_num

/-- If `γ` meets the chart of the disk-leaf exactly in the vertical segment over its centre, the
disk-leaf of the edge from a leaf to a disk-leaf meets `γ` in its centre only. -/
theorem leafEdge_diskLeaf_inter (h : ∀ p ∈ diskLeafDomain, stdFlip false p ∈ γ ↔ p.2 = 0)
    (d : Fin 1) : (leafEdge γ hl hd).diskLeaf d ∩ γ = {stdFlip false (0, 0)} := by
  rw [leafEdge_diskLeaf]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hp⟩
    have hq2 : q.2 = 0 := (h q (stdDisc_subset_diskLeafDomain hq)).1 hp
    exact congrArg (stdFlip false) (Prod.ext hq.1 hq2)
  · rintro rfl
    exact ⟨⟨_, zero_mem_stdDisc, rfl⟩, (h _ (stdDisc_subset_diskLeafDomain zero_mem_stdDisc)).2 rfl⟩

/-- If `γ` crosses the disk-leaf once, in its centre, the edge from a leaf to a disk-leaf is a
simple graph clasper. -/
theorem isSimple_leafEdge (h : ∀ p ∈ diskLeafDomain, stdFlip false p ∈ γ ↔ p.2 = 0) :
    (leafEdge γ hl hd).IsSimple :=
  fun d => ⟨_, leafEdge_diskLeaf_inter h d⟩

end LeafEdge

/-- The edge from a leaf to a disk-leaf for the two lines is a tree clasper. -/
theorem isTree_stdLeafEdge : stdLeafEdge.IsTree :=
  isTree_leafEdge

/-- The surface of the edge from a leaf to a disk-leaf for the two lines is not simply
connected. -/
theorem not_simplyConnectedSpace_stdLeafEdge_carrier :
    ¬ SimplyConnectedSpace ↥stdLeafEdge.carrier :=
  not_simplyConnectedSpace_leafEdge_carrier

/-- The edge from a leaf to a disk-leaf for the two lines is simple: the second line crosses its
disk-leaf once, and the first runs through the hole of its leaf. -/
theorem isSimple_stdLeafEdge : stdLeafEdge.IsSimple :=
  isSimple_leafEdge fun _ hp => (mem_stdLines_iff_of_mem_diskLeafDomain hp).2

/-! ### Vertical lines through chosen points of two disk-leaves -/

/-- The vertical lines of `ℝ × ℂ` over the points of `F₀` and over the points `26/5 - ζ` for `ζ`
in `F₁`.  The points near `0` lie in the standard disc, the points `26/5 - ζ` with `ζ` near `0`
in its image under the half turn of the band: these are the two disk-leaves of
`Clasper.edgeTree`. -/
def edgeLines (F₀ F₁ : Finset ℂ) : Set (ℝ × ℂ) := {p | p.2 ∈ F₀ ∨ 26 / 5 - p.2 ∈ F₁}

/-- Over the chart domain of a disk-leaf no point is nearer than `1/2` to the point `26/5`. -/
theorem le_norm_sub_of_mem_diskLeafDomain {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    1 / 2 ≤ ‖(26 / 5 : ℂ) - p.2‖ := by
  have hre : p.2.re < 7 / 2 := by
    rcases hp with ⟨-, h⟩ | ⟨-, -, h, -⟩
    · exact lt_of_le_of_lt (Complex.re_le_norm _) (h.trans (by norm_num))
    · exact h
  have h1 : ((26 / 5 : ℂ) - p.2).re ≤ ‖(26 / 5 : ℂ) - p.2‖ := Complex.re_le_norm _
  have h2 : ((26 / 5 : ℂ) - p.2).re = 26 / 5 - p.2.re := by
    rw [Complex.sub_re]
    norm_num
  linarith

section EdgeLines

variable {F₀ F₁ : Finset ℂ} (h₀ : ∀ ζ ∈ F₀, ‖ζ‖ < 1 / 2) (h₁ : ∀ ζ ∈ F₁, ‖ζ‖ < 1 / 2)

include h₀ h₁ in
/-- The lines over points of `F₀` and `F₁` near the centres are in standard position for the two
charts of the edge between two disk-leaves: they meet the first chart in the segments over `F₀`
and the second in the segments over `F₁`. -/
theorem exChart_mem_edgeLines (d : Fin 2) : ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ edgeLines F₀ F₁ ↔ p.2 ∈ F := by
  fin_cases d
  · refine ⟨F₀, h₀, fun p hp => ?_⟩
    show p.2 ∈ F₀ ∨ 26 / 5 - p.2 ∈ F₁ ↔ p.2 ∈ F₀
    exact ⟨fun h => h.resolve_right fun h' =>
      absurd (h₁ _ h') (not_lt.2 (le_norm_sub_of_mem_diskLeafDomain hp)), Or.inl⟩
  · refine ⟨F₁, h₁, fun p hp => ?_⟩
    show (stdFlip false p).2 ∈ F₀ ∨ 26 / 5 - (stdFlip false p).2 ∈ F₁ ↔ p.2 ∈ F₁
    rw [stdFlip_false]
    have e : (26 / 5 : ℂ) - (26 / 5 - p.2) = p.2 := by ring
    show 26 / 5 - p.2 ∈ F₀ ∨ 26 / 5 - (26 / 5 - p.2) ∈ F₁ ↔ p.2 ∈ F₁
    rw [e]
    exact ⟨fun h => h.resolve_left fun h' =>
      absurd (h₀ _ h') (not_lt.2 (le_norm_sub_of_mem_diskLeafDomain hp)), Or.inr⟩

/-- The first disk-leaf of the edge meets the lines in the points of `F₀`, at height `0`. -/
theorem edgeTree_edgeLines_diskLeaf_zero_inter :
    (edgeTree (edgeLines F₀ F₁) (exChart_mem_edgeLines h₀ h₁)).diskLeaf (0 : Fin 2) ∩
      edgeLines F₀ F₁ = (fun ζ : ℂ => ((0 : ℝ), ζ)) '' (F₀ : Set ℂ) := by
  have hd : (edgeTree (edgeLines F₀ F₁) (exChart_mem_edgeLines h₀ h₁)).diskLeaf (0 : Fin 2) =
      id '' stdDisc := rfl
  rw [hd, Set.image_id]
  ext p
  constructor
  · rintro ⟨hp, hpγ⟩
    have h : p.2 ∈ F₀ := hpγ.resolve_right fun h' => absurd (h₁ _ h')
      (not_lt.2 (le_norm_sub_of_mem_diskLeafDomain (stdDisc_subset_diskLeafDomain hp)))
    exact ⟨p.2, h, Prod.ext hp.1.symm rfl⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨stdDisc_mem_of_norm_le_two ((h₀ ζ hζ).le.trans (by norm_num)), Or.inl hζ⟩

/-- The second disk-leaf of the edge meets the lines in the points `26/5 - ζ` for `ζ` in `F₁`,
at height `0`. -/
theorem edgeTree_edgeLines_diskLeaf_one_inter :
    (edgeTree (edgeLines F₀ F₁) (exChart_mem_edgeLines h₀ h₁)).diskLeaf (1 : Fin 2) ∩
      edgeLines F₀ F₁ = (fun ζ : ℂ => ((0 : ℝ), 26 / 5 - ζ)) '' (F₁ : Set ℂ) := by
  have hd : (edgeTree (edgeLines F₀ F₁) (exChart_mem_edgeLines h₀ h₁)).diskLeaf (1 : Fin 2) =
      stdFlip false '' stdDisc := rfl
  rw [hd]
  ext p
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hpγ⟩
    have hpγ' : 26 / 5 - q.2 ∈ F₀ ∨ 26 / 5 - (26 / 5 - q.2) ∈ F₁ := by
      rw [stdFlip_false] at hpγ
      exact hpγ
    have e : (26 / 5 : ℂ) - (26 / 5 - q.2) = q.2 := by ring
    rw [e] at hpγ'
    have h : q.2 ∈ F₁ := hpγ'.resolve_left fun h' => absurd (h₀ _ h')
      (not_lt.2 (le_norm_sub_of_mem_diskLeafDomain (stdDisc_subset_diskLeafDomain hq)))
    refine ⟨q.2, h, ?_⟩
    rw [stdFlip_false]
    exact Prod.ext hq.1.symm rfl
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨⟨(0, ζ), stdDisc_mem_of_norm_le_two ((h₁ ζ hζ).le.trans (by norm_num)), ?_⟩, Or.inr ?_⟩
    · rw [stdFlip_false]
    · show 26 / 5 - (26 / 5 - ζ) ∈ F₁
      have e : (26 / 5 : ℂ) - (26 / 5 - ζ) = ζ := by ring
      rw [e]
      exact hζ

/-- The edge between two disk-leaves is a simple graph clasper for the lines over `F₀` and `F₁`
exactly when each of the two sets has one point: one line crosses each disk-leaf. -/
theorem isSimple_edgeTree_edgeLines_iff :
    (edgeTree (edgeLines F₀ F₁) (exChart_mem_edgeLines h₀ h₁)).IsSimple ↔
      F₀.card = 1 ∧ F₁.card = 1 := by
  have hi0 : Function.Injective fun ζ : ℂ => ((0 : ℝ), ζ) := fun a b h => congrArg Prod.snd h
  have hi1 : Function.Injective fun ζ : ℂ => ((0 : ℝ), (26 / 5 : ℂ) - ζ) := fun a b h =>
    sub_right_injective (congrArg Prod.snd h)
  have key0 : (∃ x, (edgeTree (edgeLines F₀ F₁) (exChart_mem_edgeLines h₀ h₁)).diskLeaf
      (0 : Fin 2) ∩ edgeLines F₀ F₁ = {x}) ↔ F₀.card = 1 := by
    rw [edgeTree_edgeLines_diskLeaf_zero_inter h₀ h₁, ← Set.ncard_eq_one,
      Set.ncard_image_of_injective _ hi0, Set.ncard_coe_finset]
  have key1 : (∃ x, (edgeTree (edgeLines F₀ F₁) (exChart_mem_edgeLines h₀ h₁)).diskLeaf
      (1 : Fin 2) ∩ edgeLines F₀ F₁ = {x}) ↔ F₁.card = 1 := by
    rw [edgeTree_edgeLines_diskLeaf_one_inter h₀ h₁, ← Set.ncard_eq_one,
      Set.ncard_image_of_injective _ hi1, Set.ncard_coe_finset]
  rw [← key0, ← key1]
  exact Fin.forall_fin_two

end EdgeLines

/-! ### The hexagonal ring -/

/-- The surface of the hexagonal ring is connected: each node with its three edges and each
disk-leaf with its edge is connected, a node and its disk-leaf share an edge, and so do
neighbouring nodes of the ring. -/
theorem isConnected_carrier_hexRing : IsConnected hexRing.carrier := by
  -- a node with its three edges, and a disk-leaf with its edge
  have hstar : IsPreconnected (stdDisc ∪ ⋃ k : Fin 3, slotRot k '' stdBand) := by
    have hU : ∀ k : Fin 3, IsPreconnected (stdDisc ∪ slotRot k '' stdBand) := fun k => by
      refine IsPreconnected.union (slotRot k (0, 2)) ?_ ⟨_, two_mem_stdBand, rfl⟩
        convex_stdDisc.isPreconnected
        (convex_stdBand.isPreconnected.image _ (contDiff_slotRot k).continuous.continuousOn)
      refine stdDisc_mem_of_norm_le_two ?_
      rw [norm_mul, norm_slotDir]
      simp
    rw [Set.union_iUnion]
    exact isPreconnected_iUnion ⟨(0, 0), Set.mem_iInter.2 fun k => Or.inl zero_mem_stdDisc⟩ hU
  have hleaf : IsPreconnected (stdDisc ∪ slotRot 0 '' stdBand) := by
    have h0 : slotRot 0 '' stdBand = stdBand := by
      rw [funext slotRot_zero, Set.image_id']
    rw [h0]
    exact IsPreconnected.union _ two_mem_stdDisc two_mem_stdBand convex_stdDisc.isPreconnected
      convex_stdBand.isPreconnected
  let S : Fin 6 → Set (ℝ × ℂ) := fun v =>
    hexChart v (hexRe v) (hexIm v) '' (stdDisc ∪ ⋃ k : Fin 3, slotRot k '' stdBand)
  let L : Fin 6 → Set (ℝ × ℂ) := fun v =>
    hexChart (v + 3) (2 * hexRe v) (2 * hexIm v) '' (stdDisc ∪ slotRot 0 '' stdBand)
  have hS : ∀ v, IsPreconnected (S v) := fun v =>
    hstar.image _ (continuous_rigidChart _ _).continuousOn
  have hL : ∀ v, IsPreconnected (L v) := fun v =>
    hleaf.image _ (continuous_rigidChart _ _).continuousOn
  -- the edges, seen from their ends
  have hedgeN : ∀ (v : Fin 6) (s : Fin 3), hexRing.edge (hexRingEnds (Sum.inr (Sum.inr (v, s)))).1 =
      hexChart v (hexRe v) (hexIm v) '' (slotRot s '' stdBand) := fun v s =>
    hexLatticeClasper_edge (Sum.inr (Sum.inr (v, s)))
  have hedgeD : ∀ v : Fin 6, hexRing.edge (hexRingEnds (Sum.inr (Sum.inl v))).1 =
      hexChart (v + 3) (2 * hexRe v) (2 * hexIm v) '' (slotRot 0 '' stdBand) := fun v =>
    hexLatticeClasper_edge (Sum.inr (Sum.inl v))
  have hedgeS : ∀ (v : Fin 6) (s : Fin 3),
      hexRing.edge (hexRingEnds (Sum.inr (Sum.inr (v, s)))).1 ⊆ S v := by
    intro v s
    rw [hedgeN]
    exact Set.image_mono fun q hq => Or.inr (Set.mem_iUnion.2 ⟨s, hq⟩)
  have hedgeL : ∀ v : Fin 6, hexRing.edge (hexRingEnds (Sum.inr (Sum.inl v))).1 ⊆ L v := by
    intro v
    rw [hedgeD]
    exact Set.image_mono Set.subset_union_right
  have hne : ∀ e, (hexRing.edge e).Nonempty := fun e =>
    (Set.Nonempty.image _ ⟨_, two_mem_stdBand⟩).image _
  -- the pieces are chained along the ring
  let T : Fin 6 → Set (ℝ × ℂ) := fun v => S v ∪ L v
  have hT : ∀ v, IsPreconnected (T v) := by
    intro v
    obtain ⟨p, hp⟩ := hne (hexRingEnds (Sum.inr (Sum.inr (v, 0)))).1
    have h1 : (hexRingEnds (Sum.inr (Sum.inr (v, 0)))).1 = (hexRingEnds (Sum.inr (Sum.inl v))).1 :=
      rfl
    exact IsPreconnected.union p (hedgeS v 0 hp) (hedgeL v (h1 ▸ hp)) (hS v) (hL v)
  have hlink : ∀ v : Fin 6, (T v ∩ T (v + 1)).Nonempty := by
    intro v
    obtain ⟨p, hp⟩ := hne (hexRingEnds (Sum.inr (Sum.inr (v, 1)))).1
    have h1 : ∀ v : Fin 6, (hexRingEnds (Sum.inr (Sum.inr (v, 1)))).1 =
        (hexRingEnds (Sum.inr (Sum.inr (v + 1, 2)))).1 := by decide
    exact ⟨p, Or.inl (hedgeS v 1 hp), Or.inl (hedgeS (v + 1) 2 (h1 v ▸ hp))⟩
  have hchain : ∀ i : Fin 6,
      Relation.ReflTransGen (fun i j : Fin 6 => (T i ∩ T j).Nonempty) 0 i := by
    intro i
    fin_cases i
    · exact .refl
    · exact .single (hlink 0)
    · exact (Relation.ReflTransGen.single (hlink 0)).tail (hlink 1)
    · exact ((Relation.ReflTransGen.single (hlink 0)).tail (hlink 1)).tail (hlink 2)
    · exact (((Relation.ReflTransGen.single (hlink 0)).tail (hlink 1)).tail (hlink 2)).tail
        (hlink 3)
    · exact ((((Relation.ReflTransGen.single (hlink 0)).tail (hlink 1)).tail (hlink 2)).tail
        (hlink 3)).tail (hlink 4)
  have hchain' : ∀ i : Fin 6,
      Relation.ReflTransGen (fun i j : Fin 6 => (T i ∩ T j).Nonempty) i 0 := by
    intro i
    fin_cases i
    · exact .refl
    · exact ((((Relation.ReflTransGen.single (hlink 1)).tail (hlink 2)).tail (hlink 3)).tail
        (hlink 4)).tail (hlink 5)
    · exact (((Relation.ReflTransGen.single (hlink 2)).tail (hlink 3)).tail (hlink 4)).tail
        (hlink 5)
    · exact ((Relation.ReflTransGen.single (hlink 3)).tail (hlink 4)).tail (hlink 5)
    · exact (Relation.ReflTransGen.single (hlink 4)).tail (hlink 5)
    · exact .single (hlink 5)
  have hpre : IsPreconnected (⋃ v, T v) :=
    IsPreconnected.iUnion_of_reflTransGen hT fun i j => (hchain' i).trans (hchain j)
  -- the surface is the union of the pieces
  have hcar : hexRing.carrier = ⋃ v, T v := by
    apply Set.Subset.antisymm
    · rintro p (((hp | hp) | hp) | hp)
      · obtain ⟨l, -⟩ := Set.mem_iUnion.1 hp
        exact l.elim0
      · obtain ⟨d, q, hq, rfl⟩ := Set.mem_iUnion.1 hp
        exact Set.mem_iUnion.2 ⟨d, Or.inr ⟨q, Or.inl hq, rfl⟩⟩
      · obtain ⟨v, q, hq, rfl⟩ := Set.mem_iUnion.1 hp
        exact Set.mem_iUnion.2 ⟨v, Or.inl ⟨q, Or.inl hq, rfl⟩⟩
      · obtain ⟨e, he⟩ := Set.mem_iUnion.1 hp
        have h1 : ∀ e : Fin 12, ∃ v s, e = (hexRingEnds (Sum.inr (Sum.inr (v, s)))).1 := by decide
        obtain ⟨v, s, rfl⟩ := h1 e
        exact Set.mem_iUnion.2 ⟨v, Or.inl (hedgeS v s he)⟩
    · refine Set.iUnion_subset fun v => Set.union_subset ?_ ?_
      · rintro _ ⟨q, hq | hq, rfl⟩
        · exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨v, q, hq, rfl⟩))
        · obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hq
          refine Or.inr (Set.mem_iUnion.2 ⟨(hexRingEnds (Sum.inr (Sum.inr (v, s)))).1, ?_⟩)
          rw [hedgeN]
          exact ⟨q, hs, rfl⟩
      · rintro _ ⟨q, hq | hq, rfl⟩
        · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨v, q, hq, rfl⟩)))
        · refine Or.inr (Set.mem_iUnion.2 ⟨(hexRingEnds (Sum.inr (Sum.inl v))).1, ?_⟩)
          rw [hedgeD]
          exact ⟨q, hq, rfl⟩
  rw [hcar]
  exact ⟨⟨_, Set.mem_iUnion.2 ⟨0, Or.inl ⟨(0, 0), Or.inl zero_mem_stdDisc, rfl⟩⟩⟩, hpre⟩

end Clasper
