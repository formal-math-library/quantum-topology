/-
The realisation as a finite union of slab pieces and blocks.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Shape
import Canon.Lemmas.Topology.FiniteCoverComponents

/-!
# The pieces of the realisation

The realisation is the union of the sections of the cells times the closed slabs and of the
blocks.  These are compact and preconnected, a slab piece meets a block only in a side, and pieces
that meet have cells with one number of edges.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.slabPiece`, `SkeinStructure.Guts.DiscSystem.piece`: the pieces.

## Main results

* `SkeinStructure.Guts.DiscSystem.iUnion_piece`: they make the realisation.
* `SkeinStructure.Guts.DiscSystem.exists_height_of_mem_block`: where they meet.
* `SkeinStructure.Guts.DiscSystem.card_eq_of_meet`: the number of edges is constant.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
variable {i i' : Fin m} {V V' : Set (Σ i, Fin (D.sides i))}

variable (D) in
/-- The section of a cell at the parameter `0` times the closed slab of its disc. -/
def slabPiece (i : Fin m) (V : Set (Σ i, Fin (D.sides i))) : Set X :=
  D.slab i '' (((↑) ⁻¹' D.cellSection i V 0) ×ˢ Icc (-1) 1)

variable (D) in
/-- The cells with their discs. -/
abbrev Slabs : Type :=
  {v : Fin m × Set (Σ i, Fin (D.sides i)) // v.2 ∈ D.cellsOn v.1}

variable (D) in
/-- The pieces of the realisation by blocks `K`: slab pieces and blocks. -/
def piece (K : Set (Set X) → Set X) : D.Slabs ⊕ D.regions → Set X :=
  Sum.elim (fun v => D.slabPiece v.1.1 v.1.2) (fun Φ => K Φ)

variable (D) in
/-- The number of edges of the cells of a piece. -/
def pieceCard : D.Slabs ⊕ D.regions → ℕ :=
  Sum.elim (fun v => v.1.2.ncard) (fun Φ => Φ.1.ncard)

/-- The pieces are finitely many. -/
theorem finite_pieceIndex : Finite (D.Slabs ⊕ D.regions) :=
  have := (finite_regions (D := D)).to_subtype
  inferInstance

/-- The pieces make the realisation. -/
theorem iUnion_piece (K : Set (Set X) → Set X) : ⋃ a, D.piece K a = D.realisation K := by
  ext x
  simp only [mem_iUnion, realisation, mem_union, sectionSet]
  constructor
  · rintro ⟨⟨⟨i, V⟩, hV⟩ | Φ, hx⟩
    · obtain ⟨p, ⟨hz, ht⟩, e⟩ := hx
      exact Or.inl ⟨i, p, ⟨mem_iUnion₂.2 ⟨V, hV, hz⟩, ht⟩, e⟩
    · exact Or.inr ⟨Φ.1, Φ.2, hx⟩
  · rintro (⟨i, p, ⟨hz, ht⟩, e⟩ | ⟨Φ, hΦ, hx⟩)
    · obtain ⟨V, hV, hzV⟩ := mem_iUnion₂.1 hz
      exact ⟨Sum.inl ⟨(i, V), hV⟩, p, ⟨hzV, ht⟩, e⟩
    · exact ⟨Sum.inr ⟨Φ, hΦ⟩, hx⟩

/-- A slab piece is compact and preconnected. -/
theorem isCompact_slabPiece (i : Fin m) (V : Set (Σ i, Fin (D.sides i))) :
    IsCompact (D.slabPiece i V) ∧ IsPreconnected (D.slabPiece i V) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  obtain ⟨h1, h2⟩ := isClosed_preimage_cellSection (i := i) (t := 0) V
  have hc := (D.isOpenEmbedding_slab i).continuous
  exact ⟨(h1.isCompact.prod isCompact_Icc).image hc,
    (h2.prod isPreconnected_Icc).image _ hc.continuousOn⟩

/-- A slab piece tells its cell. -/
theorem slabPiece_inj (hX : IsPared P) (hD : D.IsPrime) (hV : V ∈ D.cellsOn i)
    (hV' : V' ∈ D.cellsOn i') {x : X} (hx : x ∈ D.slabPiece i V) (hx' : x ∈ D.slabPiece i' V') :
    i' = i ∧ V' = V := by
  obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hx
  obtain ⟨p', ⟨hp', -⟩, e⟩ := hx'
  obtain rfl : i' = i := by
    by_contra h
    exact disjoint_left.1 (D.disjoint_range h) ⟨p', e⟩ ⟨p, rfl⟩
  obtain rfl := (D.isOpenEmbedding_slab i').injective e
  refine ⟨rfl, by_contra fun hne => disjoint_left.1 ?_ hp' hp⟩
  exact (disjoint_cellSection hX hD hV'.1 hV.1 hne (fun s hs => hs.elim (hV'.2 s) (hV.2 s))
    (by simp) (by simp)).preimage _

/-- A side of a cell is in the blocks of the regions of its sides alone. -/
theorem side_mem_block_iff' (hX : IsPared P) (hD : D.IsPrime) {M : Mating D} {W : WallFamily M}
    (B : Blocks W) {Φ : Set (Set X)} (hΦ : Φ ∈ D.regions) (hV : V ∈ D.cellsOn i) {b : Bool}
    {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) ∈ D.cellSection i V 0) :
    D.side i b z ∈ B.block Φ ↔ D.cellFaces b V = Φ := by
  rw [B.side_mem_block_iff hΦ]
  refine ⟨fun ⟨w, V', z', hV', he, hz', e⟩ => ?_, fun he => ⟨(i, b), V, z, hV, he, hz, rfl⟩⟩
  obtain ⟨hw, rfl⟩ := side_inj e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
  rw [eq_of_mem_cellSection hX hD hV hV' (by simp) (by simp) hz hz', he]

/-- A slab piece meets a block only in a side, whose region is that of the block. -/
theorem exists_height_of_mem_block (hX : IsPared P) (hD : D.IsPrime) {M : Mating D}
    {W : WallFamily M} (B : Blocks W) {Φ : Set (Set X)} (hΦ : Φ ∈ D.regions)
    (hV : V ∈ D.cellsOn i) {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) ∈ D.cellSection i V 0)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (h : D.slab i (z, t) ∈ B.block Φ) :
    ∃ b, t = height b ∧ D.cellFaces b V = Φ := by
  obtain ⟨b, rfl⟩ : ∃ b, t = height b := by
    rcases ht.1.eq_or_lt with e | e
    · exact ⟨false, by simp [height, ← e]⟩
    rcases ht.2.eq_or_lt with e' | e'
    · exact ⟨true, by simp [height, e']⟩
    exact absurd ⟨e, e'⟩ ((slab_mem_cut_iff i _).1 (B.block_subset hΦ h))
  exact ⟨b, rfl, (side_mem_block_iff' hX hD B hΦ hV hz).1 h⟩

/-- The pieces are closed and preconnected. -/
theorem isClosed_piece (hX : IsPared P) {M : Mating D} {W : WallFamily M} (B : Blocks W)
    (a : D.Slabs ⊕ D.regions) :
    IsClosed (D.piece B.block a) ∧ IsPreconnected (D.piece B.block a) := by
  have := hX.t2Space
  rcases a with v | Φ
  · exact ⟨(isCompact_slabPiece _ _).1.isClosed, (isCompact_slabPiece _ _).2⟩
  · exact ⟨(B.isCompact_block Φ.2).isClosed, B.isPreconnected_block Φ.2⟩

/-- **Pieces that meet have cells with one number of edges.** -/
theorem card_eq_of_meet (hX : IsPared P) (hD : D.IsPrime) {M : Mating D} {W : WallFamily M}
    (B : Blocks W) {a a' : D.Slabs ⊕ D.regions} {x : X} (ha : x ∈ D.piece B.block a)
    (ha' : x ∈ D.piece B.block a') : D.pieceCard a = D.pieceCard a' := by
  have key : ∀ (v : D.Slabs) (Φ : D.regions), x ∈ D.slabPiece v.1.1 v.1.2 → x ∈ B.block Φ →
      v.1.2.ncard = Φ.1.ncard := by
    rintro v Φ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ hx
    obtain ⟨b, -, hb⟩ := exists_height_of_mem_block hX hD B Φ.2 v.2 hz ht hx
    rw [← hb, ncard_cellFaces hD v.2.1]
  rcases a with v | Φ <;> rcases a' with v' | Φ'
  · obtain ⟨-, h⟩ := slabPiece_inj hX hD v'.2 v.2 ha' ha
    exact congrArg Set.ncard h
  · exact key v Φ' ha ha'
  · exact (key v' Φ ha' ha).symm
  · have h : Φ.1 = Φ'.1 := by_contra fun h =>
      disjoint_left.1 (B.disjoint_block Φ.2 Φ'.2 h) ha ha'
    exact congrArg Set.ncard h

/-- Every piece has cells with two edges at least. -/
theorem two_le_pieceCard (hD : D.IsPrime) (a : D.Slabs ⊕ D.regions) : 2 ≤ D.pieceCard a := by
  rcases a with v | ⟨Φ, w, V, hV, rfl⟩
  · exact two_le_ncard_of_mem_cells hD v.2.1
  · show 2 ≤ (D.cellFaces w.2 V).ncard
    rw [ncard_cellFaces hD hV.1]
    exact two_le_ncard_of_mem_cells hD hV.1

end SkeinStructure.Guts.DiscSystem

end
