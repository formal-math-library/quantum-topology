/-
The squares of a spanning family and the pieces they leave of the bundle part.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Lower.Crossings
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Characteristic
import Canon.Manifold3.ProductDisc

/-!
# The pieces of a spanned bundle part

A spanning family gives disjoint product neighbourhoods of squares in the bundle part, whose open
slabs leave pieces, each a prism or a solid torus.  A component of what is left either carries a
side of a slab or is a component of the bundle part, so there are finitely many and they are open
in what is left.

## Main results

* `SkeinStructure.Guts.exists_squares`.
* `SkeinStructure.Guts.isClosed_intervalBundlePart`,
  `SkeinStructure.Guts.frontier_intervalBundlePart_subset`.
* `SkeinStructure.Guts.finite_pieces`, `SkeinStructure.Guts.exists_isOpen_piece`.
-/

open Set Topology Metric Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P B C : Set X}

/-- The open slabs of a family of product neighbourhoods, between the heights `-1` and `1`. -/
def slabs {ι Z : Type*} (e : ι → Z × ℝ → X) : Set X :=
  ⋃ s, e s '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}

/-- **The squares of a spanning family**, with their neighbourhoods in the bundle part. -/
theorem exists_squares [T2Space X] {E : Finset (Set X)} (h : Spans P B E) :
    ∃ e : E → (I × I) × ℝ → X, (∀ Q, IsSquareCollar P (e Q)) ∧ (∀ Q, core (e Q) = Q.1) ∧
      (Pairwise fun Q Q' => Disjoint (range (e Q)) (range (e Q'))) ∧
      (∀ Q, range (e Q) ⊆ B) ∧
      ∀ y ∈ B \ slabs e, IsPrism P (connectedComponentIn (B \ slabs e) y) ∨
        Nonempty (connectedComponentIn (B \ slabs e) y ≃ₜ closedBall (0 : ℂ) 1 × Circle) := by
  classical
  obtain ⟨hE, hdis, c, hc, hcB, hc0, hcP, hrest⟩ := h
  choose q hq hrange hqP _ using fun Q : E => (hE Q.1 Q.2).1
  have hsurj : ∀ Q : E, ∀ x ∈ Q.1, ∃ p, q Q (p, 0) = x := fun Q x hx =>
    mem_range.1 ((hrange Q).symm ▸ hx)
  have hmem : ∀ (Q : E) p, q Q (p, 0) ∈ Q.1 := fun Q p => hrange Q ▸ mem_range_self p
  let g : (Q : E) → I × I → ↥(⋃ Q ∈ E, Q) := fun Q p =>
    ⟨q Q (p, 0), mem_biUnion Q.2 (hmem Q p)⟩
  have hgc : ∀ Q, Continuous (g Q) := fun Q =>
    ((hq Q).continuous.comp (by fun_prop)).subtype_mk _
  have hgi : ∀ Q, Function.Injective (g Q) := fun Q p p' e =>
    congrArg Prod.fst ((hq Q).injective (congrArg Subtype.val e))
  have hgr : ∀ Q, range (g Q) = Subtype.val ⁻¹' Q.1 := fun Q => by
    ext ⟨x, hx⟩
    refine ⟨fun ⟨p, hp⟩ => ?_, fun h => ?_⟩
    · obtain rfl : q Q (p, 0) = x := congrArg Subtype.val hp
      exact hmem Q p
    · obtain ⟨p, hp⟩ := hsurj Q x h
      exact ⟨p, Subtype.ext hp⟩
  have hgo : ∀ Q, IsOpenEmbedding (g Q) := fun Q => by
    refine ⟨((hgc Q).isClosedEmbedding (hgi Q)).isEmbedding, ?_⟩
    have hcl : IsClosed (⋃ Q' : {Q' : E // Q' ≠ Q}, range (g Q'.1)) :=
      isClosed_iUnion_of_finite fun Q' => (isCompact_range (hgc Q'.1)).isClosed
    have heq : range (g Q) = (⋃ Q' : {Q' : E // Q' ≠ Q}, range (g Q'.1))ᶜ := by
      ext ⟨x, hx⟩
      simp only [hgr, mem_preimage, mem_compl_iff, mem_iUnion, not_exists]
      refine ⟨fun h Q' h' => disjoint_left.1
        (hdis Q'.1.2 Q.2 fun e => Q'.2 (Subtype.ext e)) h' h, fun h => ?_⟩
      obtain ⟨Q', hQ', hxQ'⟩ := mem_iUnion₂.1 hx
      by_contra hne
      exact h ⟨⟨Q', hQ'⟩, fun e => hne (congrArg Subtype.val e ▸ hxQ')⟩ hxQ'
    exact heq ▸ hcl.isOpen_compl
  let e : E → (I × I) × ℝ → X := fun Q p => c (g Q p.1, p.2)
  have hslab : slabs e = c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
    ext y
    simp only [slabs, mem_iUnion, mem_image]
    refine ⟨fun ⟨Q, p, hp, e'⟩ => ⟨(g Q p.1, p.2), hp, e'⟩, fun ⟨⟨x, t⟩, hp, e'⟩ => ?_⟩
    obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.1 x.2
    obtain ⟨p, hp'⟩ := hsurj ⟨Q, hQ⟩ x hxQ
    have hgx : g ⟨Q, hQ⟩ p = x := Subtype.ext hp'
    exact ⟨⟨Q, hQ⟩, (p, t), hp, by simpa [e, hgx] using e'⟩
  refine ⟨e, fun Q => ⟨hc.comp ((hgo Q).prodMap IsOpenEmbedding.id), fun p =>
    (hcP _ _).trans (hqP Q p.1)⟩, fun Q => ?_, fun Q Q' hne => ?_,
    fun Q => range_subset_iff.2 fun p => hcB (mem_range_self _), fun y hy => ?_⟩
  · ext x
    refine ⟨fun ⟨⟨p, t⟩, (ht : t = 0), hx⟩ => ?_, fun hx => ?_⟩
    · subst ht hx
      show c (g Q p, 0) ∈ Q.1
      rw [hc0]
      exact hmem Q p
    · obtain ⟨p, rfl⟩ := hsurj Q x hx
      exact ⟨(p, 0), rfl, hc0 _⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
    have := congrArg Prod.fst (hc.injective hp')
    have h : q Q' (p'.1, 0) = q Q (p.1, 0) := congrArg Subtype.val this
    exact disjoint_left.1 (hdis Q'.2 Q.2 fun e => hne (Subtype.ext e.symm))
      (h ▸ hmem Q' p'.1 : q Q (p.1, 0) ∈ Q'.1) (hmem Q p.1)
  · rw [hslab] at hy ⊢
    exact (hrest y hy).imp id And.right

/-- The bundle part is closed. -/
theorem isClosed_intervalBundlePart [T2Space X] [ConnectedSpace X] [LocallyConnectedSpace X]
    (hC : IsFibredSubmanifold P C) : IsClosed (intervalBundlePart P C) := by
  have hfin : {K ∈ connectedComponentIn C '' C | IsIntervalBundlePiece P K}.Finite :=
    (finite_components_of_isFibred hC).subset fun K hK => hK.1
  have heq : intervalBundlePart P C =
      ⋃₀ {K ∈ connectedComponentIn C '' C | IsIntervalBundlePiece P K} := by
    ext x
    refine ⟨fun hx => ⟨_, ⟨mem_image_of_mem _ hx.1, hx.2⟩, mem_connectedComponentIn hx.1⟩, ?_⟩
    rintro ⟨_, ⟨⟨y, -, rfl⟩, hb⟩, hxy⟩
    exact ⟨connectedComponentIn_subset C y hxy, connectedComponentIn_eq hxy ▸ hb⟩
  rw [heq, sUnion_eq_biUnion]
  refine hfin.isClosed_biUnion fun K hK => ?_
  obtain ⟨y, -, rfl⟩ := hK.1
  exact isClosed_component hC.1 y

/-- The frontier of the bundle part is in that of the fibred submanifold. -/
theorem frontier_intervalBundlePart_subset [T2Space X] [ConnectedSpace X] [LocallyConnectedSpace X]
    (hC : IsFibredSubmanifold P C) :
    frontier (intervalBundlePart P C) ⊆ frontier C := by
  intro x hx
  have hxB : x ∈ intervalBundlePart P C := (isClosed_intervalBundlePart hC).frontier_subset hx
  refine ⟨subset_closure hxB.1, fun hi => hx.2 ?_⟩
  refine mem_interior.2 ⟨connectedComponentIn (interior C) x, fun y hy => ?_,
    isOpen_interior.connectedComponentIn, mem_connectedComponentIn hi⟩
  have hy' := connectedComponentIn_mono x interior_subset hy
  exact ⟨interior_subset (connectedComponentIn_subset _ x hy),
    connectedComponentIn_eq hy' ▸ hxB.2⟩

section pieces

variable {ι : Type*} {e : ι → (I × I) × ℝ → X}

/-- The open slabs are open. -/
theorem isOpen_slabs (he : ∀ s, IsOpenEmbedding (e s)) : IsOpen (slabs e) :=
  isOpen_iUnion fun s => (he s).isOpenMap _ (isOpen_Ioo.preimage continuous_snd)

omit [TopologicalSpace X] in
/-- A point off the open slabs lies at height at least one in a neighbourhood it is in. -/
theorem one_le_abs_of_notMem_slabs {s : ι} {p : (I × I) × ℝ} (h : e s p ∉ slabs e) :
    1 ≤ |p.2| := by
  by_contra hlt
  exact h (mem_iUnion.2 ⟨s, p, abs_lt.1 (not_le.1 hlt), rfl⟩)

/-- A point at height at least one lies off the open slabs. -/
theorem notMem_slabs (he : ∀ s, IsOpenEmbedding (e s))
    (hd : Pairwise fun s t => Disjoint (range (e s)) (range (e t))) {s : ι} {p : (I × I) × ℝ}
    (hp : 1 ≤ |p.2|) : e s p ∉ slabs e := fun h => by
  obtain ⟨t, q, hq, e'⟩ := mem_iUnion.1 h
  obtain rfl : t = s := by
    by_contra hne
    exact disjoint_left.1 (hd hne) ⟨q, e'⟩ (mem_range_self p)
  rw [(he t).injective e'] at hq
  exact absurd (abs_lt.2 hq) hp.not_gt

variable [T2Space X] [CompactSpace X] [Finite ι]

/-- A piece without sides of slabs is a component of the whole. -/
theorem component_eq_of_avoids_sides (hB : IsClosed B) (he : ∀ s, IsOpenEmbedding (e s))
    {y : X} (hy : y ∈ B \ slabs e)
    (hside : ∀ s p, p.2 = 1 ∨ p.2 = -1 → e s p ∉ connectedComponentIn (B \ slabs e) y) :
    connectedComponentIn (B \ slabs e) y = connectedComponentIn B y := by
  have : CompactSpace ↥(B \ slabs e) :=
    isCompact_iff_compactSpace.1 (hB.sdiff (isOpen_slabs he)).isCompact
  refine Subset.antisymm (connectedComponentIn_mono y sdiff_subset) ?_
  set y' : ↥(B \ slabs e) := ⟨y, hy⟩
  -- the sides are compact
  let S₁ : Set X := ⋃ s, e s '' {p | p.2 = 1 ∨ p.2 = -1}
  have hS₁ : IsCompact S₁ := isCompact_iUnion fun s => by
    refine IsCompact.image ?_ (he s).continuous
    have : {p : (I × I) × ℝ | p.2 = 1 ∨ p.2 = -1} = univ ×ˢ {1, -1} := by
      ext p
      simp
    exact this ▸ isCompact_univ.prod (Set.toFinite _).isCompact
  have hW : Disjoint (connectedComponent y') (Subtype.val ⁻¹' S₁) := by
    rw [disjoint_left]
    intro z hz hzS
    obtain ⟨s, p, hp, e'⟩ := mem_iUnion.1 hzS
    refine hside s p hp ?_
    rw [e', connectedComponentIn_eq_image hy]
    exact mem_image_of_mem _ hz
  -- a clopen neighbourhood of the piece without sides
  obtain ⟨Z, hZ, hyZ, hZS⟩ : ∃ Z : Set ↥(B \ slabs e), IsClopen Z ∧ y' ∈ Z ∧
      Disjoint Z (Subtype.val ⁻¹' S₁) := by
    have hK : IsCompact (Subtype.val ⁻¹' S₁ : Set ↥(B \ slabs e)) :=
      (hS₁.isClosed.preimage continuous_subtype_val).isCompact
    rw [connectedComponent_eq_iInter_isClopen] at hW
    obtain ⟨u, hu⟩ := hK.elim_finite_subfamily_closed
      (fun Z : {Z : Set ↥(B \ slabs e) // IsClopen Z ∧ y' ∈ Z} => Z.1) (fun Z => Z.2.1.1)
      (by rw [inter_comm]; exact disjoint_iff_inter_eq_empty.1 hW)
    exact ⟨⋂ Z ∈ u, Z.1, isClopen_biInter_finset fun Z _ => Z.2.1,
      mem_iInter₂.2 fun Z _ => Z.2.2, disjoint_iff_inter_eq_empty.2 (by rw [inter_comm]; exact hu)⟩
  -- it is open in the whole
  obtain ⟨O, hO, hOZ⟩ := isOpen_induced_iff.1 hZ.2
  let S' : Set X := ⋃ s, e s '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
  have hS' : IsClosed S' := isClosed_iUnion_of_finite fun s => by
    refine (IsCompact.image ?_ (he s).continuous).isClosed
    have : {p : (I × I) × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 := by ext p; simp
    exact this ▸ isCompact_univ.prod isCompact_Icc
  have hslab : slabs e ⊆ S' := iUnion_mono fun s => image_mono fun p hp => Ioo_subset_Icc_self hp
  have hopen : Subtype.val '' Z = B ∩ (O ∩ S'ᶜ) := by
    ext z
    refine ⟨?_, fun ⟨hzB, hzO, hzS⟩ =>
      ⟨⟨z, hzB, fun h => hzS (hslab h)⟩, hOZ.subset hzO, rfl⟩⟩
    rintro ⟨w, hw, rfl⟩
    refine ⟨w.2.1, hOZ.symm.subset hw, fun h => ?_⟩
    obtain ⟨s, p, hp, e'⟩ := mem_iUnion.1 h
    have h1 : 1 ≤ |p.2| := one_le_abs_of_notMem_slabs (e'.symm ▸ w.2.2)
    refine disjoint_left.1 hZS hw (mem_iUnion.2 ⟨s, p, ?_, e'⟩)
    rcases le_abs.1 h1 with h1 | h1
    · exact Or.inl (le_antisymm hp.2 h1)
    · exact Or.inr (le_antisymm (by linarith) hp.1)
  have hclopen : IsClopen (Subtype.val ⁻¹' (Subtype.val '' Z) : Set ↥B) := by
    refine ⟨((hZ.1.isCompact.image continuous_subtype_val).isClosed).preimage
      continuous_subtype_val, ?_⟩
    rw [hopen, preimage_inter, Subtype.coe_preimage_self, univ_inter]
    exact (hO.inter hS'.isOpen_compl).preimage continuous_subtype_val
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hy.1) ?_
  intro z hz
  rw [connectedComponentIn_eq_image hy.1] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨w, -, hw⟩ := hclopen.connectedComponent_subset ⟨y', hyZ, rfl⟩ hz'
  exact hw ▸ w.2

/-- There are finitely many pieces. -/
theorem finite_pieces (hB : IsClosed B) (hBfin : (connectedComponentIn B '' B).Finite)
    (he : ∀ s, IsOpenEmbedding (e s))
    (hd : Pairwise fun s t => Disjoint (range (e s)) (range (e t))) (heB : ∀ s, range (e s) ⊆ B) :
    (connectedComponentIn (B \ slabs e) '' (B \ slabs e)).Finite := by
  have hI : PreconnectedSpace (I × I) := inferInstance
  refine ((finite_range fun a : ι × Bool => connectedComponentIn (B \ slabs e)
    (e a.1 ((0, 0), bif a.2 then 1 else -1))).union hBfin).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  by_cases hside : ∀ s p, p.2 = 1 ∨ p.2 = -1 → e s p ∉ connectedComponentIn (B \ slabs e) y
  · exact Or.inr ⟨y, hy.1, (component_eq_of_avoids_sides hB he hy hside).symm⟩
  push Not at hside
  obtain ⟨s, ⟨p, t⟩, ht, hp⟩ := hside
  obtain ⟨b, rfl⟩ : ∃ b : Bool, t = bif b then 1 else -1 := by
    rcases ht with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  refine Or.inl ⟨(s, b), ?_⟩
  have hsub : range (fun q => e s (q, bif b then (1 : ℝ) else -1)) ⊆ B \ slabs e :=
    range_subset_iff.2 fun q => ⟨heB s (mem_range_self _),
      notMem_slabs he hd (by cases b <;> simp)⟩
  rw [connectedComponentIn_eq hp]
  exact (connectedComponentIn_eq <| (isPreconnected_range
    ((he s).continuous.comp (by fun_prop))).subset_connectedComponentIn
      (mem_range_self p) hsub (mem_range_self _)).symm

omit [T2Space X] [CompactSpace X] in
/-- When there are finitely many closed pieces, each is open among them. -/
theorem exists_isOpen_piece {Y : Set X} (hY : IsClosed Y)
    (hfin : (connectedComponentIn Y '' Y).Finite) (y : X) :
    ∃ O, IsOpen O ∧ connectedComponentIn Y y = Y ∩ O := by
  refine ⟨(⋃ K ∈ {K ∈ connectedComponentIn Y '' Y | K ≠ connectedComponentIn Y y}, K)ᶜ,
    ((hfin.subset fun K hK => hK.1).isClosed_biUnion fun K hK => ?_).isOpen_compl, ?_⟩
  · obtain ⟨⟨z, -, rfl⟩, -⟩ := hK
    exact isClosed_component hY z
  ext x
  simp only [mem_inter_iff, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
  refine ⟨fun hx => ⟨connectedComponentIn_subset Y y hx, fun K hK hxK => hK.2 ?_⟩, fun hx => ?_⟩
  · obtain ⟨z, -, rfl⟩ := hK.1
    exact (connectedComponentIn_eq hxK).trans (connectedComponentIn_eq hx).symm
  · by_contra h
    exact hx.2 _ ⟨mem_image_of_mem _ hx.1, fun e => h (e ▸ mem_connectedComponentIn hx.1)⟩
      (mem_connectedComponentIn hx.1)

end pieces

end SkeinStructure.Guts

end
