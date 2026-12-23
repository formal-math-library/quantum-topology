/-
Among enough disjoint spheres some complementary component closes up to a punctured ball.
-/
import Canon.Bridge.Proofs.KneserMilnor.PuncturedBall
import Canon.Bridge.Proofs.KneserMilnor.SphereBound

/-!
# A punctured ball among the complementary components

Disjoint collared spheres cut a compact manifold into pieces.  The spheres with both ends in one
piece are bounded by the components and the classes of transports: cut along these alone, the
pieces are one to a component.  So when the spheres outnumber the non-planar parts, the components
and twice the classes, some planar piece has no sphere twice on its boundary.  Moving its boundary
spheres to the middles of the collars makes it the closure of a complementary component, and
Brown's theorem gives it the shape of a ball with round holes.

* `KneserMilnor.exists_bound_roundHoles`: the punctured ball among enough smooth spheres.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 : Set E3 := sphere 0 1

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [LocallyPathConnectedSpace X] {ι : Type*} [Fintype ι] {B : ι → S2 × ℝ → X}
  (hB : ∀ i, IsOpenEmbedding (B i))
  (hd : Pairwise fun i j => Disjoint (range (B i)) (range (B j)))

include hB hd in
/-- A piece all whose spheres have both ends there fills a component with its collars. -/
private theorem isClopen_piece_union_collars {P : Set X} (hP : P ∈ cutPieces B)
    (hself : ∀ i, endPiece B (i, true) = endPiece B (i, false)) :
    IsClopen (P ∪ ⋃ i ∈ {i | endPiece B (i, true) = P}, range (B i)) := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  set K := P ∪ ⋃ i ∈ {i | endPiece B (i, true) = P}, range (B i)
  have hend : ∀ i b, endPiece B (i, true) = P → endPiece B (i, b) = P := fun i b h => by
    cases b
    · rw [← hself i, h]
    · exact h
  refine ⟨?_, ?_⟩
  · have : K = P ∪ ⋃ i ∈ {i | endPiece B (i, true) = P}, B i '' (univ ×ˢ Icc (-1) 1) := by
      refine Subset.antisymm (union_subset subset_union_left (iUnion₂_subset fun i hi => ?_))
        (union_subset_union_right _ (iUnion₂_mono fun i _ => image_subset_range _ _))
      rintro _ ⟨p, rfl⟩
      rcases le_total |p.2| 1 with h | h
      · exact Or.inr (mem_biUnion hi ⟨p, ⟨mem_univ _, abs_le.1 h⟩, rfl⟩)
      · rcases le_abs.1 h with h | h
        · exact Or.inl (hend i true hi ▸ collar_mem_endPiece hB hd (by simpa [lev] using h))
        · exact Or.inl (hend i false hi ▸ collar_mem_endPiece hB hd (by simpa [lev] using h))
    rw [this]
    exact (isCompact_piece hB hP).isClosed.union (isClosed_iUnion_of_finite fun i =>
      isClosed_iUnion_of_finite fun _ =>
        ((isCompact_univ.prod isCompact_Icc).image (hB i).continuous).isClosed)
  · have : K = (P \ ⋃ e ∈ {e | endPiece B e = P}, B e.1 '' (univ ×ˢ {lev e.2})) ∪
        ⋃ i ∈ {i | endPiece B (i, true) = P}, range (B i) := by
      refine Subset.antisymm (union_subset (fun x hx => ?_) subset_union_right)
        (union_subset_union_left _ sdiff_subset)
      by_cases hlev : x ∈ ⋃ e ∈ {e | endPiece B e = P}, B e.1 '' (univ ×ˢ {lev e.2})
      · obtain ⟨⟨i, b⟩, hee, p, -, rfl⟩ := mem_iUnion₂.1 hlev
        refine Or.inr (mem_biUnion (x := i) ?_ (mem_range_self _))
        cases b
        · exact (hself i).trans hee
        · exact hee
      · exact Or.inl ⟨hx, hlev⟩
    rw [this]
    exact (isOpen_piece_diff hB hd hP).union (isOpen_biUnion fun i _ => (hB i).isOpen_range)

include hB hd in
/-- The spheres with both ends in one piece are bounded by the components and the transports. -/
private theorem card_self_le {κ : Type*} [Finite κ]
    (T : PathTransport X (Multiplicative (ZMod 2)) → κ)
    (hT : ∀ τ τ', T τ = T τ' → ∃ h, τ' = τ.gauge h) :
    Nat.card {i // endPiece B (i, true) = endPiece B (i, false)} ≤
      Nat.card (ConnectedComponents X) + Nat.card κ := by
  classical
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have : SimplyConnectedSpace S2 := simplyConnectedSpace_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
  have : Finite (ConnectedComponents X) := finite_of_compact_of_discrete
  let B₀ : {i // endPiece B (i, true) = endPiece B (i, false)} → S2 × ℝ → X := fun i => B i
  have hB₀ : ∀ i, IsOpenEmbedding (B₀ i) := fun i => hB i
  have hd₀ : Pairwise fun i j => Disjoint (range (B₀ i)) (range (B₀ j)) := fun i j hij =>
    hd (Subtype.coe_injective.ne hij)
  have hsub : cutComplement B ⊆ cutComplement B₀ := fun x hx i => hx i
  have hself : ∀ i, endPiece B₀ (i, true) = endPiece B₀ (i, false) := fun i => by
    refine connectedComponentIn_eq (connectedComponentIn_mono _ hsub ?_)
    show B i.1 (pole, lev false) ∈ endPiece B (i.1, true)
    rw [i.2]
    exact collar_mem_endPiece hB hd (b := false) (p := (pole, lev false)) (by simp [lev])
  -- each component contains one piece of the subfamily
  have hinj : Injective fun P : cutPieces B₀ => ConnectedComponents.mk P.2.choose := by
    intro P Q h
    obtain ⟨hPy, hPe⟩ := P.2.choose_spec
    obtain ⟨hQy, hQe⟩ := Q.2.choose_spec
    have hmem : Q.2.choose ∈ connectedComponent P.2.choose :=
      ConnectedComponents.coe_eq_coe.1 h ▸ mem_connectedComponent
    have hK := (isClopen_piece_union_collars hB₀ hd₀ P.2 hself).connectedComponent_subset
      (Or.inl (hPe.symm.subset (mem_connectedComponentIn hPy))) hmem
    refine Subtype.ext ?_
    rcases hK with hK | hK
    · exact (piece_eq P.2 hK).symm.trans hQe.symm
    · obtain ⟨i, hi, p, hp⟩ := mem_iUnion₂.1 hK
      obtain ⟨b, -, hb⟩ := exists_end_of_mem hB₀ hd₀ Q.2
        (hp.symm ▸ hQe.symm.subset (mem_connectedComponentIn hQy) : B₀ i p ∈ (Q : Set X))
      refine (Eq.trans ?_ hb)
      cases b
      · exact hi.symm.trans (hself i)
      · exact hi.symm
  have hcount := card_add_ncard_le hB₀ hd₀ T hT
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_coe_set_eq] at hle
  rw [Nat.card_eq_fintype_card]
  omega

include hB hd in
/-- A planar piece with no sphere twice on its boundary closes up a complementary component of
the middle spheres, and is a ball with round holes. -/
private theorem exists_roundHoles_of_piece {P : Set X} (hP : P ∈ cutPieces B) (hPl : IsPlanar P)
    (hno : ∀ i, endPiece B (i, true) = P → endPiece B (i, false) ≠ P) :
    ∃ x ∈ (⋃ i, range fun v => B i (v, 0))ᶜ, ∃ (n : ℕ) (a : Fin n → E3) (r : Fin n → ℝ),
      (∀ j, 0 < r j) ∧ (∀ j, closedBall (a j) (r j) ⊆ ball 0 1) ∧
      Pairwise (fun j j' => Disjoint (closedBall (a j) (r j)) (closedBall (a j') (r j'))) ∧
      Nonempty (closure (connectedComponentIn (⋃ i, range fun v => B i (v, 0))ᶜ x) ≃ₜ
        (closedBall (0 : E3) 1 \ ⋃ j, ball (a j) (r j) : Set E3)) := by
  classical
  let s : ι → Bool := fun i => decide (endPiece B (i, true) = P)
  obtain ⟨Φ, hΦ⟩ := exists_levels hB hd s
  -- the one level of each sphere of the piece
  have hs : ∀ {e : ι × Bool}, endPiece B e = P → e.2 = s e.1 := by
    rintro ⟨i, (_ | _)⟩ he
    · exact (decide_eq_false fun h => hno i h he).symm
    · exact (decide_eq_true he).symm
  let c : {e : ι × Bool // endPiece B e = P} → S2 × Ioo (-1 : ℝ) 1 → X := fun e => endCollar B e
  have hc : ∀ e, IsOpenEmbedding (c e) := fun e => isOpenEmbedding_endCollar hB _
  have hcd : Pairwise fun e e' => Disjoint (range (c e)) (range (c e')) := by
    intro e e' hne
    have h1 : e.1.1 ≠ e'.1.1 := fun h =>
      hne (Subtype.ext (Prod.ext h ((hs e.2).trans (h ▸ (hs e'.2).symm))))
    refine (hd h1).mono ?_ ?_ <;> exact range_subset_iff.2 fun p => mem_range_self (_, _)
  have hside : ∀ e v (t : Ioo (-1 : ℝ) 1), c e (v, t) ∈ P ↔ (t : ℝ) ≤ 0 := fun e v t =>
    endCollar_mem_iff hB hd hP e.2 v t
  have hPK := isCompact_piece hB hP
  obtain ⟨hPc, hPne⟩ : IsPreconnected P ∧ P.Nonempty := by
    obtain ⟨y, hy, rfl⟩ := hP
    exact ⟨isPreconnected_connectedComponentIn, _, mem_connectedComponentIn hy⟩
  set L := ⋃ e, middle (c e) with hL
  have hopen : IsOpen (P \ L) := by
    have : L = ⋃ e ∈ {e | endPiece B e = P}, B e.1 '' (univ ×ˢ {lev e.2}) := by
      rw [biUnion_eq_iUnion, hL]
      exact iUnion_congr fun e => middle_endCollar _
    rw [this]
    exact isOpen_piece_diff hB hd hP
  obtain ⟨n, a, r, hr, hball, hdisj, ⟨φ⟩⟩ :=
    exists_homeomorph_roundHoles hc hcd hPne hPK hPc hPl hside hopen
  -- the levels chosen meet the piece in its boundary spheres
  set L' := ⋃ i, B i '' (univ ×ˢ {lev (s i)}) with hL'
  have hLL' : P \ L' = P \ L := by
    refine Subset.antisymm (sdiff_subset_sdiff_right ?_) fun x hx => ⟨hx.1, fun h => hx.2 ?_⟩
    · refine iUnion_subset fun e => ?_
      rw [middle_endCollar, hs e.2]
      exact subset_iUnion (fun i => B i '' (univ ×ˢ {lev (s i)})) e.1.1
    · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 h
      obtain ⟨b, hb, he⟩ := exists_end_of_mem hB hd hP hx.1
      obtain rfl : b = s i := hs (e := (i, b)) he
      refine mem_iUnion.2 ⟨⟨(i, s i), he⟩, ?_⟩
      rw [middle_endCollar]
      exact ⟨p, ⟨mem_univ _, hp⟩, rfl⟩
  have hPL : IsPreconnected (P \ L) := isPreconnected_diff_middles hc hcd hPc hside
  have hcl : P ⊆ closure (P \ L) := subset_closure_diff_middles hc hcd hside
  obtain ⟨y, hy⟩ := closure_nonempty_iff.1 (hPne.mono hcl)
  have hcomp : connectedComponentIn L'ᶜ y = P \ L := by
    have hy' : y ∈ L'ᶜ := (hLL'.superset hy).2
    refine Subset.antisymm ?_ (hPL.subset_connectedComponentIn hy ?_)
    · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen
        hPK.isClosed.isOpen_compl (disjoint_compl_right.mono_left sdiff_subset) ?_
        ⟨y, mem_connectedComponentIn hy', hy⟩
      intro z hz
      by_cases hzP : z ∈ P
      · exact Or.inl (hLL'.subset ⟨hzP, connectedComponentIn_subset _ _ hz⟩)
      · exact Or.inr hzP
    · exact fun z hz => (hLL'.superset hz).2
  have hcompl : (⋃ i, range fun v => B i (v, 0))ᶜ = Φ '' L'ᶜ := by
    rw [image_compl_eq Φ.bijective, hL', image_iUnion]
    exact congrArg compl (iUnion_congr fun i => (hΦ i).symm)
  have hy' : y ∈ L'ᶜ := (hLL'.superset hy).2
  refine ⟨Φ y, hcompl ▸ mem_image_of_mem Φ hy', n, a, r, hr, hball, hdisj, ⟨?_⟩⟩
  have hclo : closure (connectedComponentIn (⋃ i, range fun v => B i (v, 0))ᶜ (Φ y)) = Φ '' P := by
    rw [hcompl, ← Φ.image_connectedComponentIn hy', hcomp, ← Φ.image_closure]
    exact congrArg _ ((closure_minimal sdiff_subset hPK.isClosed).antisymm hcl)
  exact ((Homeomorph.setCongr hclo).trans (Φ.image P).symm).trans φ

omit [Fintype ι] in
/-- When collared spheres outnumber the non-planar parts, the components and twice the classes of
transports, some planar piece has no sphere twice on its boundary. -/
private theorem exists_planar_piece {k : ℕ} {B : Fin (k + 1) → S2 × ℝ → X}
    (hB : ∀ i, IsOpenEmbedding (B i))
    (hd : Pairwise fun i j => Disjoint (range (B i)) (range (B j))) {b : ℕ}
    (hb : ∀ n, HasNonplanarParts X n → n ≤ b) {κ : Type*} [Finite κ]
    (T : PathTransport X (Multiplicative (ZMod 2)) → κ)
    (hT : ∀ τ τ', T τ = T τ' → ∃ h, τ' = τ.gauge h)
    (hk : b + Nat.card (ConnectedComponents X) + 2 * Nat.card κ < k + 1) :
    ∃ P ∈ cutPieces B, IsPlanar P ∧
      ∀ i, endPiece B (i, true) = P → endPiece B (i, false) ≠ P := by
  classical
  by_contra! hno
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have : SimplyConnectedSpace S2 := simplyConnectedSpace_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
  have hfin := finite_cutPieces hB hd
  set V : Finset (Set X) := hfin.toFinset with hV
  have hmem : ∀ {P}, P ∈ V ↔ P ∈ cutPieces B := hfin.mem_toFinset
  set N := V.filter fun P => ¬IsPlanar P
  have hN : N.card ≤ b := by
    refine hb _ ⟨k, ⟨B, hB, fun i j hij => (hd hij).mono (image_subset_range _ _)
      (image_subset_range _ _)⟩, fun l => (N.equivFin.symm l : Set X),
      Subtype.val_injective.comp N.equivFin.symm.injective, fun l => ?_⟩
    obtain ⟨hlV, hlp⟩ := Finset.mem_filter.1 (N.equivFin.symm l).2
    obtain ⟨y, hy, e⟩ := hmem.1 hlV
    rw [← SphereFamily.cutComplement_chart]
    exact ⟨hlp, y, hy, e⟩
  have hR : (V.filter fun P => IsPlanar P).card ≤
      Nat.card {i // endPiece B (i, true) = endPiece B (i, false)} := by
    have h : ∀ P : V.filter (fun P => IsPlanar P), ∃ i,
        endPiece B (i, true) = P.1 ∧ endPiece B (i, false) = P.1 := fun P =>
      hno P.1 (hmem.1 (Finset.mem_filter.1 P.2).1) (Finset.mem_filter.1 P.2).2
    choose ix hix using h
    have hinj : Injective fun P =>
        (⟨ix P, (hix P).1.trans (hix P).2.symm⟩ :
          {i // endPiece B (i, true) = endPiece B (i, false)}) := fun P Q he =>
      Subtype.ext ((hix P).1.symm.trans
        ((congrArg (fun i => endPiece B (i.1, true)) he).trans (hix Q).1))
    have h := Nat.card_le_card_of_injective _ hinj
    rwa [Nat.card_eq_finsetCard] at h
  have hself := card_self_le hB hd T hT
  have hcount := card_add_ncard_le hB hd T hT
  rw [Fintype.card_fin, ncard_eq_toFinset_card _ hfin, ← hV] at hcount
  have : (V.filter fun P => IsPlanar P).card + N.card = V.card :=
    V.card_filter_add_card_filter_not _
  omega

/-- **A punctured ball among enough spheres.**  In a compact smooth manifold with boundedly many
non-planar parts, beyond some number of disjoint smooth spheres one of the components of their
complement has for closure a closed ball less finitely many open round balls. -/
theorem exists_bound_roundHoles (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    (hM : ∃ b, ∀ n, HasNonplanarParts M n → n ≤ b) :
    ∃ c : ℕ, ∀ (m : ℕ) (f : Fin m → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M),
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (f i)) →
      (∀ i x, (𝓡∂ 3).IsInteriorPoint (f i x)) →
      Pairwise (fun i j => Disjoint (range (f i)) (range (f j))) → c < m →
      ∃ x ∈ (⋃ i, range (f i))ᶜ, ∃ (n : ℕ) (a : Fin n → EuclideanSpace ℝ (Fin 3))
          (r : Fin n → ℝ),
        (∀ j, 0 < r j) ∧ (∀ j, closedBall (a j) (r j) ⊆ ball 0 1) ∧
        Pairwise (fun j j' => Disjoint (closedBall (a j) (r j)) (closedBall (a j') (r j'))) ∧
        Nonempty (closure (connectedComponentIn (⋃ i, range (f i))ᶜ x) ≃ₜ
          (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ ⋃ j, ball (a j) (r j) :
            Set (EuclideanSpace ℝ (Fin 3)))) := by
  classical
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  obtain ⟨b, hb⟩ := hM
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  obtain ⟨κ, _, T, hT⟩ := exists_gaugeInvariant
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M)
    (Multiplicative (ZMod 2))
  refine ⟨b + Nat.card (ConnectedComponents M) + 2 * Nat.card κ,
    fun m f hf hint hdis hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨B, hB, hd, hB0⟩ := exists_disjoint_collars hf hint hdis
  obtain ⟨P, hP, hPl, hno⟩ := exists_planar_piece hB hd hb T hT hm
  have hU : (⋃ i, range fun v => B i (v, 0)) = ⋃ i, range (f i) :=
    iUnion_congr fun i => congrArg range (funext (hB0 i))
  rw [← hU]
  exact exists_roundHoles_of_piece hB hd hP hPl hno

end KneserMilnor

end
