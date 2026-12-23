/-
Tubes between the components of a surface in the cylinder.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubePieces
import Canon.Lemmas.BarNatan.Underlying.Functor
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.NeckPieces

/-!
# Tubes between the components of a surface

A tube between two components of a surface in the cylinder joins them, or adds a handle to the
component if they are the same.  This is said with the components and their Euler characteristics
alone.  The abstract cobordism that underlies the surface changes by a tube between two of its
pieces.

## Main definitions and results

* `BarNatan.Underlying.HasPieces`: the pieces of an abstract surface are the components of a set.
* `BarNatan.Underlying.IsTube`: a surface with a tube between two components.
* `BarNatan.Underlying.IsTube.isUnderlying`: the abstract cobordism that underlies it.
* `BarNatan.Underlying.IsTube.isUnderlying_attach`: the same for the components at two ports.
* `BarNatan.Underlying.exists_isTube_of_neck`: a neck in a window is such a tube.
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism ComparisonTheorems.WehrliEmbedded FurtherNotions.AnnularCobordism

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C W B : Set (ℂ × ℝ)}
  (hb : StrictMono fun i => (b i).arg) (hS : IsSmoothing (range b) S)
  (hS' : IsSmoothing (range b) S')

/-- The pieces `P` of an abstract surface, named by the components of the surface `C`, are these
components: the piece through a port is the component there, its genus is given by its Euler
characteristic, and there are no dots. -/
structure HasPieces (C : Set (ℂ × ℝ))
    (P : Pieces (smoothing hb hS) (smoothing hb hS') (pieces C)) : Prop where
  piece_eq : ∀ x, (P.piece x : Set (ℂ × ℝ)) = component C (edge hb hS hS' x)
  euler_eq : ∀ K : pieces C,
    eulerCharacteristic K = 2 - 2 * P.genus K - (pieces (border K)).ncard
  dots_eq : ∀ K, P.dots K = 0

variable {hb hS hS'}

/-- **The components of a surface** are the pieces of an abstract one. -/
theorem exists_hasPieces (hC : IsCobordism (range b) S' S C) :
    ∃ P, HasPieces hb hS hS' C P := by
  have := locallyConnectedSpace_of_isCobordism hC
  have hg : ∀ K : pieces C, ∃ g : ℕ,
      eulerCharacteristic K = 2 - 2 * g - (pieces (border K)).ncard := fun ⟨K, hK⟩ => by
    have hKC := subset_of_mem_pieces hK
    obtain ⟨x, hx, h⟩ := id hK
    exact exists_genus (isNeatSurface_of_isClosed_sdiff hC.2.2.2.2.1 hKC
        (isClosed_sdiff_of_mem_pieces hC.2.2.1.isClosed hK))
      (hC.2.2.1.of_isClosed_subset (isClosed_of_mem_pieces hC.2.2.1.isClosed hK) hKC)
      (h ▸ isConnected_connectedComponentIn_iff.2 hx) (hKC.trans hC.2.2.2.1)
  choose g hg using hg
  have hmem := fun x => component_edge_mem_pieces hb hS (hS' := hS') hC x
  obtain ⟨X, hX⟩ := exists_isUnderlying hb hS hS' hC
  exact ⟨{
    piece := fun x => ⟨_, hmem x⟩
    piece_pair := fun i => Subtype.ext ((hX.rel_iff _ _).1 (X.rel_pair i))
    piece_pair' := fun i => Subtype.ext ((hX.rel_iff _ _).1 (X.rel_pair' i))
    genus := g
    dots := 0 }, fun _ => rfl, hg, fun _ => rfl⟩

/-- **The abstract surface made of the components** underlies the surface. -/
theorem HasPieces.isUnderlying [Fintype (pieces C)]
    {P : Pieces (smoothing hb hS) (smoothing hb hS') (pieces C)} (h : HasPieces hb hS hS' C P)
    (hC : IsCobordism (range b) S' S C) :
    IsUnderlying hb hS hS' C P.record.toCobordism := by
  classical
  refine ⟨fun x y => ?_, fun x => ?_, fun g => ?_⟩
  · rw [← h.piece_eq, ← h.piece_eq]
    exact Subtype.ext_iff
  · rw [← h.piece_eq, h.euler_eq, h.piece_eq, ncard_pieces_border hC x fun y => ?_]
    · rfl
    · rw [Cobordism.mem_cls, ← h.piece_eq, ← h.piece_eq]
      exact Subtype.ext_iff
  · have hrange : ∀ K, K ∉ range P.piece ↔ (K : Set (ℂ × ℝ)) ∈ closedPieces C := fun K => by
      constructor
      · intro hK
        refine (exists_eq_component_edge_or hb hS hC K.2).resolve_left fun ⟨x, hx⟩ => hK ⟨x, ?_⟩
        exact Subtype.ext ((h.piece_eq x).trans hx.symm)
      · rintro hK ⟨x, rfl⟩
        exact component_edge_notMem_closedPieces hb hS hC x (h.piece_eq x ▸ hK)
    have hset : {K ∈ closedPieces C | eulerCharacteristic K = 2 - 2 * (g : ℤ)} = Subtype.val ''
        (((Finset.univ.filter fun K => K ∉ range P.piece).filter fun K => g = P.genus K :
          Finset (pieces C)) : Set (pieces C)) := by
      ext K
      simp only [mem_ofPred_eq, mem_image, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ,
        true_and, hrange]
      constructor
      · rintro ⟨hK, hχ⟩
        refine ⟨⟨K, hK.1⟩, ⟨hK, ?_⟩, rfl⟩
        have h0 : pieces (border K) = ∅ := by
          rw [border, sdiff_eq_empty.2 hK.2, pieces, image_empty]
        have h1 := h.euler_eq ⟨K, hK.1⟩
        rw [h0, ncard_empty, hχ] at h1
        omega
      · rintro ⟨K, ⟨hK, rfl⟩, rfl⟩
        have h0 : pieces (border (K : Set (ℂ × ℝ))) = ∅ := by
          rw [border, sdiff_eq_empty.2 hK.2, pieces, image_empty]
        exact ⟨hK, by rw [h.euler_eq, h0, ncard_empty, Nat.cast_zero, sub_zero]⟩
    rw [Pieces.closed_toCobordism_record, Multiset.count_sum', hset,
      ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset, Finset.card_filter]
    simp only [Multiset.count_singleton]

/-- The surface `C` is the surface `W` with a tube: two components `L₀` and `L₁` of `W`, which may
be the same, become one component `K` of `C`, the others stay, and so does the boundary. -/
structure IsTube (C W K L₀ L₁ : Set (ℂ × ℝ)) : Prop where
  mem : K ∈ pieces C
  mem_left : L₀ ∈ pieces W
  mem_right : L₁ ∈ pieces W
  pieces_eq : pieces C \ {K} = pieces W \ {L₀, L₁}
  border_eq : border K = border L₀ ∪ border L₁
  euler_eq : eulerCharacteristic K + 2 =
    if L₀ = L₁ then eulerCharacteristic L₀ else eulerCharacteristic L₀ + eulerCharacteristic L₁

/-- The boundary circles of a component with a tube. -/
theorem IsTube.ncard_pieces_border_eq {K L₀ L₁ : Set (ℂ × ℝ)} (h : IsTube C W K L₀ L₁)
    (hb : StrictMono fun i => (b i).arg) (hW : IsCobordism (range b) S' S W) :
    (pieces (border K)).ncard =
      if L₀ = L₁ then (pieces (border L₀)).ncard else
        (pieces (border L₀)).ncard + (pieces (border L₁)).ncard := by
  rw [h.border_eq]
  split_ifs with e
  · rw [← e, union_self]
  have hfin : ∀ {L}, L ∈ pieces W → (pieces (border L)).Finite := fun {L} hL => by
    have h1 : border L = L ∩ border W := by
      rw [border, border, ← inter_sdiff_assoc, inter_eq_left.2 (subset_of_mem_pieces hL)]
    have h2 := (isCellUnion_border (hb := hb) (hS := hW.2.1) (hS' := hW.1) hW).pieces_eq
    rw [h1, pieces_inter_of_mem_pieces (B := border W) sdiff_subset hL, h2, pieces, image_empty,
      union_empty]
    exact (finite_range _).subset (sep_subset _ _)
  have hclosed : ∀ {L}, L ∈ pieces W → IsClosed (border L) := fun hL =>
    (isClosed_of_mem_pieces hW.2.2.1.isClosed hL).sdiff (isOpen_ball.prod isOpen_Ioo)
  have hd : Disjoint (border L₀) (border L₁) :=
    (disjoint_of_mem_pieces h.mem_left h.mem_right e).mono sdiff_subset sdiff_subset
  rw [pieces_union (hclosed h.mem_left) (hclosed h.mem_right) hd, ncard_union_eq
    (disjoint_pieces hd) (hfin h.mem_left) (hfin h.mem_right)]

/-- **A tube between two components of a surface** is a tube between two pieces of the underlying
cobordism. -/
theorem IsTube.isUnderlying {K L₀ L₁ : Set (ℂ × ℝ)} (h : IsTube C W K L₀ L₁)
    (hC : IsCobordism (range b) S' S C) (hW : IsCobordism (range b) S' S W) [Fintype (pieces W)]
    {P : Pieces (smoothing hb hS) (smoothing hb hS') (pieces W)} (hP : HasPieces hb hS hS' W P) :
    IsUnderlying hb hS hS' C (P.join ⟨L₀, h.mem_left⟩ ⟨L₁, h.mem_right⟩) := by
  classical
  have := locallyConnectedSpace_of_isCobordism hC
  have := (finite_pieces hC.2.2.1).fintype
  obtain ⟨Q, hQ⟩ := exists_hasPieces (hb := hb) (hS := hS) (hS' := hS') hC
  -- the component of `C` that a component of `W` becomes
  have hmem : ∀ L : pieces W, ¬ ((L : Set (ℂ × ℝ)) = L₀ ∨ (L : Set (ℂ × ℝ)) = L₁) →
      (L : Set (ℂ × ℝ)) ∈ pieces C \ {K} := fun L hL => h.pieces_eq.ge ⟨L.2, hL⟩
  let q : pieces W → pieces C := fun L =>
    if hL : (L : Set (ℂ × ℝ)) = L₀ ∨ (L : Set (ℂ × ℝ)) = L₁ then ⟨K, h.mem⟩ else ⟨L, (hmem L hL).1⟩
  have hq₁ : ∀ L : pieces W, ((L : Set (ℂ × ℝ)) = L₀ ∨ (L : Set (ℂ × ℝ)) = L₁) →
      (q L : Set (ℂ × ℝ)) = K := fun L hL => congrArg Subtype.val (dif_pos hL)
  have hq₂ : ∀ L : pieces W, ¬ ((L : Set (ℂ × ℝ)) = L₀ ∨ (L : Set (ℂ × ℝ)) = L₁) →
      (q L : Set (ℂ × ℝ)) = L := fun L hL => congrArg Subtype.val (dif_neg hL)
  have hab : ∀ L L', q L = q L' ↔ L = L' ∨ (L = ⟨L₀, h.mem_left⟩ ∨ L = ⟨L₁, h.mem_right⟩) ∧
      (L' = ⟨L₀, h.mem_left⟩ ∨ L' = ⟨L₁, h.mem_right⟩) := fun L L' => by
    simp only [Subtype.ext_iff]
    by_cases hL : (L : Set (ℂ × ℝ)) = L₀ ∨ (L : Set (ℂ × ℝ)) = L₁ <;>
      by_cases hL' : (L' : Set (ℂ × ℝ)) = L₀ ∨ (L' : Set (ℂ × ℝ)) = L₁
    · simp only [hq₁ _ hL, hq₁ _ hL', hL, hL', and_self, or_true]
    · rw [hq₁ _ hL, hq₂ _ hL']
      simp only [hL', and_false, or_false]
      exact iff_of_false (fun e => (hmem L' hL').2 e.symm) fun e => hL' (e ▸ hL)
    · rw [hq₂ _ hL, hq₁ _ hL']
      simp only [hL, false_and, or_false]
      exact iff_of_false (hmem L hL).2 fun e => hL (e ▸ hL')
    · simp only [hq₂ _ hL, hq₂ _ hL', hL, false_and, or_false]
  have hq : Surjective q := fun M => by
    by_cases hM : (M : Set (ℂ × ℝ)) = K
    · exact ⟨⟨L₀, h.mem_left⟩, Subtype.ext ((hq₁ _ (Or.inl rfl)).trans hM.symm)⟩
    · have hM' := h.pieces_eq.le ⟨M.2, hM⟩
      exact ⟨⟨M, hM'.1⟩, Subtype.ext (hq₂ _ hM'.2)⟩
  have hpiece : ∀ x, Q.piece x = q (P.piece x) := fun x => Subtype.ext (by
    rw [hQ.piece_eq, eq_comm]
    obtain ⟨p, hp⟩ := (isConnected_edge hb hS hS' x).nonempty
    have hx := edge_subset hb hS hW x
    refine eq_component (isConnected_edge hb hS hS' x) (edge_subset hb hS hC x) (q _).2 hp ?_
    have hpL : p ∈ (P.piece x : Set (ℂ × ℝ)) := hP.piece_eq x ▸ subset_component hx hp
    by_cases hL : (P.piece x : Set (ℂ × ℝ)) = L₀ ∨ (P.piece x : Set (ℂ × ℝ)) = L₁
    · have hpb : p ∉ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := (isCellUnion_border hW).cell_subset x
        (edge_subset_rim hb hS hS' x hp) |>.2
      rw [hq₁ _ hL]
      exact (h.border_eq.ge (hL.imp (fun e => ⟨e.subset hpL, hpb⟩) fun e => ⟨e.subset hpL, hpb⟩)).1
    · rwa [hq₂ _ hL])
  have hχK : eulerCharacteristic K = 2 - 2 * Q.genus ⟨K, h.mem⟩ - (pieces (border K)).ncard :=
    hQ.euler_eq ⟨K, h.mem⟩
  have hχ₀ : eulerCharacteristic L₀ = 2 - 2 * P.genus ⟨L₀, h.mem_left⟩ -
    (pieces (border L₀)).ncard := hP.euler_eq ⟨L₀, h.mem_left⟩
  have hχ₁ : eulerCharacteristic L₁ = 2 - 2 * P.genus ⟨L₁, h.mem_right⟩ -
    (pieces (border L₁)).ncard := hP.euler_eq ⟨L₁, h.mem_right⟩
  have hχ := h.euler_eq
  have hβ := h.ncard_pieces_border_eq hb hW
  have hK : q ⟨L₀, h.mem_left⟩ = ⟨K, h.mem⟩ := Subtype.ext (hq₁ _ (Or.inl rfl))
  have hgenus : ∀ L, L ≠ ⟨L₀, h.mem_left⟩ → L ≠ ⟨L₁, h.mem_right⟩ → Q.genus (q L) = P.genus L := by
    intro L h0 h1
    have hL : ¬ ((L : Set (ℂ × ℝ)) = L₀ ∨ (L : Set (ℂ × ℝ)) = L₁) := fun hL =>
      hL.elim (fun e => h0 (Subtype.ext e)) fun e => h1 (Subtype.ext e)
    have h2 := hQ.euler_eq (q L)
    rw [hq₂ L hL, hP.euler_eq L] at h2
    omega
  have heq : (⟨L₀, h.mem_left⟩ : pieces W) = ⟨L₁, h.mem_right⟩ →
      Q.genus (q ⟨L₀, h.mem_left⟩) = P.genus ⟨L₀, h.mem_left⟩ + 1 := fun e => by
    have e' : L₀ = L₁ := congrArg Subtype.val e
    rw [if_pos e'] at hχ hβ
    rw [hK]
    omega
  have hne : (⟨L₀, h.mem_left⟩ : pieces W) ≠ ⟨L₁, h.mem_right⟩ →
      Q.genus (q ⟨L₀, h.mem_left⟩) = P.genus ⟨L₀, h.mem_left⟩ + P.genus ⟨L₁, h.mem_right⟩ :=
    fun e => by
    have e' : L₀ ≠ L₁ := fun h' => e (Subtype.ext h')
    rw [if_neg e'] at hχ hβ
    rw [hK]
    omega
  rw [← Pieces.toCobordism_neckOff_record, Pieces.neckOff_record_puncture P Q hq hab hpiece hgenus
    (fun L _ _ => (hQ.dots_eq _).trans (hP.dots_eq L).symm)
    (fun e => ⟨heq e, (hQ.dots_eq _).trans (hP.dots_eq _).symm⟩)
    fun e => ⟨hne e, by rw [hQ.dots_eq, hP.dots_eq, hP.dots_eq]⟩]
  exact hQ.isUnderlying hC

/-- **A tube between the components at two ports.** -/
theorem IsTube.isUnderlying_attach {K : Set (ℂ × ℝ)}
    {x y : Port (smoothing hb hS) (smoothing hb hS')}
    (h : IsTube C W K (component W (edge hb hS hS' x)) (component W (edge hb hS hS' y)))
    (hC : IsCobordism (range b) S' S C) (hW : IsCobordism (range b) S' S W)
    {X : Cobordism (smoothing hb hS) (smoothing hb hS')} (hX : IsUnderlying hb hS hS' W X) :
    IsUnderlying hb hS hS' C (X.attach x y) := by
  have := locallyConnectedSpace_of_isCobordism hW
  have := (finite_pieces hW.2.2.1).fintype
  obtain ⟨P, hP⟩ := exists_hasPieces (hb := hb) (hS := hS) (hS' := hS') hW
  have h1 := h.isUnderlying hC hW hP
  rwa [show (⟨_, h.mem_left⟩ : pieces W) = P.piece x from Subtype.ext (hP.piece_eq x).symm,
    show (⟨_, h.mem_right⟩ : pieces W) = P.piece y from Subtype.ext (hP.piece_eq y).symm,
    Pieces.join_piece, (hP.isUnderlying hW).unique hX] at h1

/-- The boundary of a component that is changed off the boundary of the cylinder. -/
theorem border_eq_of_sdiff_eq {K L₀ L₁ : Set (ℂ × ℝ)} (hB : B ⊆ ball 0 1 ×ˢ Ioo 0 1)
    (h : K \ B = (L₀ ∪ L₁) \ B) : border K = border L₀ ∪ border L₁ := by
  rw [border, border, border, ← union_sdiff_distrib, ← union_eq_self_of_subset_left hB,
    ← sdiff_sdiff, ← sdiff_sdiff, h]

/-- The homology of a component of a surface is of finite type. -/
theorem exists_isHomologyFinite_of_mem_pieces (hC : IsCobordism (range b) S' S C)
    {K : Set (ℂ × ℝ)} (hK : K ∈ pieces C) : ∃ N, IsHomologyFinite K N := by
  have := locallyConnectedSpace_of_isCobordism hC
  have hKC := subset_of_mem_pieces hK
  exact exists_isHomologyFinite_of_isNeatSurface (isNeatSurface_of_isClosed_sdiff hC.2.2.2.2.1 hKC
    (isClosed_sdiff_of_mem_pieces hC.2.2.1.isClosed hK))
    (hC.2.2.1.of_isClosed_subset (isClosed_of_mem_pieces hC.2.2.1.isClosed hK) hKC)
    (hKC.trans hC.2.2.2.1)

/-- **A neck in a window** is a tube between the components of the two caps that it is cut into. -/
theorem exists_isTube_of_neck {e : ℂ × ℝ → ℂ × ℝ} (hC : IsCobordism (range b) S' S C)
    (hW : IsCobordism (range b) S' S W) (he : IsOpenEmbedding e)
    (hr : range e ⊆ ball 0 1 ×ˢ Ioo 0 1) (h : e ⁻¹' C = neck) (h' : e ⁻¹' W = caps)
    (hout : C \ range e = W \ range e) :
    ∃ K L₀ L₁, IsTube C W K L₀ L₁ ∧ e '' (caps ∩ {q | 0 < q.2}) ⊆ L₀ ∧
      e '' (caps ∩ {q | q.2 < 0}) ⊆ L₁ := by
  have := locallyConnectedSpace_of_isCobordism hC
  have := locallyConnectedSpace_of_isCobordism hW
  obtain ⟨K, hK, L₀, hL₀, L₁, hL₁, -, h₀, h₁, hP, hKL, hχ⟩ :=
    exists_pieces_of_neck hC.2.2.1.isClosed hW.2.2.1.isClosed he h h' hout
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_mem_pieces hC hK
  exact ⟨K, L₀, L₁, ⟨hK, hL₀, hL₁, hP, border_eq_of_sdiff_eq hr hKL, (hχ N hN).2⟩, h₀, h₁⟩

end BarNatan.Underlying

end
