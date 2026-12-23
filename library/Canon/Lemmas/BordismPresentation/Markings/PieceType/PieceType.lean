/-
The types of the pieces of a marked surface.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.CoreStep
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Collar
import Canon.Lemmas.Surface.TypeGenus

/-!
# The types of the pieces

A piece with `k` curves of the marking inside is a closed surface of genus `h` with `b` points
removed, where `3h + b = k + 3`.  So a piece with one curve inside is a place of moves and one
with at most two a place of relations.

## Main results

* `BordismPresentation.Markings.exists_isOfType`
* `BordismPresentation.Markings.isMovePiece_of_ncard_eq_one`
* `BordismPresentation.Markings.isRelationPiece_of_ncard_le_two`
* `BordismPresentation.Markings.exists_isMovePiece_of_curve`
* `BordismPresentation.Markings.isPieceCount`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace BordismPresentation.Markings

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X} {U : Set S}

/-- Every piece has a core, and `3g + n = k + 3` for `n` outer sides and `k` curves inside. -/
theorem exists_isCore (hU : M.IsAdapted U) : ∃ g T, IsCore M U g T ∧
    3 * g + T.card = (inner M U).ncard + 3 := by
  induction hk : (inner M U).ncard using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    rcases (inner M U).eq_empty_or_nonempty with h0 | ⟨c, hc, hcU⟩
    · obtain ⟨T, hT, hcore⟩ := exists_isCore_of_inner_eq_empty hU h0
      refine ⟨0, T, hcore, ?_⟩
      rw [h0, ncard_empty] at hk
      omega
    obtain ⟨s, t, h⟩ := exists_areOpposite hc
    have hsU := pants_subset_of_sideCurve_subset hU (s := s) (h.left.symm ▸ hcU)
    have htU := pants_subset_of_sideCurve_subset hU (s := t) (h.right.symm ▸ hcU)
    obtain ⟨V, hV, hsV⟩ := exists_subpiece U hc s.1.2
    obtain ⟨V', hV', htV'⟩ := exists_subpiece U hc t.1.2
    obtain ⟨hVa, -, hcV⟩ := h.subpiece_spec hU hsV hsU s.1.2 hV
    obtain ⟨hVa', -, hcV'⟩ := h.subpiece_spec hU htV' htU t.1.2 hV'
    have hnot : ∀ {W}, Disjoint c W → c ∉ inner M W := fun {W} hW hcW => by
      obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve c hc).isConnected.nonempty
      exact disjoint_left.1 hW hy (hcW.2 hy)
    have hne : c ∉ inner M V ∪ inner M V' := fun hcW =>
      hcW.elim (hnot hcV) (hnot hcV')
    have hcount : k = (inner M V ∪ inner M V').ncard + 1 := by
      rw [← hk, h.inner_eq hU hcU hV hsV hV' htV', ncard_insert_of_notMem hne
        ((finite_inner M V).union (finite_inner M V'))]
    rcases eq_or_disjoint hV hV' with he | hd
    · subst he
      rw [union_self] at hcount
      obtain ⟨g, T, hT, hg⟩ := ih _ (by omega) hVa' rfl
      obtain ⟨T₀, hT₀, hcore⟩ := h.exists_isCore_of_subset hU hcU hV' hsV htV' hT
      exact ⟨g + 1, T₀, hcore, by omega⟩
    · have hdis : Disjoint (inner M V) (inner M V') :=
        disjoint_left.2 fun d hd₁ hd₂ => by
          obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve d hd₁.1).isConnected.nonempty
          exact disjoint_left.1 hd (hd₂.2 hy) (hd₁.2 hy)
      rw [ncard_union_eq hdis (finite_inner M V) (finite_inner M V')] at hcount
      obtain ⟨g, T, hT, hg⟩ := ih _ (by omega) hVa rfl
      obtain ⟨g', T', hT', hg'⟩ := ih _ (by omega) hVa' rfl
      obtain ⟨T₀, hT₀, hcore⟩ :=
        h.exists_isCore_of_disjoint hU hcU hV hsV hV' htV' hd.symm hT hT'
      exact ⟨g + g', T₀, hcore, by omega⟩

/-- **The type of a piece.**  A piece with `k` curves inside has type `(h, 0, b)` with
`3h + b = k + 3`. -/
theorem exists_isOfType (hU : M.IsAdapted U) :
    ∃ h b, IsOfType ↥U h 0 b ∧ 3 * h + b = (inner M U).ncard + 3 := by
  obtain ⟨g, T, hT, hg⟩ := exists_isCore hU
  exact ⟨g, T.card, hT.isOfType_piece hU, hg⟩

/-- A surface without boundary circles has one genus and one number of punctures. -/
theorem eq_of_isOfType {Y : Type*} [TopologicalSpace Y] {g p g' p' : ℕ} (h : IsOfType Y g 0 p)
    (h' : IsOfType Y g' 0 p') : g = g' ∧ p = p' := by
  refine ⟨h.genus_unique h', ?_⟩
  obtain ⟨D, P, hD, -, hDP, hp, ⟨e⟩⟩ := h
  obtain ⟨D', P', hD', -, hDP', hp', ⟨e'⟩⟩ := h'
  have : CompactSpace (standard g) :=
    isCompact_iff_compactSpace.1 (StandardModel.isCompact_carrier g)
  have : CompactSpace (standard g') :=
    isCompact_iff_compactSpace.1 (StandardModel.isCompact_carrier g')
  have hcard := ncard_eq_of_homeomorph_compl_discs D (P : Set (standard g)) D'
    (P' : Set (standard g')) hD hD' P.finite_toSet P'.finite_toSet hDP hDP'
    (fun x _ => StandardModel.exists_chart g x) (fun x _ => StandardModel.exists_chart g' x)
    (e.symm.trans e')
  rwa [ncard_coe_finset, ncard_coe_finset, hp, hp'] at hcard

/-- A pair of pants is a sphere with three points removed. -/
theorem IsPants.isOfType {P : Set S} (hP : IsPants M P) : IsOfType ↥P 0 0 3 := by
  have h0 : inner M P = ∅ := eq_empty_iff_forall_notMem.2 fun c hc => by
    obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve c hc.1).isConnected.nonempty
    exact (mem_region.1 (subset_region hP (hc.2 hy))).2 c hc.1 hy
  obtain ⟨T, hcard, hT⟩ := exists_isCore_of_inner_eq_empty hP.isAdapted h0
  exact hcard ▸ hT.isOfType_piece hP.isAdapted

/-- A piece with one curve inside is of type `(0, 4)` or `(1, 1)`. -/
theorem isMovePiece_of_ncard_eq_one (hU : M.IsAdapted U) (hk : (inner M U).ncard = 1) :
    Marking.IsMovePiece U := by
  obtain ⟨h, b, hT, hb⟩ := exists_isOfType hU
  rw [hk] at hb
  rcases (show (h = 0 ∧ b = 4) ∨ (h = 1 ∧ b = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Or.inr (Or.inl hT), Or.inr (Or.inr hT)]

/-- A piece with at most two curves inside is a place of relations. -/
theorem isRelationPiece_of_ncard_le_two (hU : M.IsAdapted U)
    (hk : (inner M U).ncard ≤ 2) : Marking.IsRelationPiece U := by
  obtain ⟨h, b, hT, hb⟩ := exists_isOfType hU
  rcases (show (h = 0 ∧ b ≤ 5) ∨ (h = 1 ∧ b ≤ 2) by omega) with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩
  exacts [Or.inl ⟨b, hb', hT⟩, Or.inr ⟨b, hb', hT⟩]

/-- **The number of curves inside says what a piece is.** -/
theorem isPieceCount (X : ESurface I S) : IsPieceCount X where
  movePiece_iff M U hU := by
    refine ⟨fun hm => ?_, fun hk => ?_⟩
    · obtain ⟨h, b, hT, hb⟩ := exists_isOfType hU
      rcases hm with hm | hm | hm <;> obtain ⟨rfl, rfl⟩ := eq_of_isOfType hT hm <;> omega
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with hk | hk
      · have h0 := (ncard_eq_zero (finite_inner M U)).1 hk
        obtain ⟨T, hcard, hT⟩ := exists_isCore_of_inner_eq_empty hU h0
        exact Or.inl (hcard ▸ hT.isOfType_piece hU)
      · exact isMovePiece_of_ncard_eq_one hU hk
  relationPiece M U hU hk := isRelationPiece_of_ncard_le_two hU hk
  ncard_eq M N U h := by
    obtain ⟨g, b, hT, hb⟩ := exists_isOfType h.1
    obtain ⟨g', b', hT', hb'⟩ := exists_isOfType h.2.1
    obtain ⟨rfl, rfl⟩ := eq_of_isOfType hT hT'
    omega

/-- **Every curve is the only one inside some piece**, a place of moves. -/
theorem exists_isMovePiece_of_curve {c : Set S} (hc : c ∈ M.curves) :
    ∃ U, M.IsAdapted U ∧ c ⊆ U ∧ inner M U = {c} ∧ Marking.IsMovePiece U := by
  obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve c hc).isConnected.nonempty
  have hcr : c ⊆ region I (M.curves \ {c}) := fun x hx => mem_region.2
    ⟨disjoint_left.1 (M.disjoint_boundary c hc) hx,
      fun d hd => disjoint_left.1 (M.pairwise_disjoint hc hd.1 fun e => hd.2 e.symm) hx⟩
  set U := connectedComponentIn (region I (M.curves \ {c})) y with hU
  have hcU : c ⊆ U :=
    (M.isSimpleClosedCurve c hc).isConnected.isPreconnected.subset_connectedComponentIn hy hcr
  have hcut : IsCutComponent I (M.curves \ {c}) U := ⟨y, hcr hy, rfl⟩
  have hinner : inner M U = {c} := by
    refine Subset.antisymm (fun d hd => ?_) (singleton_subset_iff.2 ⟨hc, hcU⟩)
    by_contra hne
    obtain ⟨z, hz⟩ := (M.isSimpleClosedCurve d hd.1).isConnected.nonempty
    exact (mem_region.1 (subset_region hcut (hd.2 hz))).2 d ⟨hd.1, hne⟩ hz
  exact ⟨U, ⟨_, sdiff_subset, hcut⟩, hcU, hinner,
    isMovePiece_of_ncard_eq_one ⟨_, sdiff_subset, hcut⟩ (by rw [hinner, ncard_singleton])⟩

end BordismPresentation.Markings
