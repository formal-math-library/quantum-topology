/-
A piece of positive genus has a curve which does not separate it.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType

/-!
# Curves which do not separate a piece

A curve inside a piece separates it if different smaller pieces lie on its two sides.  Then one of
these has positive genus, if the piece has, and its curves separate it as they separate the piece.

## Main results

* `BordismPresentation.Markings.exists_isPreconnected_sdiff`: a curve of the marking which does not
  separate a piece of positive genus.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X} {U : Set S}

/-- Let a set consist of a connected set `c` and of two parts with `c` in the closure, where the
second part is connected.  If a closed set `d` off `c` and off the second part does not separate the
first part, then it does not separate the set. -/
theorem isPreconnected_sdiff_of_parts {S : Type*} [TopologicalSpace S] {U V V' c d : Set S}
    (hU : U = V ∪ c ∪ V') (hc : c.Nonempty) (hV' : IsPreconnected V') (hcV : c ⊆ closure V)
    (hcV' : c ⊆ closure V') (hd : IsClosed d) (hdc : Disjoint d c) (hdV' : Disjoint d V')
    (h : IsPreconnected (V \ d)) : IsPreconnected (U \ d) := by
  have h1 : U \ d = (V \ d ∪ c) ∪ (V' ∪ c) := by
    rw [hU, union_sdiff_distrib, union_sdiff_distrib, hdc.symm.sdiff_eq_left,
      hdV'.symm.sdiff_eq_left, union_comm V' c, ← union_assoc, union_assoc (V \ d) c c, union_self]
  obtain ⟨y, hy⟩ := hc
  rw [h1]
  refine IsPreconnected.union y (.inr hy) (.inr hy) (h.subset_closure subset_union_left
    (union_subset subset_closure fun x hx => ?_)) (hV'.subset_closure subset_union_left
      (union_subset subset_closure hcV'))
  rw [Set.sdiff_eq, inter_comm]
  exact hd.isOpen_compl.inter_closure ⟨disjoint_right.1 hdc hx, hcV hx⟩

/-- **A curve which does not separate**: in a piece of positive genus some curve of the marking does
not separate the piece. -/
theorem exists_isPreconnected_sdiff (hU : M.IsAdapted U) {g b : ℕ} (hT : IsOfType ↥U g 0 b)
    (hg : g ≠ 0) : ∃ c ∈ inner M U, IsPreconnected (U \ c) := by
  have := X.t2Space
  induction hk : (inner M U).ncard using Nat.strong_induction_on generalizing U g b with
  | _ k ih =>
    rcases (inner M U).eq_empty_or_nonempty with h0 | ⟨c, hc, hcU⟩
    · exact (hg (eq_of_isOfType hT (isPants_of_inner_eq_empty hU h0).isOfType).1).elim
    obtain ⟨s, t, h⟩ := exists_areOpposite hc
    have hsU := pants_subset_of_sideCurve_subset hU (s := s) (h.left.symm ▸ hcU)
    have htU := pants_subset_of_sideCurve_subset hU (s := t) (h.right.symm ▸ hcU)
    obtain ⟨V, hV, hsV⟩ := exists_subpiece U hc s.1.2
    obtain ⟨V', hV', htV'⟩ := exists_subpiece U hc t.1.2
    obtain ⟨hVa, hVU, hcV⟩ := h.subpiece_spec hU hsV hsU s.1.2 hV
    obtain ⟨hVa', hVU', hcV'⟩ := h.subpiece_spec hU htV' htU t.1.2 hV'
    have hdiff : U \ c = V ∪ V' := Subset.antisymm
      (fun x hx => h.mem_or_mem hU hcU hV hsV hV' htV' hx.1 hx.2) (union_subset
        (subset_sdiff.2 ⟨hVU, hcV.symm⟩) (subset_sdiff.2 ⟨hVU', hcV'.symm⟩))
    rcases eq_or_disjoint hV' hV with rfl | hd
    · exact ⟨c, ⟨hc, hcU⟩, by
        rw [hdiff, union_self]
        exact (isConnected_of_isCutComponent hV).isPreconnected⟩
    -- one of the smaller pieces has positive genus
    obtain ⟨h₁, T₁, hT₁, -⟩ := exists_isCore hVa
    obtain ⟨h₂, T₂, hT₂, -⟩ := exists_isCore hVa'
    obtain ⟨T₀, -, hcore⟩ := h.exists_isCore_of_disjoint hU hcU hV hsV hV' htV' hd hT₁ hT₂
    have hgen := (eq_of_isOfType (hcore.isOfType_piece hU) hT).1
    have hcne := (M.isSimpleClosedCurve c hc).isConnected.nonempty
    have key : ∀ {W W' : Set S} {h' b' : ℕ}, M.IsAdapted W → W ⊆ U → Disjoint c W →
        IsPreconnected W' → Disjoint W W' → U \ c = W ∪ W' → c ⊆ closure W → c ⊆ closure W' →
        IsOfType ↥W h' 0 b' → h' ≠ 0 → ∃ c ∈ inner M U, IsPreconnected (U \ c) := by
      intro W W' h' b' hW hWU hcW hW' hd hdiff hclW hclW' hT' hh'
      have hlt : (inner M W).ncard < k := hk ▸ ncard_lt_ncard
        ⟨fun d hd => ⟨hd.1, hd.2.trans hWU⟩, fun hsub => by
          obtain ⟨y, hy⟩ := hcne
          exact disjoint_left.1 hcW hy ((hsub ⟨hc, hcU⟩).2 hy)⟩ (finite_inner M U)
      obtain ⟨d, ⟨hdM, hdW⟩, hdc⟩ := ih _ hlt hW hT' hh' rfl
      refine ⟨d, ⟨hdM, hdW.trans hWU⟩, isPreconnected_sdiff_of_parts (V := W) (c := c) ?_ hcne hW'
        hclW hclW' (M.isSimpleClosedCurve d hdM).isCompact.isClosed (hcW.symm.mono_left hdW)
        (hd.mono_left hdW) hdc⟩
      rw [union_right_comm, ← hdiff, sdiff_union_of_subset hcU]
    by_cases hh : h₁ = 0
    · exact key hVa' hVU' hcV' (isConnected_of_isCutComponent hV).isPreconnected hd.symm
        (hdiff.trans (union_comm _ _)) (h.right ▸ (sideCurve_subset_closure t).trans
          (closure_mono htV')) (h.left ▸ (sideCurve_subset_closure s).trans (closure_mono hsV))
        (hT₂.isOfType_piece hVa') (by omega)
    · exact key hVa hVU hcV (isConnected_of_isCutComponent hV').isPreconnected hd hdiff
        (h.left ▸ (sideCurve_subset_closure s).trans (closure_mono hsV))
        (h.right ▸ (sideCurve_subset_closure t).trans (closure_mono htV'))
        (hT₁.isOfType_piece hVa) hh

end BordismPresentation.Markings
