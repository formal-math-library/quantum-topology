/-
The number of pairs of pants in a piece, and how far a change in a piece moves a class.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType
import Canon.Lemmas.BordismPresentation.Markings.StandardCount

/-!
# Pairs of pants in a piece

A piece with `k` curves inside holds at most `k + 1` pairs of pants.  So markings which agree
outside a place of moves differ in at most two pairs of pants, and outside a place of relations in
at most three: the numbers of their pairs of pants with standard seams differ by no more.

## Main results

* `BordismPresentation.Markings.ncard_pants_le`
* `BordismPresentation.Markings.standardTotal_le_of_movePiece`,
  `BordismPresentation.Markings.standardTotal_le_of_relationPiece`
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M M' : Marking X} {U : Set S}

/-- A piece with `k` curves inside holds at most `k + 1` pairs of pants. -/
theorem ncard_pants_le {g n : ℕ} (hS : IsOfType S g n 0) (hU : M.IsAdapted U) :
    {P | P ⊆ U ∧ IsPants M P}.ncard ≤ (inner M U).ncard + 1 := by
  induction hk : (inner M U).ncard using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    rcases (inner M U).eq_empty_or_nonempty with h0 | ⟨c, hc, hcU⟩
    · have hP := isPants_of_inner_eq_empty hU h0
      have hsub : {P | P ⊆ U ∧ IsPants M P} ⊆ {U} := fun Q hQ =>
        (eq_or_disjoint hP hQ.2).resolve_right (not_disjoint_of_subset hQ.2 hQ.1)
      exact (ncard_le_ncard hsub).trans (by rw [ncard_singleton]; omega)
    obtain ⟨s, t, h⟩ := exists_areOpposite hc
    have hsU := pants_subset_of_sideCurve_subset hU (s := s) (h.left.symm ▸ hcU)
    have htU := pants_subset_of_sideCurve_subset hU (s := t) (h.right.symm ▸ hcU)
    obtain ⟨V, hV, hsV⟩ := exists_subpiece U hc s.1.2
    obtain ⟨V', hV', htV'⟩ := exists_subpiece U hc t.1.2
    obtain ⟨hVa, -, hcV⟩ := h.subpiece_spec hU hsV hsU s.1.2 hV
    obtain ⟨hVa', -, hcV'⟩ := h.subpiece_spec hU htV' htU t.1.2 hV'
    have hne : c ∉ inner M V ∪ inner M V' := by
      obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve c hc).isConnected.nonempty
      exact fun hcW => hcW.elim (fun h' => disjoint_left.1 hcV hy (h'.2 hy))
        fun h' => disjoint_left.1 hcV' hy (h'.2 hy)
    have hcount : k = (inner M V ∪ inner M V').ncard + 1 := by
      rw [← hk, h.inner_eq hU hcU hV hsV hV' htV', ncard_insert_of_notMem hne
        ((finite_inner M V).union (finite_inner M V'))]
    have hfin : ∀ W : Set S, {P | P ⊆ W ∧ IsPants M P}.Finite := fun W =>
      (finite_isPants M hS).subset fun _ h => h.2
    have hsplit : {P | P ⊆ U ∧ IsPants M P} ⊆
        {P | P ⊆ V ∧ IsPants M P} ∪ {P | P ⊆ V' ∧ IsPants M P} := by
      rintro Q ⟨hQU, hQ⟩
      obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hQ).nonempty
      rcases h.mem_or_mem hU hcU hV hsV hV' htV' (hQU hy)
          ((mem_region.1 (subset_region hQ hy)).2 c hc) with hyV | hyV
      · exact Or.inl ⟨(hQ.subset_or_disjoint hVa).resolve_right fun hd =>
          disjoint_left.1 hd hy hyV, hQ⟩
      · exact Or.inr ⟨(hQ.subset_or_disjoint hVa').resolve_right fun hd =>
          disjoint_left.1 hd hy hyV, hQ⟩
    have hle := ncard_le_ncard hsplit ((hfin V).union (hfin V'))
    rcases eq_or_disjoint hV hV' with he | hd
    · subst he
      rw [union_self] at hcount hle
      have := ih _ (by omega) hVa' rfl
      omega
    · have hdis : Disjoint (inner M V) (inner M V') :=
        disjoint_left.2 fun d hd₁ hd₂ => by
          obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve d hd₁.1).isConnected.nonempty
          exact disjoint_left.1 hd (hd₂.2 hy) (hd₁.2 hy)
      rw [ncard_union_eq hdis (finite_inner M V) (finite_inner M V')] at hcount
      have h1 := ih _ (by omega) hVa rfl
      have h2 := ih _ (by omega) hVa' rfl
      have h3 := ncard_union_le {P | P ⊆ V ∧ IsPants M P} {P | P ⊆ V' ∧ IsPants M P}
      omega

/-- Agreeing outside a piece with `k` curves inside, two markings have numbers of standard pairs
of pants which differ by at most `k + 1`. -/
theorem standardTotal_le {g n : ℕ} (hS : IsOfType S g n 0) (h : Marking.AgreeOutside U M M') :
    standardTotal M ≤ standardTotal M' + ((inner M U).ncard + 1) := by
  have h1 := standardTotal_add hS h
  have h2 : standardIn U M ≤ {P | P ⊆ U ∧ IsPants M P}.ncard :=
    ncard_le_ncard (fun P hP => ⟨hP.1, hP.2.1⟩) ((finite_isPants M hS).subset fun _ h => h.2)
  have h3 := ncard_pants_le hS h.1
  omega

/-- Classes with markings which agree outside a place of moves differ in at most two pairs of
pants with standard seams. -/
theorem standardTotal_le_of_movePiece [FiniteDimensional ℝ E] {g n : ℕ} (hS : IsOfType S g n 0)
    (hU : Marking.IsMovePiece U) {A B : Marking X} (hA : A.toClass = M.toClass)
    (hB : B.toClass = M'.toClass) (h : Marking.AgreeOutside U A B) :
    standardTotal M ≤ standardTotal M' + 2 := by
  have h1 := standardTotal_le hS h
  have h2 := ((isPieceCount X).movePiece_iff A U h.1).1 hU
  rw [standardTotal_eq_of_toClass_eq hS hA, standardTotal_eq_of_toClass_eq hS hB] at h1
  omega

/-- A place of relations has at most two curves inside. -/
theorem ncard_inner_le_two (hU : Marking.IsRelationPiece U) (hM : M.IsAdapted U) :
    (inner M U).ncard ≤ 2 := by
  obtain ⟨h, b, hT, hb⟩ := exists_isOfType hM
  rcases hU with ⟨b', hb', hT'⟩ | ⟨b', hb', hT'⟩ <;>
    obtain ⟨rfl, rfl⟩ := eq_of_isOfType hT hT' <;> omega

/-- Classes with markings which agree outside a place of relations differ in at most three pairs
of pants with standard seams. -/
theorem standardTotal_le_of_relationPiece [FiniteDimensional ℝ E] {g n : ℕ}
    (hS : IsOfType S g n 0) (hU : Marking.IsRelationPiece U) {A B : Marking X}
    (hA : A.toClass = M.toClass) (hB : B.toClass = M'.toClass)
    (h : Marking.AgreeOutside U A B) : standardTotal M ≤ standardTotal M' + 3 := by
  have h1 := standardTotal_le hS h
  have h2 := ncard_inner_le_two hU h.1
  rw [standardTotal_eq_of_toClass_eq hS hA, standardTotal_eq_of_toClass_eq hS hB] at h1
  omega

/-- Classes with markings which agree outside a pair of pants differ in at most one pair of pants
with standard seams. -/
theorem standardTotal_le_of_isOfType [FiniteDimensional ℝ E] {g n : ℕ} (hS : IsOfType S g n 0)
    (hU : IsOfType U 0 0 3) {A B : Marking X} (hA : A.toClass = M.toClass)
    (hB : B.toClass = M'.toClass) (h : Marking.AgreeOutside U A B) :
    standardTotal M ≤ standardTotal M' + 1 := by
  have h1 := standardTotal_le hS h
  obtain ⟨a, b, hT, hb⟩ := exists_isOfType h.1
  obtain ⟨rfl, rfl⟩ := eq_of_isOfType hT hU
  rw [standardTotal_eq_of_toClass_eq hS hA, standardTotal_eq_of_toClass_eq hS hB] at h1
  omega

end BordismPresentation.Markings
