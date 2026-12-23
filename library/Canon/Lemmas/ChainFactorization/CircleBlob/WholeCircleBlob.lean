import Canon.Lemmas.Blob.CircleBridge
import Canon.Lemmas.ChainFactorization.CircleBlob.PointedInterval

/-!
# The whole circle cut at a point as a blob

A blob equal to the whole circle is the image of the interval obtained by cutting the circle at a
point `p`; the other blobs of its configuration do not contain `p` in their interiors and the
fields avoid `p`.  Forgetting this blob gives the diagrams of `pointedDiagrams k C p`, on which
every cycle bounds, in degree zero when all its composites over the cut circle vanish.  So
allowing these blobs does not change the homology of the blob complex of the circle.

## Main results

* `ChainFactorization.CircleBlob.exists_boundary_eq_pointedDiagrams`: cycles of positive degree
  bound.
* `ChainFactorization.CircleBlob.exists_boundary_eq_pointedDiagrams_zero`: fields of vanishing
  composite bound.
-/

namespace ChainFactorization.CircleBlob

open CategoryTheory Set Finsupp BlobComplex

universe u v w

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]

variable (C) in
/-- The diagrams in the circle cut at `p`: no arc has `p` in its interior and `p` is not marked. -/
noncomputable def pointedDiagrams (p : UnitAddCircle) (m : ℕ) :
    Submodule k (Circle.Chains k C m) :=
  Submodule.span k {q | ∃ (B : Fin m → Circle.Arc) (x : Circle.Fields k C),
    Circle.IsConfiguration B ∧ x ∈ Circle.blobLabels k C B ∧ (∀ i, p ∉ interior (B i).toSet) ∧
      (∀ M : Circle.Marking C, x M ≠ 0 → p ∉ M.points) ∧ Circle.gen k B x = q}

/-- An order of the arcs in which longer arcs are later. -/
theorem exists_linearOrder_length :
    ∃ o : LinearOrder Circle.Arc, ∀ I J : Circle.Arc, I.length < J.length → o.lt I J := by
  classical
  let o : LinearOrder Circle.Arc := linearOrderOfSTO WellOrderingRel
  let key : Circle.Arc → Lex (ℝ × Circle.Arc) := fun J ↦ toLex (J.length, J)
  exact ⟨@LinearOrder.lift' _ _ (@Prod.Lex.instLinearOrder ℝ _ _ o) key
    fun _ _ h ↦ congrArg (fun p ↦ (ofLex p).2) h, fun _ _ h ↦ Prod.Lex.left _ _ h⟩

variable [LinearOrder Circle.Arc]

/-- The oriented chain of pointed diagrams is a pointed chain. -/
theorem orientedDiagram_mem_pointedFields {p : UnitAddCircle} {m : ℕ} {q : Circle.Chains k C m}
    (hq : q ∈ pointedDiagrams k C p m) (S : Finset Circle.Arc) :
    orientedDiagram k C m q S ∈ pointedFields k C p S := by
  classical
  induction hq using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, Finsupp.add_apply]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul, Finsupp.smul_apply]; exact Submodule.smul_mem _ _ ha
  | mem a ha =>
    obtain ⟨B, x, hB, hx, hpB, hpx, rfl⟩ := ha
    rw [orientedDiagram_gen k hB hx]
    obtain ⟨e, he⟩ := orient_eq_single k (M := MarkingModule k C) B
    rw [(he _).1, Finsupp.single_apply]
    split_ifs with hS
    swap
    · exact zero_mem _
    subst hS
    rw [pointedFields, if_pos fun J hJ ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hJ
      exact hpB i]
    refine Submodule.smul_mem _ e ⟨(mem_blobLabels_iff k hB).1 hx,
      (fieldsEquiv_mem_avoidFields k).2 fun M hM r hr h ↦ ?_⟩
    exact hpx M hM (mem_singleton_iff.1 h ▸ hr)

/-- The sorted diagram of a pointed chain is a pointed diagram. -/
theorem sortedDiagram_mem_pointedDiagrams {p : UnitAddCircle} {m : ℕ}
    {c : Finset Circle.Arc →₀ MarkingModule k C} (hc : ∀ S, c S ∈ pointedFields k C p S) :
    sortedDiagram k C m c ∈ pointedDiagrams k C p m := by
  classical
  rw [sortedDiagram]
  refine sum_mem fun S hS ↦ ?_
  split_ifs with h
  swap
  · exact zero_mem _
  have hne := Finsupp.mem_support_iff.1 hS
  have hcS := hc S
  have hpS : ∀ J ∈ S, p ∉ interior J.toSet := by
    by_contra h'
    exact hne (by simpa [pointedFields, h'] using hcS)
  rw [pointedFields, if_pos hpS, Submodule.mem_inf] at hcS
  obtain ⟨hB, hx⟩ := isConfiguration_of_mem_touchingFields k h hcS.1 hne
  refine Submodule.subset_span ⟨_, _, hB, hx, fun i ↦ hpS _ (S.orderEmbOfFin_mem h i),
    fun M hM hp ↦ ?_, rfl⟩
  have h' := hcS.2
  rw [← (fieldsEquiv k C).apply_symm_apply (c S), fieldsEquiv_mem_avoidFields] at h'
  exact h' M hM p hp rfl

/-- A pointed cycle of oriented chains of one degree gives a pointed diagram bounding it. -/
theorem exists_boundary_eq_aux (hlt : ∀ I J : Circle.Arc, I.length < J.length → I < J)
    {p : UnitAddCircle} {m : ℕ} {q : Circle.Chains k C m} (hq : q ∈ pointedDiagrams k C p m)
    (hd : boundary k Circle.Arc (MarkingModule k C) (orientedDiagram k C m q) = 0)
    (h0 : ∀ ε, 0 < ε → (AddCircle.equivIco (1 : ℝ) 0 p : ℝ) + ε <
        (AddCircle.equivIco (1 : ℝ) 0 p : ℝ) + 1 - ε →
      orientedDiagram k C m q ∅ ∈ avoidFields k C
        (windowsOutside (fun _ : Fin 1 ↦ (AddCircle.equivIco (1 : ℝ) 0 p : ℝ)) ε) →
      mergeMap k C ((AddCircle.equivIco (1 : ℝ) 0 p : ℝ) + ε)
        ((AddCircle.equivIco (1 : ℝ) 0 p : ℝ) + 1 - ε) (orientedDiagram k C m q ∅) = 0) :
    ∃ r ∈ pointedDiagrams k C p (m + 1), Circle.boundary k C m r = q := by
  classical
  obtain ⟨ha1, ha2⟩ := (AddCircle.equivIco (1 : ℝ) 0 p).2
  have hcoe : ((AddCircle.equivIco (1 : ℝ) 0 p : ℝ) : UnitAddCircle) = p := coe_equivIco_one 0 p
  obtain ⟨y, hy, hdy⟩ := exists_boundary_eq_pointed k hlt (n := m)
    (a := (AddCircle.equivIco (1 : ℝ) 0 p : ℝ)) ⟨ha1, ha2.trans_eq (zero_add 1)⟩
    (orientedDiagram k C m q)
    (fun S ↦ by rw [hcoe]; exact orientedDiagram_mem_pointedFields k hq S)
    (fun S hS ↦ (orientedDiagram_mem k q S).2 hS) hd h0
  -- keep the part of the right size
  set y' := y.filter fun S ↦ S.card = m + 1 with hy'
  have hmem : y' ∈ touchingChains k C (m + 1) := fun S ↦ by
    rw [hy', Finsupp.filter_apply]
    split_ifs with h
    · refine ⟨?_, fun h' ↦ absurd h h'⟩
      have hyS := hy S
      rw [pointedFields] at hyS
      split_ifs at hyS with hp
      · exact hyS.1
      · rw [(Submodule.mem_bot k).1 hyS]
        exact zero_mem _
    · exact ⟨zero_mem _, fun _ ↦ rfl⟩
  have hyp : ∀ S, y' S ∈ pointedFields k C p S := fun S ↦ by
    rw [hy', Finsupp.filter_apply]
    split_ifs
    · exact hcoe ▸ hy S
    · exact zero_mem _
  obtain ⟨r, hr⟩ := exists_orientedDiagram_eq k hmem
  refine ⟨r, ?_, Function.LeftInverse.injective (sortedDiagram_orientedDiagram k) ?_⟩
  · rw [← sortedDiagram_orientedDiagram k r, hr]
    exact sortedDiagram_mem_pointedDiagrams k hyp
  · rw [orientedDiagram_boundary, hr]
    ext1 W
    by_cases hW : W.card = m
    · have hdiff : boundary k Circle.Arc (MarkingModule k C) (y - y') W = 0 :=
        boundary_apply_eq_zero fun T hT ↦ by
          rw [Finsupp.sub_apply, hy', Finsupp.filter_apply, if_pos (by omega), sub_self]
      rw [map_sub, Finsupp.sub_apply, hdy, sub_eq_zero] at hdiff
      exact hdiff.symm
    · rw [(orientedDiagram_mem k q W).2 hW]
      exact boundary_apply_eq_zero fun T hT ↦ (hmem T).2 (by omega)

omit [LinearOrder Circle.Arc] in
/-- A cycle of positive degree of diagrams in the circle cut at `p` is the boundary of such a
chain. -/
theorem exists_boundary_eq_pointedDiagrams {p : UnitAddCircle} {m : ℕ}
    {q : Circle.Chains k C (m + 1)} (hq : q ∈ pointedDiagrams k C p (m + 1))
    (hd : Circle.boundary k C m q = 0) :
    ∃ r ∈ pointedDiagrams k C p (m + 2), Circle.boundary k C (m + 1) r = q := by
  obtain ⟨o, ho⟩ := exists_linearOrder_length
  refine exists_boundary_eq_aux k ho hq ?_ fun ε _ _ _ ↦ ?_
  · rw [← orientedDiagram_boundary, hd, map_zero]
  · rw [(orientedDiagram_mem k q ∅).2 (by simp), map_zero]

omit [LinearOrder Circle.Arc] in
/-- A field avoiding `p` that evaluates to zero along every arc that misses `p` and has all marked
points inside is the boundary of a chain of one-blob diagrams in the circle cut at `p`. -/
theorem exists_boundary_eq_pointedDiagrams_zero {p : UnitAddCircle} {x : Circle.Fields k C}
    (hp : ∀ M : Circle.Marking C, x M ≠ 0 → p ∉ M.points)
    (h0 : ∀ J : Circle.Arc, p ∉ J.toSet →
      (∀ M : Circle.Marking C, x M ≠ 0 → M.Avoids J ∧ ∀ r ∈ M.points, r ∈ J.toSet) →
        Circle.evaluateWithin k J x = 0) :
    ∃ r ∈ pointedDiagrams k C p 1, Circle.boundary k C 0 r = Circle.gen k ![] x := by
  obtain ⟨o, ho⟩ := exists_linearOrder_length
  have hB : Circle.IsConfiguration (![] : Fin 0 → Circle.Arc) :=
    ⟨Function.injective_of_subsingleton _, fun i ↦ i.elim0⟩
  have hx : x ∈ Circle.blobLabels k C (![] : Fin 0 → Circle.Arc) :=
    (Circle.mem_blobLabels k).2 ⟨fun _ _ i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hod : orientedDiagram k C 0 (Circle.gen k ![] x) =
      single ∅ (fieldsEquiv k C x) := by
    rw [orientedDiagram_gen k hB hx]
    rfl
  refine exists_boundary_eq_aux k ho
    (Submodule.subset_span ⟨_, x, hB, hx, fun i ↦ i.elim0, hp, rfl⟩) ?_ fun ε hε hlt hav ↦ ?_
  · rw [hod, boundary_single, Finset.sum_empty]
  · rw [hod, Finsupp.single_eq_same] at hav ⊢
    set a : ℝ := (AddCircle.equivIco (1 : ℝ) 0 p : ℝ)
    have hcoe : (a : UnitAddCircle) = p := coe_equivIco_one 0 p
    let J : Circle.Arc := ⟨((a + ε : ℝ) : UnitAddCircle), a + 1 - ε - (a + ε), by linarith,
      by linarith⟩
    have hset : J.toSet = ((↑) : ℝ → UnitAddCircle) '' Icc (a + ε) (a + 1 - ε) := by
      ext r
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨a + ε + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, AddCircle.coe_add _ _ _⟩
      · rintro ⟨s, hs, rfl⟩
        refine ⟨s - (a + ε), ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
        show ((a + ε : ℝ) : UnitAddCircle) + _ = _
        rw [← AddCircle.coe_add, add_sub_cancel]
    have hne : ∀ s ∈ Icc (a + ε) (a + 1 - ε), (s : UnitAddCircle) ≠ p := fun s hs he ↦ by
      have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨le_rfl, by linarith⟩).1 (he.trans hcoe.symm)
      linarith [hs.1]
    have hpts : ∀ M : Circle.Marking C, x M ≠ 0 → ∀ r ∈ M.points,
        ∃ s ∈ Ioo (a + ε) (a + 1 - ε), (s : UnitAddCircle) = r := fun M hM r hr ↦ by
      have h := (fieldsEquiv_mem_avoidFields k).1 hav M hM r hr
      simp only [windowsOutside, IsOutside, mem_ofPred_eq, not_forall] at h
      obtain ⟨i, s, hs, hsr⟩ := h
      exact ⟨s, by simpa [nextCut] using hs, not_not.1 hsr⟩
    have hout : ∀ M : Circle.Marking C, x M ≠ 0 → M.Avoids J := fun M hM ↦ by
      have key : ∀ z ∈ Icc (a + ε) (a + 1 - ε), (z : UnitAddCircle) ∈ M.points →
          z ≠ a + ε ∧ z ≠ a + 1 - ε := fun z hz hm ↦ by
        obtain ⟨s, hs, hsz⟩ := hpts M hM _ hm
        have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a + ε)
          ⟨hs.1.le, by linarith [hs.2]⟩ ⟨hz.1, by linarith [hz.2]⟩).1 hsz
        subst this
        exact ⟨hs.1.ne', hs.2.ne⟩
      refine ⟨fun hm ↦ (key (a + ε) ⟨le_rfl, by linarith⟩ hm).1 rfl, fun hm ↦ ?_⟩
      refine (key (a + 1 - ε) ⟨by linarith, le_rfl⟩ ?_).2 rfl
      have he : J.finish = ((a + 1 - ε : ℝ) : UnitAddCircle) := by
        show ((a + ε : ℝ) : UnitAddCircle) + _ = _
        rw [← AddCircle.coe_add, add_sub_cancel]
      exact he ▸ hm
    have hev := h0 J (fun hm ↦ by
        rw [hset] at hm
        obtain ⟨s, hs, he⟩ := hm
        exact hne s hs he) fun M hM ↦ ⟨hout M hM, fun r hr ↦ by
          obtain ⟨s, hs, rfl⟩ := hpts M hM r hr
          rw [hset]
          exact mem_image_of_mem _ (Ioo_subset_Icc_self hs)⟩
    have hmerge := congrArg (fieldsEquiv k C) hev
    rw [map_zero, fieldsEquiv_evaluateWithin _ hout] at hmerge
    obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq.1 (coe_arcStart J : ((arcStart J : ℝ) : UnitAddCircle) = _))
    rw [zsmul_one] at hi
    rw [← mergeMap_add_int (arcStart J) (arcStart J + J.length) i] at hmerge
    convert hmerge using 3
    · rw [hi]; ring
    · show _ = arcStart J + (a + 1 - ε - (a + ε)) + i
      rw [hi]; ring

end ChainFactorization.CircleBlob
