import Canon.Lemmas.Blob.CircleChains
import Canon.Lemmas.Blob.Shrink

/-!
# Blob chains on the circle cut at one point

Arcs that do not contain a given point `p` in their interior are the blobs of the interval obtained
by cutting the circle at `p`; they may end at `p`. A cycle of blob chains on this interval, whose
part without blobs is killed by composing all labels, is the boundary of such a chain.

## Main results

* `ChainFactorization.CircleBlob.exists_boundary_eq_pointed`: such a cycle bounds.
-/

namespace ChainFactorization.CircleBlob

open CategoryTheory Set Finsupp BlobComplex

universe u v w

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]

open Classical in
variable (C) in
/-- The fields allowed on touching arcs in the circle cut at `p`: they avoid `p`, which lies in
the interior of no arc. -/
noncomputable def pointedFields (p : UnitAddCircle) (S : Finset Circle.Arc) :
    Submodule k (MarkingModule k C) :=
  if ∀ J ∈ S, p ∉ interior J.toSet then
    touchingFields k C S ⊓ avoidFields k C {p}
  else ⊥

/-- The fields allowed with a cut point at `p` are allowed in the circle cut at `p`. -/
theorem cutFields_le_pointedFields (S : Finset Circle.Arc) (q : (Ico (0 : ℝ) 1)ᵒᵈ) :
    cutFields k C S {q} ≤ pointedFields k C (cutPoint q) S := by
  rw [cutFields]
  split_ifs with h
  · rw [pointedFields, if_pos fun J hJ hm ↦
      h J hJ q (Finset.mem_singleton_self q) (interior_subset hm)]
    refine inf_le_inf (arcFields_le_touchingFields k S) (avoidFields_antitone k ?_)
    rintro _ rfl
    exact ⟨q, Finset.mem_singleton_self q, rfl⟩
  · exact bot_le

/-- A cycle of touching blob chains in the circle cut at a point bounds, if composing all labels
kills its part without blobs. -/
theorem exists_boundary_eq_pointed [LinearOrder Circle.Arc]
    (hlt : ∀ I J : Circle.Arc, I.length < J.length → I < J) {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    {n : ℕ} (c : Finset Circle.Arc →₀ MarkingModule k C)
    (hc : ∀ S, c S ∈ pointedFields k C (a : UnitAddCircle) S) (hn : ∀ S, S.card ≠ n → c S = 0)
    (hd : boundary k Circle.Arc (MarkingModule k C) c = 0)
    (h0 : ∀ ε, 0 < ε → a + ε < a + 1 - ε →
      c ∅ ∈ avoidFields k C (windowsOutside (fun _ : Fin 1 ↦ a) ε) →
      mergeMap k C (a + ε) (a + 1 - ε) (c ∅) = 0) :
    ∃ y : Finset Circle.Arc →₀ MarkingModule k C,
      (∀ S, y S ∈ pointedFields k C (a : UnitAddCircle) S) ∧
        boundary k Circle.Arc (MarkingModule k C) y = c := by
  classical
  set p : UnitAddCircle := (a : UnitAddCircle) with hp
  let q : (Ico (0 : ℝ) 1)ᵒᵈ := OrderDual.toDual ⟨a, ha⟩
  have hq : cutPoint q = p := rfl
  obtain ⟨E, hE⟩ := exists_supportedIn k c
  obtain ⟨ε, hε⟩ := exists_isSmall E
  let h : (Finset Circle.Arc →₀ MarkingModule k C) →ₗ[k] _ := prism k _ (shrinkArc ε)
  have hS : ∀ S ∈ c.support, (∀ T, h (single S (c S)) T ∈ pointedFields k C p T) ∧
      ∀ T, (single S (c S) - boundary k Circle.Arc (MarkingModule k C) (h (single S (c S))) -
          h (boundary k Circle.Arc (MarkingModule k C) (single S (c S)))) T ∈
        cutFields k C T {q} := by
    intro S hS
    have hne := Finsupp.mem_support_iff.1 hS
    have hcard : S.card = n := by_contra fun h' ↦ hne (hn S h')
    have hcS := hc S
    have hpS : ∀ J ∈ S, p ∉ interior J.toSet := by
      by_contra h'
      exact hne (by simpa [pointedFields, h'] using hcS)
    rw [pointedFields, if_pos hpS, Submodule.mem_inf] at hcS
    have ht : IsTouching S := by
      by_contra ht
      exact hne (by simpa [touchingFields, ht] using hcS.1)
    have hx : c S ∈ arcLabels k C S := by simpa [touchingFields, ht] using hcS.1
    obtain ⟨h1, -, h3⟩ :=
      exists_shrink_single k hlt hε n S (hE S hne).1 hcard (c S) (hE S hne).2 ht hx
    have hint : ∀ J ∈ S, (shrinkArc ε J).toSet ⊆ interior J.toSet := fun J hJ ↦
      shrinkArc_subset_interior hε ((hE S hne).1 J hJ).1 ((hE S hne).1 J hJ).2
    refine ⟨fun T ↦ ?_, fun T ↦ ?_⟩
    · obtain ⟨⟨r, hr⟩, hT⟩ := prism_single_apply (k := k) (shrinkArc ε) S T (c S)
      by_cases hz : h (single S (c S)) T = 0
      · rw [hz]
        exact zero_mem _
      obtain ⟨j, -, hTj⟩ := hT hz
      have hpT : ∀ J ∈ T, p ∉ interior J.toSet := fun J hJ hm ↦ by
        rw [hTj, Finset.mem_union, Finset.mem_image] at hJ
        rcases hJ with ⟨I, hI, rfl⟩ | hJ
        · have hI' := (Finset.mem_filter.1 hI).1
          exact hpS I hI' (hint I hI' (interior_subset hm))
        · exact hpS J (Finset.mem_filter.1 hJ).1 hm
      rw [pointedFields, if_pos hpT, Submodule.mem_inf]
      refine ⟨(h1 T).1, ?_⟩
      change prism k _ (shrinkArc ε) (single S (c S)) T ∈ _
      rw [hr]
      exact Submodule.smul_mem _ r hcS.2
    · obtain ⟨e, he⟩ :=
        exists_boundary_prism (k := k) (M := MarkingModule k C) (shrinkArc ε) S
      rw [sub_sub, he (c S), sub_sub_cancel, Finsupp.single_apply]
      split_ifs with hT
      swap
      · exact zero_mem _
      subst hT
      have hcut : ∀ J ∈ S.image (shrinkArc ε), ∀ q' ∈ ({q} : Finset _), cutPoint q' ∉ J.toSet := by
        intro J hJ q' hq'
        obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hJ
        rw [Finset.mem_singleton.1 hq', hq]
        exact fun hm ↦ hpS I hI (hint I hI hm)
      have h3' := (h3 e (S.image (shrinkArc ε))).1
      rw [Finsupp.single_eq_same, cutFields_empty] at h3'
      rw [cutFields, if_pos hcut]
      refine ⟨h3', avoidFields_antitone k ?_ (Submodule.smul_mem _ e hcS.2)⟩
      rintro _ ⟨q', hq', rfl⟩
      rw [Finset.mem_singleton.1 hq', hq]
      rfl
  set f := c - boundary k Circle.Arc (MarkingModule k C) (h c) with hf
  have hsum : ∀ L : (Finset Circle.Arc →₀ MarkingModule k C) →ₗ[k]
      (Finset Circle.Arc →₀ MarkingModule k C), L c = ∑ S ∈ c.support, L (single S (c S)) :=
    fun L ↦ by conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  have hhc : ∀ T, h c T ∈ pointedFields k C p T := fun T ↦ by
    rw [hsum h, Finsupp.finsetSum_apply]
    exact sum_mem fun S hS' ↦ (hS S hS').1 T
  have hfeq : f = ((LinearMap.id : (Finset Circle.Arc →₀ MarkingModule k C) →ₗ[k] _) -
      (boundary k Circle.Arc (MarkingModule k C)).comp h -
      h.comp (boundary k Circle.Arc (MarkingModule k C))) c := by
    simp [hf, hd]
  have hfc : ∀ T, f T ∈ cutFields k C T {q} := fun T ↦ by
    rw [hfeq, hsum, Finsupp.finsetSum_apply]
    exact sum_mem fun S hS' ↦ (hS S hS').2 T
  have hfd : boundary k Circle.Arc (MarkingModule k C) f = 0 := by
    rw [hf, map_sub, hd, boundary_boundary, sub_zero]
  have hf0 : f ∅ = c ∅ ∨ f ∅ = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · refine Or.inl ?_
      have hc0 : c = single ∅ (c ∅) := by
        refine (Finsupp.eq_single_iff).2 ⟨fun T hT ↦ ?_, rfl⟩
        simp only [Finset.mem_singleton]
        by_contra hT'
        exact Finsupp.mem_support_iff.1 hT
          (hn T fun hT0 ↦ hT' (Finset.card_eq_zero.1 hT0))
      have hh : h c = 0 := by
        rw [hc0]
        simp [h, prism, prismList]
      rw [hf, hh, map_zero, sub_zero]
    · refine Or.inr ?_
      rw [hfeq, hsum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun S hS' ↦ ?_
      obtain ⟨e, he⟩ :=
        exists_boundary_prism (k := k) (M := MarkingModule k C) (shrinkArc ε) S
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, sub_sub]
      rw [show boundary k _ _ (h (single S (c S))) + h (boundary k _ _ (single S (c S))) = _
        from he (c S), sub_sub_cancel, Finsupp.single_apply, if_neg]
      intro hemp
      have : S.card = 0 := by rw [Finset.image_eq_empty.1 hemp, Finset.card_empty]
      exact Finsupp.mem_support_iff.1 hS' (hn S (by omega))
  let t : Fin 1 → ℝ := fun _ ↦ a
  have hnext : ∀ i, nextCut t i = a + 1 := fun i ↦ by
    simp [nextCut, t, Fin.eq_zero i]
  obtain ⟨y, hy, hdy⟩ := exists_column_eq k (t := t)
      (fun i j h ↦ absurd h (by simp [Fin.eq_zero i, Fin.eq_zero j])) (fun _ ↦ ha)
    {q} (by ext x; simp [t, hq, hp, eq_comm]) f hfc hfd fun δ hδ hmargin hav ↦ by
      simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldl_cons,
        List.foldl_nil, hnext]
      rcases hf0 with h' | h'
      · rw [h'] at hav ⊢
        exact h0 δ hδ (by simpa [hnext] using hmargin 0) hav
      · rw [h', map_zero]
  refine ⟨y + h c, fun T ↦ add_mem ?_ (hhc T), ?_⟩
  · exact hq ▸ cutFields_le_pointedFields k T q (hy T)
  · rw [map_add, hdy, hf, sub_add_cancel]

end ChainFactorization.CircleBlob
