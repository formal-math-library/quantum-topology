/-
An arc between two compact sets may be led round another such arc.
-/
import Canon.Lemmas.Jordan.Access
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.Eilenberg

/-!
# Leading an arc round another one

Let `L` be an arc in the plane that joins two disjoint compact sets `X₁` and `X₂` and otherwise runs
in their complement.  By Janiszewski's theorem `L` separates no two points that `X₁ ∪ X₂` does not
separate.  So an arc `M` that runs in the complement of `X₁ ∪ X₂` as well, and whose ends do not lie
on `L`, may be led round `L`.

## Main results

* `RefinedNotions.exists_isArc_of_disjoint`: the arc `M` may be led round the arc `L`.
-/

open Set Jordan

namespace RefinedNotions

variable {X₁ X₂ L M : Set ℂ} {p q u v : ℂ}

/-- An arc begins with a smaller arc that avoids a given closed set. -/
theorem exists_isArc_begin (hM : IsArc M u v) (hL : IsClosed L) (hu : u ∉ L) :
    ∃ A, ∃ x ∈ M \ {u, v}, IsArc A x u ∧ A ⊆ M ∧ v ∉ A ∧ Disjoint A L := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := hM
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨w, hw, hwL⟩ := Metric.mem_nhdsWithin_iff.1
    ((hγ 0 h0).preimage_mem_nhdsWithin (hL.isOpen_compl.mem_nhds hu))
  obtain ⟨t, ht0, ht⟩ := exists_between (lt_min hw one_pos)
  have ht1 : t < 1 := ht.trans_le (min_le_right _ _)
  have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht1.le
  have htm : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  refine ⟨γ '' Icc 0 t, γ t, ⟨mem_image_of_mem γ htm, ?_⟩,
    (IsArc.of_Icc ht0 (hγ.mono hsub) (hinj.mono hsub)).symm, image_mono hsub, ?_, ?_⟩
  · rintro (h | h)
    · exact ht0.ne' (hinj htm h0 h)
    · exact ht1.ne (hinj htm h1 h)
  · rintro ⟨s, hs, h⟩
    exact (hs.2.trans_lt ht1).ne (hinj (hsub hs) h1 h)
  · refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    refine hwL ⟨?_, hsub hs⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt (ht.trans_le (min_le_left _ _))

/-- **Leading an arc round another one.**  The arc `L` joins the disjoint compact sets `X₁`, `X₂`,
and the arc `M` runs in their complement, but for its ends.  If these do not lie on `L`, they are
joined by an arc that runs in a component of the complement of `X₁ ∪ X₂ ∪ L` which `M` meets. -/
theorem exists_isArc_of_disjoint (h₁ : IsCompact X₁) (h₂ : IsCompact X₂) (hd : Disjoint X₁ X₂)
    (hL : IsArc L p q) (hp : p ∈ X₁) (hq : q ∈ X₂) (hLX : L ⊆ (X₁ ∪ X₂)ᶜ ∪ {p, q})
    (hM : IsArc M u v) (hu : u ∈ X₁ ∪ X₂) (hMX : M ⊆ (X₁ ∪ X₂)ᶜ ∪ {u, v}) (huL : u ∉ L)
    (hvL : v ∉ L) : ∃ M', IsArc M' u v ∧ ∃ x ∈ M \ {u, v},
      M' ⊆ connectedComponentIn (X₁ ∪ X₂ ∪ L)ᶜ x ∪ {u, v} := by
  have hLc : IsClosed L := hL.isCompact.isClosed
  obtain ⟨A, x, hx, hA, hAM, hvA, hAL⟩ := exists_isArc_begin hM hLc huL
  obtain ⟨B, y, hy, hB, hBM, huB, hBL⟩ := exists_isArc_begin hM.symm hLc hvL
  rw [pair_comm] at hy
  have hMX' : M \ {u, v} ⊆ (X₁ ∪ X₂)ᶜ := fun z hz => (hMX hz.1).resolve_right hz.2
  have hxL : x ∉ L := fun h => disjoint_left.1 hAL hA.left_mem h
  have hyL : y ∉ L := fun h => disjoint_left.1 hBL hB.left_mem h
  have hxy : y ∈ connectedComponentIn (X₁ ∪ X₂)ᶜ x :=
    hM.isPreconnected_diff_endpoints.subset_connectedComponentIn hx hMX' hy
  have hy' : y ∈ connectedComponentIn (X₁ ∪ X₂ ∪ L)ᶜ x := by
    rw [union_right_comm]
    refine mem_connectedComponentIn_union (h₁.union hL.isCompact) h₂ ?_ ?_
      (connectedComponentIn_mono x (compl_subset_compl.2 subset_union_right) hxy)
    · refine (subsingleton_singleton.anti (t := {q}) ?_).isPreconnected
      rintro z ⟨hz | hz, hz'⟩
      · exact absurd hz' (disjoint_left.1 hd hz)
      · rcases hLX hz with h | rfl | rfl
        · exact absurd (Or.inr hz') h
        · exact absurd hz' (disjoint_left.1 hd hp)
        · rfl
    · refine mem_connectedComponentIn_union h₁ hL.isCompact ?_
        (connectedComponentIn_mono x (compl_subset_compl.2 subset_union_left) hxy)
        (hL.isPreconnected_compl.subset_connectedComponentIn hxL subset_rfl hyL)
      refine (subsingleton_singleton.anti (t := {p}) ?_).isPreconnected
      rintro z ⟨hz, hz'⟩
      rcases hLX hz' with h | rfl | rfl
      · exact absurd (Or.inl hz) h
      · rfl
      · exact absurd hq (disjoint_left.1 hd hz)
  have hsub : ∀ {C : Set ℂ} {a b z : ℂ}, IsArc C z a → C ⊆ M → Disjoint C L → b ∉ C →
      ({a, b} : Set ℂ) = {u, v} → z ∈ connectedComponentIn (X₁ ∪ X₂ ∪ L)ᶜ x →
      C ⊆ connectedComponentIn (X₁ ∪ X₂ ∪ L)ᶜ x ∪ {a} := by
    intro C a b z hC hCM hCL hb hab hz w hw
    by_cases hwa : w = a
    · exact Or.inr hwa
    refine Or.inl (connectedComponentIn_eq hz ▸
      hC.isPreconnected_diff_right.subset_connectedComponentIn ⟨hC.left_mem, hC.ne⟩ ?_ ⟨hw, hwa⟩)
    rintro w ⟨hw, hwa⟩ (h | h)
    · refine hMX' ⟨hCM hw, ?_⟩ h
      rw [← hab]
      rintro (rfl | rfl)
      · exact hwa rfl
      · exact hb hw
    · exact disjoint_left.1 hCL hw h
  have hx' : x ∈ connectedComponentIn (X₁ ∪ X₂ ∪ L)ᶜ x :=
    mem_connectedComponentIn fun h => h.elim (hMX' hx) hxL
  obtain ⟨M', hM', hM'C⟩ := exists_isArc_subset_union_pair
    ((h₁.union h₂).isClosed.union hLc).isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn hM.ne
    (fun h => connectedComponentIn_subset _ _ h (Or.inl hu))
    ⟨x, hx', A, hA, hsub hA hAM hAL hvA rfl hx'⟩
    ⟨y, hy', B, hB, hsub hB hBM hBL huB (pair_comm _ _) hy'⟩
  exact ⟨M', hM', x, hx, hM'C⟩

end RefinedNotions
