/-
Oriented one-manifolds with cylindrical ends.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.OrientedEnds

/-!
# Oriented one-manifolds with cylindrical ends

Let a one-manifold in the product of the line and a space be the product of a half line and a finite
set up to the time `0`, that of a half line and another finite set from the time `1` on, and compact
in between.  If on these half lines the time, times a sign of each point, is a coordinate of an
orientation, the signs of the two finite sets have the same sum.

## Main results

* `FloerAnalysis.GLUB.finsum_sign_eq_of_cylinders`: the equality of the two sums.
-/

open Set Filter Topology

noncomputable section

namespace FloerAnalysis.GLUB

/-- **The signs at two cylindrical ends have the same sum.** -/
theorem finsum_sign_eq_of_cylinders {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] {M : Set (ℝ × Y)} {S S' : Set Y} (hS : S.Finite) (hS' : S'.Finite)
    (h₀ : ∀ τ ≤ 0, ∀ u, (τ, u) ∈ M ↔ u ∈ S) (h₁ : ∀ τ, 1 ≤ τ → ∀ u, (τ, u) ∈ M ↔ u ∈ S')
    (hM : ∀ a : M, ∃ Φ : OpenPartialHomeomorph M ℝ, a ∈ Φ.source)
    (hc : IsCompact {a : M | a.1.1 ∈ Icc (-1 : ℝ) 2}) {C : Set (Set M × (M → ℝ))}
    (hC : IsOrientingFamily C) {σ σ' : Y → ℤ} (hσ : ∀ u ∈ S, σ u = 1 ∨ σ u = -1)
    (hσ' : ∀ u ∈ S', σ' u = 1 ∨ σ' u = -1)
    (hC₀ : ∀ a : M, a.1.1 < 0 → ∃ U, a ∈ U ∧ (U, fun b : M => (σ a.1.2 : ℝ) * b.1.1) ∈ C)
    (hC₁ : ∀ a : M, 1 < a.1.1 → ∃ U, a ∈ U ∧ (U, fun b : M => (σ' a.1.2 : ℝ) * b.1.1) ∈ C) :
    ∑ᶠ u ∈ S, σ u = ∑ᶠ u ∈ S', σ' u := by
  have := hS.to_subtype
  have := hS'.to_subtype
  have hτ : Continuous fun a : M => a.1.1 := continuous_fst.comp continuous_subtype_val
  let e : S ⊕ S' → ℝ → M := Sum.elim
    (fun u t => ⟨(min (-t) 0, u.1), (h₀ _ (min_le_right _ _) _).2 u.2⟩)
    fun u t => ⟨(max (1 + t) 1, u.1), (h₁ _ (le_max_right _ _) _).2 u.2⟩
  have hel : ∀ u t, 0 < t → (e (.inl u) t).1 = (-t, u.1) := fun u t ht =>
    Prod.ext (min_eq_left (by linarith)) rfl
  have her : ∀ u t, 0 < t → (e (.inr u) t).1 = (1 + t, u.1) := fun u t ht =>
    Prod.ext (max_eq_left (by linarith)) rfl
  have hcont : ∀ i, Continuous (e i) := by
    rintro (u | u)
    · exact Continuous.subtype_mk ((continuous_neg.min continuous_const).prodMk continuous_const) _
    · exact Continuous.subtype_mk
        (((continuous_const.add continuous_id).max continuous_const).prodMk continuous_const) _
  have he : IsEndSystem e := by
    refine ⟨fun i => (hcont i).continuousOn, ?_, fun i => ?_, 1, one_pos, ?_⟩
    · rintro (u | u) (u' | u') s t hs ht hst <;> replace hst := congrArg Subtype.val hst
      · rw [hel u s hs, hel u' t ht] at hst
        obtain ⟨h1, h2⟩ := Prod.mk.inj hst
        exact ⟨congrArg _ (Subtype.ext h2), neg_injective h1⟩
      · rw [hel u s hs, her u' t ht] at hst
        linarith [(Prod.mk.inj hst).1]
      · rw [her u s hs, hel u' t ht] at hst
        linarith [(Prod.mk.inj hst).1]
      · rw [her u s hs, her u' t ht] at hst
        obtain ⟨h1, h2⟩ := Prod.mk.inj hst
        exact ⟨congrArg _ (Subtype.ext h2), add_left_cancel h1⟩
    · have h : Tendsto (fun t => (e i t).1.1) atTop (cocompact ℝ) := by
        rcases i with u | u
        · refine (tendsto_neg_atTop_atBot.congr' ?_).mono_right atBot_le_cocompact
          filter_upwards [eventually_gt_atTop 0] with t ht
          rw [hel u t ht]
        · refine ((tendsto_atTop_add_const_left _ 1 tendsto_id).congr' ?_).mono_right
            atTop_le_cocompact
          filter_upwards [eventually_gt_atTop 0] with t ht
          rw [her u t ht, id]
      have h' : Tendsto (e i) atTop (comap (fun a : M => a.1.1) (cocompact ℝ)) :=
        tendsto_comap_iff.2 h
      exact h'.mono_right (comap_cocompact_le hτ)
    · convert hc using 1
      ext a
      simp only [mem_compl_iff, mem_iUnion, not_exists, mem_image, mem_Ioi, not_and, mem_ofPred_eq,
        mem_Icc]
      refine ⟨fun h => ⟨not_lt.1 fun ha => ?_, not_lt.1 fun ha => ?_⟩, fun ha i t ht hta => ?_⟩
      · refine h (.inl ⟨a.1.2, (h₀ a.1.1 (by linarith) _).1 a.2⟩) (-a.1.1) (by linarith)
          (Subtype.ext ?_)
        rw [hel _ _ (by linarith), neg_neg]
      · refine h (.inr ⟨a.1.2, (h₁ a.1.1 (by linarith) _).1 a.2⟩) (a.1.1 - 1) (by linarith)
          (Subtype.ext ?_)
        rw [her _ _ (by linarith), add_sub_cancel]
      · subst hta
        rcases i with u | u
        · rw [hel u t (by linarith)] at ha
          linarith [ha.1]
        · rw [her u t (by linarith)] at ha
          linarith [ha.2]
  have hsum := he.sum_sign_eq_zero hM hC (σ := Sum.elim (fun u : S => -σ u) fun u : S' => σ' u) ?_
    fun i => (eventually_gt_atTop 0).mono fun t ht => ?_
  · have := Fintype.ofFinite S
    have := Fintype.ofFinite S'
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type] at hsum
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib] at hsum
    rw [← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype]
    linarith
  · rintro (u | u)
    · rcases hσ u u.2 with h | h <;> simp [h]
    · exact hσ' u u.2
  · rcases i with u | u
    · obtain ⟨U, hU, hUC⟩ := hC₀ (e (.inl u) t) (by rw [hel u t ht]; simpa)
      refine hC.isDirectedAt hUC hU (hcont _).continuousAt
        (by rcases hσ u u.2 with h | h <;> simp [h]) ht fun s hs s' hs' hss => ?_
      simp only [hel u s (by linarith [hs.1]), hel u s' (by linarith [hs'.1]), hel u t ht]
      rcases hσ u u.2 with h | h <;> simp [h, hss]
    · obtain ⟨U, hU, hUC⟩ := hC₁ (e (.inr u) t) (by rw [her u t ht]; simpa)
      refine hC.isDirectedAt hUC hU (hcont _).continuousAt (hσ' u u.2) ht fun s hs s' hs' hss => ?_
      simp only [her u s (by linarith [hs.1]), her u s' (by linarith [hs'.1]), her u t ht]
      rcases hσ' u u.2 with h | h <;> simp [h, hss]

end FloerAnalysis.GLUB

end
