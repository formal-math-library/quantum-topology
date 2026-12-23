/-
The curves of a side made transverse.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Curves
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.TransverseSystem
import Canon.Surface.HumphriesSystem

/-!
# The curves of a side made transverse

A Humphries pattern on one side of a curve, with a further curve beside the first one which
crosses the second once, is isotopic curve by curve to a transverse one on that side, in which the
first curve and the further one still separate the curve cut along from the rest.

## Main results

* `BordismPresentation.Separating.exists_transverse_side`.
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff
open Surface (CrossOnce humphriesIndices humphriesMeets)

namespace BordismPresentation.Separating

/-- A connected set off a curve that meets one of two open parts of the complement lies in it. -/
theorem subset_of_meets {X : Type*} [TopologicalSpace X] {A B K W : Set X} (hA : IsOpen A)
    (hB : IsOpen B) (hAB : Disjoint A B) (hcov : A ∪ B = Kᶜ) (hW : IsPreconnected W)
    (hWK : Disjoint W K) (hne : (W ∩ A).Nonempty) : W ⊆ A :=
  hW.subset_left_of_subset_union hA hB hAB (hcov ▸ subset_compl_iff_disjoint_right.2 hWK) hne

variable {M : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) M.carrier}
  {A B : Set M.carrier} {a : ℕ}

/-- **The transverse side.** -/
theorem exists_transverse_side (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcov : A ∪ B = γ.rangeᶜ) (ha : 1 ≤ a) (c : ℕ → SimpleClosedCurve (𝓡 2) M.carrier)
    (y : SimpleClosedCurve (𝓡 2) M.carrier) (hc : ∀ i ∈ humphriesIndices a, (c i).range ⊆ A)
    (hy : y.range ⊆ A)
    (hcross : ∀ i ∈ humphriesIndices a, ∀ j ∈ humphriesIndices a, humphriesMeets i j →
      CrossOnce (c i).range (c j).range)
    (hdisj : ∀ i ∈ humphriesIndices a, ∀ j ∈ humphriesIndices a, i ≠ j → ¬ humphriesMeets i j →
      Disjoint (c i).range (c j).range)
    (hy2 : CrossOnce y.range (c 2).range)
    (hyd : ∀ i ∈ humphriesIndices a, i ≠ 2 → Disjoint y.range (c i).range)
    (hsep : 2 ≤ a → ∀ W : Set M.carrier, IsPreconnected W → (W ∩ γ.range).Nonempty →
      ∀ i ∈ humphriesIndices a, i ≠ 1 → i ≠ 2 → (W ∩ (c i).range).Nonempty →
        (W ∩ ((c 1).range ∪ y.range)).Nonempty) :
    ∃ (c' : ℕ → SimpleClosedCurve (𝓡 2) M.carrier) (y' : SimpleClosedCurve (𝓡 2) M.carrier),
      (∀ i, (c' i).curveClass = (c i).curveClass) ∧ y'.curveClass = y.curveClass ∧
      (∀ i ∈ humphriesIndices a, (c' i).range ⊆ A) ∧ y'.range ⊆ A ∧
      (∀ i ∈ humphriesIndices a, ∀ j ∈ humphriesIndices a, humphriesMeets i j →
        (c' i).IsTransverse (c' j) ∧ ((c' i).range ∩ (c' j).range).ncard = 1) ∧
      (∀ i ∈ humphriesIndices a, ∀ j ∈ humphriesIndices a, i ≠ j → ¬ humphriesMeets i j →
        Disjoint (c' i).range (c' j).range) ∧
      y'.IsTransverse (c' 2) ∧ (y'.range ∩ (c' 2).range).ncard = 1 ∧
      (∀ i, 1 ≤ i → i ≤ 2 * a → i ≠ 2 → Disjoint y'.range (c' i).range) ∧
      (2 ≤ a → ∀ W : Set M.carrier, IsPreconnected W → (W ∩ γ.range).Nonempty →
        (W ∩ (c' 3).range).Nonempty → (W ∩ ((c' 1).range ∪ y'.range)).Nonempty) := by
  classical
  have hidx : ∀ i, 1 ≤ i → i ≤ 2 * a → i ∈ humphriesIndices a := fun i h1 h2 => by
    unfold humphriesIndices; split <;> simp <;> omega
  have hle : ∀ i ∈ humphriesIndices a, i ≤ 2 * a ∧ (i = 0 → 2 ≤ a) := fun i hi => by
    unfold humphriesIndices at hi; split at hi <;> simp at hi <;> omega
  let R : ℕ ⊕ Bool → ℕ ⊕ Bool → Prop
    | .inl i, .inl j => humphriesMeets i j
    | .inl i, .inr b => b = true ∧ i = 2
    | .inr b, .inl i => b = true ∧ i = 2
    | .inr _, .inr _ => False
  let c₀ : ℕ ⊕ Bool → SimpleClosedCurve (𝓡 2) M.carrier :=
    Sum.elim c fun b => if b then y else γ
  let s : Finset (ℕ ⊕ Bool) := (humphriesIndices a).disjSum Finset.univ
  have hs : ∀ {i}, Sum.inl i ∈ s ↔ i ∈ humphriesIndices a := fun {i} => Finset.inl_mem_disjSum
  have hs' : ∀ b, Sum.inr b ∈ s := fun b => Finset.inr_mem_disjSum.2 (Finset.mem_univ b)
  have hoff : ∀ {P : Set M.carrier}, P ⊆ A → Disjoint P γ.range := fun h =>
    subset_compl_iff_disjoint_right.1 (h.trans (hcov ▸ subset_union_left))
  have hsymm : ∀ i j, R i j → R j i := by
    rintro (i | b) (j | b') h
    · show humphriesMeets j i
      change humphriesMeets i j at h
      unfold humphriesMeets at h ⊢; omega
    all_goals exact h
  have hpat : HasPattern s R c₀ := by
    refine ⟨?_, ?_⟩
    · rintro (i | b) hi (j | b') hj h
      · exact hcross i (hs.1 hi) j (hs.1 hj) h
      · obtain ⟨rfl, rfl⟩ := h
        exact hy2.symm
      · obtain ⟨rfl, rfl⟩ := h
        exact hy2
      · exact h.elim
    · rintro (i | (_ | _)) hi (j | (_ | _)) hj hne h
      · exact hdisj i (hs.1 hi) j (hs.1 hj) (fun e => hne (congrArg _ e)) h
      · exact hoff (hc i (hs.1 hi))
      · exact (hyd i (hs.1 hi) fun e => h ⟨rfl, e⟩).symm
      · exact (hoff (hc j (hs.1 hj))).symm
      · exact absurd rfl hne
      · exact (hoff hy).symm
      · exact hyd j (hs.1 hj) fun e => h ⟨rfl, e⟩
      · exact hoff hy
      · exact absurd rfl hne
  -- what a step keeps
  let P : (ℕ ⊕ Bool → SimpleClosedCurve (𝓡 2) M.carrier) → Prop := fun d =>
    (d (.inr false)).range = γ.range ∧ (∀ k ∈ s, k ≠ .inr false → (d k).range ⊆ A) ∧
      (2 ≤ a → ∀ W : Set M.carrier, IsPreconnected W → (W ∩ γ.range).Nonempty →
        ∀ i ∈ humphriesIndices a, i ≠ 1 → i ≠ 2 → (W ∩ (d (.inl i)).range).Nonempty →
          (W ∩ ((d (.inl 1)).range ∪ (d (.inr true)).range)).Nonempty)
  have hP : P c₀ := by
    refine ⟨rfl, ?_, hsep⟩
    rintro (i | (_ | _)) hk hne
    · exact hc i (hs.1 hk)
    · exact absurd rfl hne
    · exact hy
  obtain ⟨d, hiso, hpat', ⟨hγ, hsub, hsep'⟩, hT⟩ := exists_isTransverse_of_stable M.orientation
    hsymm (by rintro (i | b) h <;> simp only [R, humphriesMeets] at h; omega)
    (by rintro (i | b) (j | b') (k | b'') h₁ h₂ h₃ <;>
          simp only [R, humphriesMeets] at h₁ h₂ h₃ <;> omega)
    hpat hP fun d₁ d₂ ⟨h₁γ, h₁A, h₁W⟩ i hi j hj hij heq φ hφ hφi hd₂ => by
      have hiγ : i ≠ .inr false := by rintro rfl; rcases j with j | j <;> simp [R] at hij
      have hjγ : j ≠ .inr false := by rintro rfl; rcases i with i | i <;> simp [R] at hij
      have hji : j ≠ i := fun h => by
        subst h; rcases j with j | j <;> simp [R, humphriesMeets] at hij; omega
      have hγ₂ : (d₂ (.inr false)).range = γ.range := by rw [heq _ hiγ.symm, h₁γ]
      refine ⟨hγ₂, fun k hk hkγ => ?_, fun h2a W hW hWγ l hl hl1 hl2 hWl => ?_⟩
      · rcases eq_or_ne k i with rfl | hki
        swap
        · rw [heq k hki]; exact h₁A k hk hkγ
        refine subset_of_meets hA hB hAB hcov
          (isPreconnected_range (d₂ k).contMDiff_toFun.continuous) ?_ ?_
        · rw [← hγ₂]
          exact hd₂.disjoint k hk _ (hs' false) hkγ
            (by rcases k with k | k <;> simp [R])
        · obtain ⟨x, hx⟩ : ((d₂ k).range ∩ (d₂ j).range).Nonempty := by
            obtain ⟨ψ, -, hψ, -⟩ := hd₂.crossOnce k hk j hj hij
            exact hψ ▸ singleton_nonempty _
          exact ⟨x, hx.1, h₁A j hj hjγ (heq j hji ▸ hx.2)⟩
      by_cases hi1 : i = .inl 1 ∨ i = .inr true
      · -- a parallel moves, the rest is fixed
        have hj2 : j = .inl 2 := by
          rcases hi1 with rfl | rfl <;> rcases j with j | j <;> simp [R, humphriesMeets] at hij <;>
            (obtain rfl : j = 2 := by omega
             rfl)
        subst hj2
        have hfix : ∀ k ∈ s, k ≠ i → k ≠ .inl 2 → φ '' (d₂ k).range = (d₂ k).range :=
          fun k hk h h' => by rw [heq k h]; exact hφ k hk h h'
        have hli : Sum.inl l ≠ i := by rintro rfl; simp at hi1; exact hl1 hi1
        have hpull : ∀ {Q : Set M.carrier}, φ '' Q = Q → (W ∩ Q).Nonempty →
            (φ.symm '' W ∩ Q).Nonempty := fun {Q} hQ ⟨x, hxW, hxQ⟩ => by
          rw [← hQ] at hxQ
          obtain ⟨z, hz, rfl⟩ := hxQ
          exact ⟨z, ⟨_, hxW, φ.symm_apply_apply z⟩, hz⟩
        obtain ⟨x, ⟨w, hw, rfl⟩, hxu⟩ := h₁W h2a (φ.symm '' W)
          (hW.image _ φ.symm.continuous.continuousOn)
          (hpull (hγ₂ ▸ hfix _ (hs' false) hiγ.symm (by simp)) hWγ) l hl hl1 hl2
          (heq _ hli ▸ hpull (hfix _ (hs.2 hl) hli (by simpa using hl2)) hWl)
        refine ⟨w, hw, ?_⟩
        have hmv : ∀ k ∈ s, k ≠ .inl 2 → φ '' (d₁ k).range = (d₂ k).range := fun k hk h' => by
          rcases eq_or_ne k i with rfl | h
          · exact hφi
          · rw [heq k h]; exact hφ k hk h h'
        rw [← hmv (.inl 1) (hs.2 (hidx 1 le_rfl (by omega))) (by simp),
          ← hmv (.inr true) (hs' true) (by simp), ← image_union]
        exact ⟨_, hxu, φ.apply_symm_apply w⟩
      -- the parallels stay
      rw [not_or] at hi1
      rw [heq _ (Ne.symm hi1.1), heq _ (Ne.symm hi1.2)]
      rcases eq_or_ne (Sum.inl l) i with rfl | hli
      swap
      · exact h₁W h2a W hW hWγ l hl hl1 hl2 (heq _ hli ▸ hWl)
      -- the moved curve with a neighbour
      obtain ⟨k, hk, hk1, hk2, hlk⟩ : ∃ k ∈ humphriesIndices a, k ≠ 1 ∧ k ≠ 2 ∧
          humphriesMeets l k := by
        have := hle l hl
        rcases (show l = 0 ∨ l = 3 ∨ 4 ≤ l by omega) with h | h | h
        · exact ⟨4, hidx 4 (by omega) (by omega), by omega, by omega, by
            unfold humphriesMeets; omega⟩
        · exact ⟨4, hidx 4 (by omega) (by omega), by omega, by omega, by
            unfold humphriesMeets; omega⟩
        · exact ⟨l - 1, hidx _ (by omega) (by omega), by omega, by omega, by
            unfold humphriesMeets; omega⟩
      have hkl : Sum.inl k ≠ Sum.inl (β := Bool) l := by
        simp only [ne_eq, Sum.inl.injEq]
        unfold humphriesMeets at hlk; omega
      obtain ⟨z, hzW, hzl⟩ := hWl
      obtain ⟨x, hx⟩ : ((d₂ (.inl l)).range ∩ (d₂ (.inl k)).range).Nonempty := by
        obtain ⟨ψ, -, hψ, -⟩ := hd₂.crossOnce _ (hs.2 hl) _ (hs.2 hk)
          (show R (.inl l) (.inl k) from hlk)
        exact hψ ▸ singleton_nonempty _
      obtain ⟨w, hw, hwu⟩ := h₁W h2a (W ∪ (d₂ (.inl l)).range)
        (hW.union z hzW hzl (isPreconnected_range (d₂ (.inl l)).contMDiff_toFun.continuous))
        (hWγ.mono (inter_subset_inter_left _ subset_union_left)) k hk hk1 hk2
        ⟨x, .inr hx.1, heq _ hkl ▸ hx.2⟩
      refine ⟨w, hw.resolve_right fun hwl => ?_, hwu⟩
      rcases hwu with hwu | hwu
      · refine disjoint_left.1 (hd₂.disjoint _ (hs.2 hl) _ (hs.2 (hidx 1 le_rfl (by omega)))
          hi1.1 ?_) hwl (heq _ (Ne.symm hi1.1) ▸ hwu)
        show ¬ humphriesMeets l 1
        unfold humphriesMeets; omega
      · exact disjoint_left.1 (hd₂.disjoint _ (hs.2 hl) _ (hs' true) (by simp)
          (fun h => hl2 h.2)) hwl (heq _ (Ne.symm hi1.2) ▸ hwu)
  -- the system
  have hclass : ∀ k, (d k).curveClass = (c₀ k).curveClass := fun k => by
    obtain ⟨h, hh, hr⟩ := hiso k
    exact ((c₀ k).curveClass_eq_of_image hh.isCompactlyIsotopicToId hr.symm).symm
  have hone : ∀ i ∈ s, ∀ j ∈ s, R i j →
      (d i).IsTransverse (d j) ∧ ((d i).range ∩ (d j).range).ncard = 1 := fun i hi j hj h => by
    refine ⟨hT i hi j hj h, ?_⟩
    rw [Set.ncard_def, (hpat'.crossOnce i hi j hj h).encard_inter]
    rfl
  have h2 := hs.2 (hidx 2 (by omega) (by omega))
  refine ⟨fun i => d (.inl i), d (.inr true), fun i => hclass _, hclass _,
    fun i hi => hsub _ (hs.2 hi) (by simp), hsub _ (hs' true) (by simp),
    fun i hi j hj h => hone _ (hs.2 hi) _ (hs.2 hj) h,
    fun i hi j hj hne h => hpat'.disjoint _ (hs.2 hi) _ (hs.2 hj) (by simpa using hne) h,
    (hone _ (hs' true) _ h2 ⟨rfl, rfl⟩).1, (hone _ (hs' true) _ h2 ⟨rfl, rfl⟩).2,
    fun i h1 h2 hi => hpat'.disjoint _ (hs' true) _ (hs.2 (hidx i h1 h2)) (by simp)
      (fun h => hi h.2),
    fun h2a W hW hWγ hW3 => hsep' h2a W hW hWγ 3 (hidx 3 (by omega) (by omega)) (by omega)
      (by omega) hW3⟩

end BordismPresentation.Separating
