/-
Existence of the flow of interactions.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Exists

/-!
# Existence of the flow of interactions

The flow of an interaction whose coefficients have compact support is found one rank after another:
the right hand side at a coefficient is a polynomial in the time whose values are such
coefficients, and it has a primitive of the same kind.  On a compact manifold every interaction has
compact supports, so there the renormalisation group flow of every interaction exists, for every
difference of propagators.

## Main results

* `BVTheory.exists_interactionPath`: the path of the flow from an interaction with compact supports.
* `BVTheory.exists_isRGFlow`: its end point.
* `BVTheory.exists_isRGFlow_of_compactSpace`: the case of a compact manifold.
-/

open scoped Manifold ContDiff
open Set Finset Polynomial

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {P : Kernel E 2}

/-- The coefficients that vanish for every interaction. -/
def IsAbsentTerm (i m : ℕ) : Prop := m = 0 ∨ i = 0 ∧ m < 3

/-- They vanish. -/
theorem IsInteraction.eq_zero_of_isAbsentTerm {A : Series E} (hA : IsInteraction A) {i m : ℕ}
    (h : IsAbsentTerm i m) : A i m = 0 := by
  rcases h with rfl | ⟨rfl, h⟩
  exacts [hA.apply_zero i, hA.apply_of_lt m h]

/-- A series of symmetric functionals of degree `0` with compact support, without the coefficients
that vanish for every interaction, is an interaction. -/
theorem isInteraction_of_mem [T2Space M] [IsManifold (𝓡 n) ∞ M] {A : Series E}
    (hA : ∀ i m, A i m ∈ observableTerms E m univ 0) (h : ∀ i m, IsAbsentTerm i m → A i m = 0) :
    IsInteraction A where
  isDistribution i k := (hA i k).1
  isSymmetric i k := (hA i k).2.2.1
  isOfDegree i k := (hA i k).2.2.2
  hasProperSupport i k := (observableTerms_proper (hA i k)).2
  apply_zero i := h i 0 (.inl rfl)
  apply_of_lt k hk := h 0 k (.inr ⟨rfl, hk⟩)

/-- The right hand side of the flow at a coefficient sees only coefficients of lower rank. -/
theorem flowField_congr {A A' : Series E} (hA : IsInteraction A) (hA' : IsInteraction A')
    {i m : ℕ} (h : ∀ j l, seriesRank (j, l) < seriesRank (i, m) → A j l = A' j l) :
    flowField P A i m = flowField P A' i m := by
  rw [flowField, flowField, hbarShift_congr h, seriesCross_congr₂ hA hA' hA'
    (fun j l hj => h j l (seriesRank_lt_of_weight_lt hj))
    fun j l hj => h j l (seriesRank_lt_of_weight_lt hj)]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- The right hand side of the flow on an interaction that is polynomial in the time in the
coefficients of lower rank. -/
theorem exists_flowField_pow_sum (hP : IsContractionKernel P) {γ : ℝ → Series E}
    (hγ : ∀ t, IsInteraction (γ t)) {i m : ℕ} (hm : 0 < m)
    (hlow : ∀ j l, seriesRank (j, l) < seriesRank (i, m) → ∃ (D : ℕ) (R : ℕ → Functional E l),
      (∀ k, R k ∈ observableTerms E l univ 0) ∧ (IsAbsentTerm j l → ∀ k, R k = 0) ∧
        ∀ t, γ t j l = ∑ k ∈ range D, t ^ k • R k) :
    ∃ (D : ℕ) (R : ℕ → Functional E m), (∀ k, R k ∈ observableTerms E m univ 0) ∧
      ∀ t w, IsTestKernel w → flowField P (γ t) i m w = (∑ k ∈ range D, t ^ k • R k) w := by
  classical
  choose! D R hR hR0 hγR using hlow
  set D₀ := (weightIndices (2 * i + m)).sup fun b => D b.1 b.2
  let As : ℕ → Series E := fun k j l =>
    if seriesRank (j, l) < seriesRank (i, m) ∧ k < D j l then R j l k else 0
  have hAs : ∀ k j l, As k j l ∈ observableTerms E l univ 0 := fun k j l => by
    by_cases h : seriesRank (j, l) < seriesRank (i, m) ∧ k < D j l
    · simp only [As, if_pos h]
      exact hR j l h.1 k
    · simp only [As, if_neg h]
      exact zero_mem _
  have hAsi : ∀ k, IsInteraction (As k) := fun k => isInteraction_of_mem (hAs k) fun j l h => by
    by_cases h' : seriesRank (j, l) < seriesRank (i, m) ∧ k < D j l
    · simp only [As, if_pos h']
      exact hR0 j l h'.1 h k
    · simp only [As, if_neg h']
  have hsumA : ∀ t j l, seriesRank (j, l) < seriesRank (i, m) → ∀ s,
      γ t j l s = ∑ k ∈ range D₀, t ^ k * As k j l s := fun t j l h s => by
    have hle : D j l ≤ D₀ := Finset.le_sup (f := fun b : ℕ × ℕ => D b.1 b.2)
      (mem_weightIndices (b := (j, l)) (by
        rcases seriesRank_lt_iff.1 h with h | h <;> simp only at h ⊢ <;> omega))
    rw [hγR j l h t, Finset.sum_apply,
      ← Finset.sum_subset (Finset.range_subset_range.2 hle) fun k _ hk => by
        simp [As, Finset.mem_range.not.1 hk]]
    exact Finset.sum_congr rfl fun k hk => by simp [As, h, Finset.mem_range.1 hk]
  let H : ℕ → Functional E m := fun k => onSmooth (hbarShift (fun _ => contract P) (As k) i m)
  let Q : ℕ ⊕ ℕ × ℕ → ℝ[X] := Sum.elim (fun k => X ^ k) fun p => X ^ (p.1 + p.2)
  let G : ℕ ⊕ ℕ × ℕ → Functional E m :=
    Sum.elim H fun p => (1 / 2 : ℝ) • (flowOperator P (As p.1) (As p.2) i m - H p.2)
  obtain ⟨D', R', hR', hsum⟩ := exists_pow_sum (observableTerms E m univ 0)
    ((range D₀).disjSum (range D₀ ×ˢ range D₀)) Q (G := G) (by
      rintro (k | p) -
      exacts [onSmooth_hbarShift_contract_mem hP (hAs k) i m,
        Submodule.smul_mem _ _ (sub_mem (flowOperator_mem hP (hAsi _) (hAs _) i m)
          (onSmooth_hbarShift_contract_mem hP (hAs _) i m))])
  refine ⟨D', R', hR', fun t w hw => ?_⟩
  rw [← hsum t, flowField_eq_sum hP (hγ t) (t := range D₀) (c := fun k => t ^ k) (As := As)
    (fun k _ => hAsi k) hm (fun j l h s _ => hsumA t j l h s) hw, Finset.sum_disjSum]
  simp only [Q, G, H, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.sub_apply, eval_pow, eval_X, flowOperator, onSmooth_apply _ hw.1,
    Finset.sum_product, add_sub_cancel_left, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The flow of interactions exists** from every interaction with compact supports. -/
theorem exists_interactionPath (hP : IsContractionKernel P) {A : Series E} (hA : IsInteraction A)
    (hAc : ∀ i m, A i m ∈ observableTerms E m univ 0) :
    ∃ γ : ℝ → Series E, γ 0 = A ∧ (∀ t, IsInteraction (γ t)) ∧
      (∀ t i m, γ t i m ∈ observableTerms E m univ 0) ∧
      ∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
        HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t := by
  classical
  let Good : (ℝ → Series E) → ℕ → ℕ → Prop := fun γ i m =>
    (∃ (D : ℕ) (R : ℕ → Functional E m), (∀ k, R k ∈ observableTerms E m univ 0) ∧
      (IsAbsentTerm i m → ∀ k, R k = 0) ∧ ∀ t, γ t i m = ∑ k ∈ range D, t ^ k • R k) ∧
    (0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (flowField P (γ t) i m w) t)
  let Inv : ℕ → (ℝ → Series E) → Prop := fun N γ =>
    γ 0 = A ∧ (∀ t, IsInteraction (γ t)) ∧ (∀ t i m, γ t i m ∈ observableTerms E m univ 0) ∧
      ∀ i m, seriesRank (i, m) < N → Good γ i m
  have hstep : ∀ N γ, Inv N γ → ∃ γ', Inv (N + 1) γ' ∧
      ∀ i m, seriesRank (i, m) < N → ∀ t, γ' t i m = γ t i m := by
    rintro N γ ⟨h0, hint, hmem, hgood⟩
    by_cases hN : ∃ i m, seriesRank (i, m) = N
    swap
    · exact ⟨γ, ⟨h0, hint, hmem, fun i m h => hgood i m (lt_of_le_of_ne (Nat.lt_succ_iff.1 h)
        fun h' => hN ⟨i, m, h'⟩)⟩, fun _ _ _ _ => rfl⟩
    obtain ⟨i, m, rfl⟩ := hN
    by_cases habs : IsAbsentTerm i m
    · refine ⟨γ, ⟨h0, hint, hmem, fun j l h => ?_⟩, fun _ _ _ _ => rfl⟩
      rcases (Nat.lt_succ_iff.1 h).lt_or_eq with h' | h'
      · exact hgood j l h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ seriesRank_injective h'
      refine ⟨⟨0, 0, fun _ => zero_mem _, fun _ _ => rfl, fun t => by
        simp [(hint t).eq_zero_of_isAbsentTerm habs]⟩, fun hl w hw t => ?_⟩
      obtain ⟨rfl, hl3⟩ := habs.resolve_left hl.ne'
      have hz : flowField P (γ t) 0 l w = 0 := by
        rw [flowField, onSmooth_apply _ hw.1, seriesCross_eq_zero (hint t) fun j' l' h => ?_]
        · simp [hbarShift]
        · obtain rfl : j' = 0 := by omega
          exact (hint t).apply_of_lt l' (by omega)
      simp only [hz, fun t => (hint t).apply_of_lt l hl3, Pi.zero_apply]
      exact hasDerivAt_const t 0
    have hm : 0 < m := Nat.pos_of_ne_zero fun h => habs (.inl h)
    obtain ⟨D, R, hR, hrhs⟩ :=
      exists_flowField_pow_sum hP hint hm fun j l h => (hgood j l h).1
    obtain ⟨F, hF0, hFmem, hFpol, hFd⟩ :=
      exists_pow_sum_primitive (observableTerms E m univ 0) (hAc i m) D hR
    let γ' : ℝ → Series E := fun t =>
      Function.update (γ t) i (Function.update (γ t i) m (F t))
    have hsame : ∀ t, γ' t i m = F t := fun t => by simp [γ']
    have hne : ∀ j l, (j, l) ≠ (i, m) → ∀ t, γ' t j l = γ t j l := fun j l h t => by
      rcases eq_or_ne j i with rfl | hj
      · have hl : l ≠ m := fun hl => h (hl ▸ rfl)
        simp [γ', hl]
      · simp [γ', hj]
    have hmem' : ∀ t j l, γ' t j l ∈ observableTerms E l univ 0 := fun t j l => by
      by_cases h : (j, l) = (i, m)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
        rw [hsame]
        exact hFmem t
      · rw [hne j l h]
        exact hmem t j l
    have hint' : ∀ t, IsInteraction (γ' t) := fun t => isInteraction_of_mem (hmem' t)
      fun j l h => by
        rw [hne j l fun he => habs (by obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ he; exact h)]
        exact (hint t).eq_zero_of_isAbsentTerm h
    have hop : ∀ j l, seriesRank (j, l) ≤ seriesRank (i, m) → ∀ t,
        flowField P (γ' t) j l = flowField P (γ t) j l := fun j l hjl t =>
      flowField_congr (hint' t) (hint t) fun j' l' h => hne j' l' (fun he => by
        rw [he] at h
        omega) t
    refine ⟨γ', ⟨?_, hint', hmem', fun j l h => ?_⟩, fun j l h t =>
      hne j l (fun he => by rw [he] at h; omega) t⟩
    · funext j l
      by_cases h : (j, l) = (i, m)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
        rw [hsame, hF0]
      · rw [hne j l h, h0]
    · rcases (Nat.lt_succ_iff.1 h).lt_or_eq with h' | h'
      · obtain ⟨⟨D₁, R₁, hR₁, hR₀, he⟩, hd⟩ := hgood j l h'
        have hne' : (j, l) ≠ (i, m) := fun he => by rw [he] at h'; omega
        refine ⟨⟨D₁, R₁, hR₁, hR₀, fun t => (hne j l hne' t).trans (he t)⟩, fun hl w hw t => ?_⟩
        simp only [hne j l hne', hop j l h'.le]
        exact hd hl w hw t
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ seriesRank_injective h'
        obtain ⟨D₁, R₁, hR₁, he⟩ := hFpol
        refine ⟨⟨D₁, R₁, hR₁, fun h => absurd h habs, fun t => (hsame t).trans (he t)⟩,
          fun _ w hw t => ?_⟩
        simp only [hsame, hop j l le_rfl, hrhs t w hw]
        exact hFd w t
  choose next hnext hkeep using hstep
  let seq : (N : ℕ) → {γ : ℝ → Series E // Inv N γ} := fun N =>
    Nat.rec ⟨fun _ => A, rfl, fun _ => hA, fun _ => hAc,
        fun i m h => absurd h (Nat.not_lt_zero _)⟩
      (fun N γ => ⟨next N γ.1 γ.2, hnext N γ.1 γ.2⟩) N
  have hseq : ∀ i m N, seriesRank (i, m) < N → ∀ t,
      (seq (seriesRank (i, m) + 1)).1 t i m = (seq N).1 t i m := fun i m N h t => by
    induction N with
    | zero => omega
    | succ N ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact (ih h).trans (hkeep N (seq N).1 (seq N).2 i m h t).symm
      · rfl
  have hmem : ∀ t i m, (seq (seriesRank (i, m) + 1)).1 t i m ∈ observableTerms E m univ 0 :=
    fun t i m => (seq _).2.2.2.1 t i m
  have hint : ∀ t, IsInteraction fun i m => (seq (seriesRank (i, m) + 1)).1 t i m := fun t =>
    isInteraction_of_mem (hmem t) fun i m h => ((seq _).2.2.1 t).eq_zero_of_isAbsentTerm h
  refine ⟨fun t i m => (seq (seriesRank (i, m) + 1)).1 t i m, funext fun i => funext fun m =>
    congrFun (congrFun (seq _).2.1 i) m, hint, hmem, fun i m hm w hw t => ?_⟩
  have hd := ((seq (seriesRank (i, m) + 1)).2.2.2.2 i m (Nat.lt_succ_self _)).2 hm w hw t
  rw [flowField_congr ((seq (seriesRank (i, m) + 1)).2.2.1 t) (hint t)
      fun j l h => (hseq j l _ (Nat.lt_succ_of_lt h) t).symm,
    flowField, onSmooth_apply _ hw.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd
  exact hd

/-- **The renormalisation group flow exists** from every interaction with compact supports, and its
end point has compact supports. -/
theorem exists_isRGFlow (hP : IsContractionKernel P) {A : Series E} (hA : IsInteraction A)
    (hAc : ∀ i m, HasCompactSupportIn (A i m) univ) :
    ∃ B : Series E, IsRGFlow P A B ∧ ∀ i m, HasCompactSupportIn (B i m) univ := by
  obtain ⟨γ, h0, hint, hmem, hd⟩ := exists_interactionPath hP hA fun i m =>
    ⟨hA.isDistribution i m, hAc i m, hA.isSymmetric i m, hA.isOfDegree i m⟩
  exact ⟨γ 1, ⟨γ, h0, rfl, hint, hd⟩, fun i m => (hmem 1 i m).2.1⟩

/-- **On a compact manifold the renormalisation group flow exists** from every interaction. -/
theorem exists_isRGFlow_of_compactSpace [CompactSpace M] (hP : IsContractionKernel P)
    {A : Series E} (hA : IsInteraction A) : ∃ B : Series E, IsRGFlow P A B := by
  obtain ⟨B, hB, -⟩ := exists_isRGFlow hP hA fun i m =>
    ⟨univ, subset_univ _, isCompact_univ, fun _ _ _ _ => mem_univ _⟩
  exact ⟨B, hB⟩

end BVTheory
