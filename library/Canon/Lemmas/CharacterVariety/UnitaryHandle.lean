/-
Unitary solutions of a relation with a handle are dense among the solutions whose handle does
not commute.
-/
import Canon.Lemmas.CharacterVariety.UnitaryChartParity
import Canon.Lemmas.CharacterVariety.UnitaryChartReach

/-!
# Density of the unitary solutions of a relation with a handle

Let `R₁ [A, B] R₂ = 1` be a relation between matrices of `SL₂(ℂ)` in which the letters `A` and
`B` of the handle do not occur in the words `R₁` and `R₂`.  A linear combination of traces of
words which vanishes at the solutions in `SU(2)` vanishes at every solution whose handle
`(A, B)` does not commute (`CharacterVariety.sum_trace_listMatrix_eq_zero_of_not_commute`).

The words are sorted by the parities of the numbers of letters `A` and `B`
(`CharacterVariety.sum_filter_trace_listMatrix_eq_zero_of_unitary`: changing the sign of `A` or
of `B` keeps the unitary solutions).  For words of the same parities, the combination of
traces, taken at the chart of the handle and multiplied by powers of the determinants of its
two matrices, is a function of the parameters of the chart which is holomorphic along families
and vanishes at the unitary parameters (`CharacterVariety.exists_unitary_handleChart_eq`), hence
everywhere (`CharacterVariety.mem_unitaryClosure`); and every solution with a handle that does
not commute is a value of the chart, up to multiples of the two matrices of the handle
(`CharacterVariety.exists_handleChart_eq`).
-/

open Matrix

namespace CharacterVariety

variable {α : Type*} [DecidableEq α]

/-- **The chart of a handle, for words of the same parities.**  A linear combination of traces
of words, all with the same parity of the number of letters `a₀` and the same parity of the
number of letters `b₀`, which vanishes at the unitary solutions of `R₁ [A, B] R₂ = 1` vanishes
at every solution in `SL₂(ℂ)` whose handle does not commute. -/
theorem sum_trace_listMatrix_eq_zero_of_letterCount {a₀ b₀ : α} (hab : a₀ ≠ b₀)
    (R₁ R₂ : List (α × Bool))
    (hR₁ : ∀ p ∈ R₁, p.1 ≠ a₀ ∧ p.1 ≠ b₀) (hR₂ : ∀ p ∈ R₂, p.1 ≠ a₀ ∧ p.1 ≠ b₀)
    {K : Type*} (S : Finset K) (c : K → ℂ) (L : K → List (α × Bool)) (m n : K → ℕ) {d₂ d₁ : ℕ}
    (hm : ∀ k ∈ S, letterCount a₀ (L k) + 2 * (m k + 1) = d₂)
    (hn : ∀ k ∈ S, letterCount b₀ (L k) + 2 * (n k + 1) = d₁)
    (hU : ∀ U : α → specialUnitaryGroup (Fin 2) ℂ,
      listMatrix (fun a => (U a).1) R₁ *
          ((U a₀).1 * (U b₀).1 * (U a₀).1.adjugate * (U b₀).1.adjugate) *
          listMatrix (fun a => (U a).1) R₂ = 1 →
      ∑ k ∈ S, c k * (listMatrix (fun a => (U a).1) (L k)).trace = 0)
    (X : α → SpecialLinearGroup (Fin 2) ℂ)
    (hX : listMatrix (fun a => (X a).1) R₁ *
        ((X a₀).1 * (X b₀).1 * (X a₀).1.adjugate * (X b₀).1.adjugate) *
        listMatrix (fun a => (X a).1) R₂ = 1)
    (hne : (X a₀).1 * (X b₀).1 ≠ (X b₀).1 * (X a₀).1) :
    ∑ k ∈ S, c k * (listMatrix (fun a => (X a).1) (L k)).trace = 0 := by
  obtain ⟨G, hG⟩ : ∃ G : (α ⊕ Fin 3 → SpecialLinearGroup (Fin 2) ℂ) → ℂ, ∀ y, G y =
      ∑ k ∈ S, c k *
        (listMatrix (handleChart a₀ b₀ R₁ R₂ (fun a => (y (Sum.inl a)).1)
          (fun j => (y (Sum.inr j)).1)) (L k)).trace *
        (handleChart a₀ b₀ R₁ R₂ (fun a => (y (Sum.inl a)).1)
          (fun j => (y (Sum.inr j)).1) a₀).det ^ (m k + 1) *
        (handleChart a₀ b₀ R₁ R₂ (fun a => (y (Sum.inl a)).1)
          (fun j => (y (Sum.inr j)).1) b₀).det ^ (n k + 1) := ⟨_, fun _ => rfl⟩
  have hol : IsHolomorphicAlong G := by
    intro g hg
    have hΨ : ∀ a, IsHolomorphicMatrix fun z =>
        handleChart a₀ b₀ R₁ R₂ (fun a => (g z (Sum.inl a)).1)
          (fun j => (g z (Sum.inr j)).1) a :=
      isHolomorphicMatrix_handleChart a₀ b₀ R₁ R₂ (fun a => hg (Sum.inl a))
        (fun j => hg (Sum.inr j))
    simp only [hG]
    refine Differentiable.fun_sum fun k _ => ?_
    exact (((differentiable_const _).mul
      (IsHolomorphicMatrix.listMatrix hΨ (L k)).trace).mul ((hΨ a₀).det.pow _)).mul
        ((hΨ b₀).det.pow _)
  have hunit : ∀ u : α ⊕ Fin 3 → specialUnitaryGroup (Fin 2) ℂ,
      G (fun i => specialUnitaryGroup.toSpecialLinearGroup (u i)) = 0 := by
    intro u
    rw [hG]
    simp only [specialUnitaryGroup.coe_toSpecialLinearGroup]
    by_cases ha : (handleChart a₀ b₀ R₁ R₂ (fun a => (u (Sum.inl a)).1)
        (fun j => (u (Sum.inr j)).1) a₀).det = 0
    · exact Finset.sum_eq_zero fun k _ => by
        rw [ha, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul]
    by_cases hb : (handleChart a₀ b₀ R₁ R₂ (fun a => (u (Sum.inl a)).1)
        (fun j => (u (Sum.inr j)).1) b₀).det = 0
    · exact Finset.sum_eq_zero fun k _ => by
        rw [hb, zero_pow (Nat.succ_ne_zero _), mul_zero]
    obtain ⟨U, s, t, hrel, hΨ⟩ := exists_unitary_handleChart_eq hab hR₁ hR₂
      (fun a => u (Sum.inl a)) (fun j => u (Sum.inr j)) ha hb
    have hUa : (U a₀).1.det = 1 := (mem_specialUnitaryGroup_iff.1 (U a₀).2).2
    have hUb : (U b₀).1.det = 1 := (mem_specialUnitaryGroup_iff.1 (U b₀).2).2
    have h := sum_trace_listMatrix_mul_det_pow hab S c L m n hm hn
      (Z := fun a => (U a).1) hUa hUb s t hΨ
    rw [h, hU U hrel, mul_zero]
  obtain ⟨P, s, t, hs, ht, hΨ⟩ := exists_handleChart_eq X hX hne
  have h0 := mem_unitaryClosure (Sum.elim X P) G hol hunit
  rw [hG] at h0
  simp only [Sum.elim_inl, Sum.elim_inr] at h0
  have h := sum_trace_listMatrix_mul_det_pow hab S c L m n hm hn
    (Z := fun a => (X a).1) (X a₀).2 (X b₀).2 s t hΨ
  rw [h] at h0
  exact (mul_eq_zero.1 h0).resolve_left (mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ ht))

/-- **The chart of a handle.**  A linear combination of traces of words which vanishes at the
unitary solutions of `R₁ [A, B] R₂ = 1` vanishes at every solution in `SL₂(ℂ)` whose handle
`(A, B)` does not commute. -/
theorem sum_trace_listMatrix_eq_zero_of_not_commute {a₀ b₀ : α}
    (hab : a₀ ≠ b₀) (R₁ R₂ : List (α × Bool))
    (hR₁ : ∀ p ∈ R₁, p.1 ≠ a₀ ∧ p.1 ≠ b₀) (hR₂ : ∀ p ∈ R₂, p.1 ≠ a₀ ∧ p.1 ≠ b₀)
    {K : Type*} [Fintype K] (c : K → ℂ) (L : K → List (α × Bool))
    (hU : ∀ U : α → specialUnitaryGroup (Fin 2) ℂ,
      listMatrix (fun a => (U a).1) R₁ *
          ((U a₀).1 * (U b₀).1 * (U a₀).1.adjugate * (U b₀).1.adjugate) *
          listMatrix (fun a => (U a).1) R₂ = 1 →
      ∑ k, c k * (listMatrix (fun a => (U a).1) (L k)).trace = 0)
    (X : α → SpecialLinearGroup (Fin 2) ℂ)
    (hX : listMatrix (fun a => (X a).1) R₁ *
        ((X a₀).1 * (X b₀).1 * (X a₀).1.adjugate * (X b₀).1.adjugate) *
        listMatrix (fun a => (X a).1) R₂ = 1)
    (hne : (X a₀).1 * (X b₀).1 ≠ (X b₀).1 * (X a₀).1) :
    ∑ k, c k * (listMatrix (fun a => (X a).1) (L k)).trace = 0 := by
  classical
  set N := ∑ k, (letterCount a₀ (L k) + letterCount b₀ (L k)) with hN
  have hle : ∀ k, letterCount a₀ (L k) + letterCount b₀ (L k) ≤ N := fun k =>
    Finset.single_le_sum (f := fun k => letterCount a₀ (L k) + letterCount b₀ (L k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun k => (letterCount a₀ (L k) % 2, letterCount b₀ (L k) % 2))
    (t := Finset.range 2 ×ˢ Finset.range 2)
    (fun k _ => Finset.mem_product.2
      ⟨Finset.mem_range.2 (Nat.mod_lt _ two_pos), Finset.mem_range.2 (Nat.mod_lt _ two_pos)⟩)]
  refine Finset.sum_eq_zero fun ε hε => ?_
  obtain ⟨ε₂, ε₁⟩ := ε
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hε
  refine sum_trace_listMatrix_eq_zero_of_letterCount hab R₁ R₂ hR₁ hR₂ _ c L
    (fun k => (2 * N + ε₂ - letterCount a₀ (L k)) / 2)
    (fun k => (2 * N + ε₁ - letterCount b₀ (L k)) / 2)
    (d₂ := 2 * N + 2 + ε₂) (d₁ := 2 * N + 2 + ε₁) ?_ ?_
    (fun U hrel => sum_filter_trace_listMatrix_eq_zero_of_unitary hab R₁ R₂ hR₁ hR₂ c L hU
      hε.1 hε.2 U hrel) X hX hne
  · intro k hk
    have h1 := (Prod.ext_iff.1 (Finset.mem_filter.1 hk).2).1
    have h2 := hle k
    simp only at h1
    omega
  · intro k hk
    have h1 := (Prod.ext_iff.1 (Finset.mem_filter.1 hk).2).2
    have h2 := hle k
    simp only at h1
    omega

end CharacterVariety
