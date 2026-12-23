/-
Laurent expansions in a new coordinate.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.Separation
import Canon.Lemmas.ConformalBlock.Finiteness.Residues
import Canon.Lemmas.ConformalBlock.Coordinates.Series

/-!
# Expansions in a new coordinate

If `φ` is analytic at `0` with `φ(0) = 0` and `φ'(0) ≠ 0` its expansion is the image of the
variable under a change of variable `σ` of the Laurent series, and then `σ c` is the expansion of
`F ∘ φ` whenever `c` is that of `F`.

## Main results

* `LaurentSeries.IsExpansionAtZero.comp_series`: the expansion in the new coordinate.
* `LaurentSeries.exists_algHom_isExpansionAtZero`: the change of variable of a coordinate change.
-/

open Filter Topology HahnSeries

noncomputable section

namespace LaurentSeries

variable {c d : LaurentSeries ℂ} {F G φ : ℂ → ℂ}

/-- A series expanding the zero function is zero. -/
theorem IsExpansionAtZero.eq_zero_series (h : c.IsExpansionAtZero fun _ => 0) : c = 0 := by
  obtain ⟨M, hM⟩ := exists_mem_orderFrom c
  obtain ⟨A, hA, hF, hco⟩ := h.exists_eq_zpow_mul hM
  have hA0 : A =ᶠ[𝓝 0] fun _ => 0 := by
    refine (hA.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).1 ?_
    filter_upwards [hF, self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
    exact (mul_eq_zero.1 hs.symm).resolve_left (zpow_ne_zero _ hs0)
  refine HahnSeries.ext (funext fun n => ?_)
  rcases lt_or_ge n M with hn | hn
  · exact hM n hn
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = M + m := ⟨(n - M).toNat, by omega⟩
    rw [← hco, TopologicalRecursion.taylorSeries_congr hA0]
    simp [TopologicalRecursion.taylorSeries]

/-- Two expansions of one function are equal. -/
theorem IsExpansionAtZero.eq_series (h : c.IsExpansionAtZero F) (h' : d.IsExpansionAtZero F) :
    c = d := by
  refine sub_eq_zero.1 (IsExpansionAtZero.eq_zero_series ?_)
  filter_upwards [h, h'] with s hs hs'
  simpa [sub_mul] using hs.sub hs'

/-- A power of a function which does not vanish near `0` is expanded by the power. -/
theorem IsExpansionAtZero.zpow_series (h : c.IsExpansionAtZero F)
    (hF : ∀ᶠ s in 𝓝[≠] (0 : ℂ), F s ≠ 0) (m : ℤ) :
    (c ^ m).IsExpansionAtZero (fun s => F s ^ m) := by
  have hone : (1 : LaurentSeries ℂ).IsExpansionAtZero fun _ => 1 :=
    (isExpansionAtZero_monomial 0 1).of_eventuallyEq
      (Eventually.of_forall fun s => by simp)
  have hnat : ∀ {c : LaurentSeries ℂ} {F : ℂ → ℂ}, c.IsExpansionAtZero F → ∀ n : ℕ,
      (c ^ n).IsExpansionAtZero (fun s => F s ^ n) := by
    intro c F h n
    induction n with
    | zero => simpa using hone
    | succ n ih =>
      rw [pow_succ]
      exact (ih.mul_series h).of_eventuallyEq
        (Eventually.of_forall fun s => by simp [pow_succ])
  obtain ⟨e, he⟩ := exists_isExpansionAtZero_of_meromorphicAt h.meromorphicAt.inv
  have hce : c * e = 1 := by
    refine IsExpansionAtZero.eq_series (h.mul_series he) (hone.of_eventuallyEq ?_)
    filter_upwards [hF] with s hs
    simp [hs]
  rcases m with n | n
  · simpa using hnat h n
  · rw [zpow_negSucc, ← inv_pow, inv_eq_of_mul_eq_one_right hce]
    refine (hnat he (n + 1)).of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [zpow_negSucc]

/-- A combination of expansions expands the combination. -/
theorem isExpansionAtZero_sum_smul {α : Type*} (s : Finset α) (a : α → ℂ)
    (c : α → LaurentSeries ℂ) (F : α → ℂ → ℂ) (h : ∀ i ∈ s, (c i).IsExpansionAtZero (F i)) :
    (∑ i ∈ s, a i • c i).IsExpansionAtZero (fun x => ∑ i ∈ s, a i * F i x) := by
  induction s using Finset.cons_induction with
  | empty => simp [IsExpansionAtZero, hasSum_zero]
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact ((h i (Finset.mem_cons_self i s)).smul_series (a i)).add_series
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

/-- **The expansion in a new coordinate**: if the image of the variable expands `φ` then the image
of an expansion of `F` expands `F ∘ φ`. -/
theorem IsExpansionAtZero.comp_series {σ : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ}
    (hσ : ∀ M, ∀ f ∈ orderFrom ℂ M, σ f ∈ orderFrom ℂ M) (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0)
    (hφne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), φ s ≠ 0)
    (ht : (σ (single 1 1)).IsExpansionAtZero φ) (hc : c.IsExpansionAtZero F) :
    (σ c).IsExpansionAtZero (F ∘ φ) := by
  obtain ⟨e, he⟩ := exists_isExpansionAtZero_of_meromorphicAt
    (F := F ∘ φ)
    ((show MeromorphicAt F (φ 0) by rw [hφ0]; exact hc.meromorphicAt).comp_analyticAt hφ)
  suffices σ c = e by rwa [this]
  refine HahnSeries.ext (funext fun n => ?_)
  set N := n + 1
  obtain ⟨M, hM⟩ := exists_mem_orderFrom c
  have hr := exists_sum_single_add (N := N) hM
  set p := ∑ m ∈ Finset.Ico M N, c.coeff m • single m (1 : ℂ)
  set r := c - p
  set P : ℂ → ℂ := fun x => ∑ m ∈ Finset.Ico M N, c.coeff m * x ^ m
  have hpexp : IsExpansionAtZero p P :=
    isExpansionAtZero_sum_smul _ _ _ _ fun m _ => by simpa using isExpansionAtZero_monomial m 1
  have hσpow : ∀ m : ℤ, (σ (single m 1)).IsExpansionAtZero fun s => φ s ^ m := fun m => by
    rw [← single_one_zpow, map_zpow₀]
    exact ht.zpow_series hφne m
  have hσp : (σ p).IsExpansionAtZero (P ∘ φ) := by
    have := isExpansionAtZero_sum_smul (Finset.Ico M N) (fun m => c.coeff m)
      (fun m => σ (single m 1)) (fun m s => φ s ^ m) fun m _ => hσpow m
    simpa [p, P, map_sum, map_smul, Function.comp_def] using this
  have hrexp : IsExpansionAtZero r (F - P) := by
    filter_upwards [hc, hpexp] with s hs hs'
    simpa [r, sub_mul] using hs.sub hs'
  obtain ⟨A, hA, hAF, -⟩ := hrexp.exists_eq_zpow_mul hr
  obtain ⟨a, ha, ha0⟩ := exists_isExpansionAtZero_of_analyticAt (hA.comp_of_eq hφ hφ0)
  have hφt : Tendsto φ (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa [hφ0] using hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hφne⟩
  have htail : (σ p + σ (single N 1) * a).IsExpansionAtZero (F ∘ φ) := by
    refine (hσp.add_series ((hσpow N).mul_series ha)).of_eventuallyEq ?_
    filter_upwards [hφt.eventually hAF] with s hs
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, Pi.sub_apply] at hs ⊢
    linear_combination -hs
  rw [he.eq_series htail, show c = p + r from (add_sub_cancel p c).symm, map_add,
    HahnSeries.coeff_add, HahnSeries.coeff_add, hσ N r hr n (lt_add_one n),
    mul_mem_orderFrom (hσ N _ (single_mem_orderFrom 1)) (show a ∈ orderFrom ℂ 0 from ha0) n
      (by omega)]

/-- An analytic function vanishing at `0` is expanded by a series without terms of degree `≤ 0`
whose linear coefficient is the derivative. -/
theorem exists_isExpansionAtZero_coordinate (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0) :
    ∃ d ∈ orderFrom ℂ 1, d.IsExpansionAtZero φ ∧ d.coeff 1 = deriv φ 0 := by
  obtain ⟨d, hd, hd0⟩ := exists_isExpansionAtZero_of_analyticAt hφ
  obtain ⟨A, hA, hφA, hco⟩ := hd.exists_eq_zpow_mul (N := 0) hd0
  have hAφ : φ =ᶠ[𝓝 0] A := by
    refine (hφ.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hA.continuousAt).1 ?_
    filter_upwards [hφA] with s hs
    rw [hs, zpow_zero, one_mul]
  have hcoeff : ∀ m : ℕ, d.coeff m = iteratedDeriv m φ 0 / m.factorial := fun m => by
    rw [show (m : ℤ) = 0 + m by rw [zero_add], ← hco, ← TopologicalRecursion.taylorSeries_congr hAφ]
    simp [TopologicalRecursion.taylorSeries]
  refine ⟨d, fun n hn => ?_, hd, ?_⟩
  · rcases lt_or_ge n 0 with h | h
    · exact hd0 n h
    · obtain rfl : n = ((0 : ℕ) : ℤ) := by omega
      rw [hcoeff]
      simp [hφ0]
  · rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, hcoeff]
    simp [iteratedDeriv_one]

/-- **The change of variable of an analytic change of coordinate.** -/
theorem exists_algHom_isExpansionAtZero (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0)
    (hφ' : deriv φ 0 ≠ 0) :
    ∃ σ : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ, (∀ M, ∀ f ∈ orderFrom ℂ M, σ f ∈ orderFrom ℂ M) ∧
      (σ (single 1 1)).coeff 1 ≠ 0 ∧
      ∀ {c : LaurentSeries ℂ} {F : ℂ → ℂ}, c.IsExpansionAtZero F →
        (σ c).IsExpansionAtZero (F ∘ φ) := by
  obtain ⟨d, hd1, hd, hdc⟩ := exists_isExpansionAtZero_coordinate hφ hφ0
  obtain ⟨σ, hσ, hσd⟩ := exists_algHom_single_eq hd1 (hdc ▸ hφ')
  refine ⟨σ, hσ, by rw [hσd, hdc]; exact hφ', fun {c F} hc => ?_⟩
  refine IsExpansionAtZero.comp_series hσ hφ hφ0 ?_ (by rw [hσd]; exact hd) hc
  simpa [hφ0] using hφ.differentiableAt.hasDerivAt.eventually_ne hφ'

end LaurentSeries
