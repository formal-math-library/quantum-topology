/-
Finitely many windows of time outside which maps of the strip carry little energy.
-/
import Canon.Lemmas.FloerAnalysis.CPT.BreakingStrip
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Complete windows

Maps of the strip with bounded Dirichlet integral have a subsequence with finitely many centres
of time, drifting apart and in order, such that far from all of them every interval of length four
carries at most a given amount: a centre about which more is carried takes its share of the
bound, so a family of them that cannot be enlarged exists.

## Main results

* `FloerAnalysis.exists_complete_centres`: centres for any property with boundedly many of them.
* `FloerAnalysis.exists_complete_windows`: the centres of the windows that carry energy.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Complete centres.**  When families of centres drifting apart at which `P` holds have at
most `M` members, a subsequence has ordered centres, drifting apart, outside of whose
neighbourhoods of some radius `R` the property fails. -/
theorem exists_complete_centres {P : ℕ → ℝ → Prop} {M : ℕ}
    (hbound : ∀ (k : ℕ) (σ : ℕ → ℕ) (c : ℕ → Fin k → ℝ), StrictMono σ →
      (∀ i j, i ≠ j → Tendsto (fun n => |c n j - c n i|) atTop atTop) →
      (∀ n j, P (σ n) (c n j)) → k ≤ M) :
    ∃ (σ : ℕ → ℕ) (k : ℕ) (c : ℕ → Fin k → ℝ) (R : ℝ), StrictMono σ ∧
      (∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop) ∧
      ∀ᶠ n in atTop, ∀ t, (∀ j, R < |t - c n j|) → ¬ P (σ n) t := by
  classical
  let State : ℕ → Prop := fun k => ∃ (σ : ℕ → ℕ) (c : ℕ → Fin k → ℝ), StrictMono σ ∧
    (∀ i j, i ≠ j → Tendsto (fun n => |c n j - c n i|) atTop atTop) ∧
    ∀ n j, P (σ n) (c n j)
  have hM : ∀ k, State k → k ≤ M := fun k ⟨σ, c, hσ, hgap, hc⟩ => hbound k σ c hσ hgap hc
  have h0 : State 0 :=
    ⟨id, fun _ j => j.elim0, strictMono_id, fun i => i.elim0, fun _ j => j.elim0⟩
  obtain ⟨k, ⟨σ, c, hσ, hgap, hc⟩, hmax⟩ : ∃ k, State k ∧ ¬ State (k + 1) := by
    refine ⟨_, Nat.findGreatest_spec (P := State) (Nat.zero_le M) h0, fun hs => ?_⟩
    have := Nat.le_findGreatest (hM _ hs) hs
    omega
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ᶠ n in atTop, ∀ t, (∀ j, (R : ℝ) < |t - c n j|) → ¬ P (σ n) t := by
    by_contra hno
    push Not at hno
    obtain ⟨χ, hχ, hχ'⟩ := extraction_forall_of_frequently hno
    choose t ht hθt using hχ'
    have hs : State (k + 1) := by
      refine ⟨σ ∘ χ, fun n => Fin.snoc (c (χ n)) (t n), hσ.comp hχ, fun i j hij => ?_,
        fun n j => ?_⟩
      · have hfar : ∀ i : Fin k, Tendsto (fun n => |t n - c (χ n) i|) atTop atTop := fun i =>
          tendsto_atTop_mono (fun n => (ht n i).le) tendsto_natCast_atTop_atTop
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
        · simpa [Function.comp_def] using
            (hgap i j fun h => hij (h ▸ rfl)).comp hχ.tendsto_atTop
        · simpa using hfar i
        · simpa [abs_sub_comm] using hfar j
        · exact absurd rfl hij
      · rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
        · simpa using hc (χ n) j
        · simpa using hθt n
    exact hmax hs
  -- the order of the centres is constant on a subsequence
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin k), ∃ᶠ n in atTop, Monotone (c n ∘ π) := by
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := (eventually_all.2 fun π => not_frequently.1 (not_frequently.2 (h π))).exists
    exact hn (Tuple.sort (c n)) (Tuple.monotone_sort (c n))
  obtain ⟨χ, hχ, hmono⟩ := extraction_of_frequently_atTop hπ
  refine ⟨σ ∘ χ, k, fun n j => c (χ n) (π j), R, hσ.comp hχ, fun i j hij => ?_, ?_⟩
  · exact ((hgap (π i) (π j) fun h => hij.ne (π.injective h)).comp hχ.tendsto_atTop).congr
      fun n => abs_of_nonneg (sub_nonneg.2 (hmono n hij.le))
  · exact (hχ.tendsto_atTop.eventually hR).mono fun n hn t ht =>
      hn t fun j => by simpa using ht (π.symm j)

/-- Intervals of length four, with centres at distance at least four, that carry at least `θ`
share the bound. -/
theorem card_centres_le {f : ℝ × ℝ → W} {A θ : ℝ} (hθ : 0 < θ)
    (hA : dirichletIntegral f univ ≤ ENNReal.ofReal A) {ι : Type*} [Fintype ι] {c : ι → ℝ}
    (hgap : ∀ i j, i ≠ j → 4 ≤ |c j - c i|)
    (hc : ∀ j, ENNReal.ofReal θ ≤ dirichletIntegral f (Ioc (c j - 2) (c j + 2))) :
    Fintype.card ι ≤ ⌈max A 0 / θ⌉₊ := by
  have hdis : Pairwise fun i j : ι => Disjoint
      (Ioo (0 : ℝ) 1 ×ˢ Ioc (c i - 2) (c i + 2))
      (Ioo (0 : ℝ) 1 ×ˢ Ioc (c j - 2) (c j + 2)) := fun i j hij => by
    refine Disjoint.set_prod_right (Set.disjoint_left.2 fun t ht ht' => ?_) _ _
    have := hgap i j hij
    rcases abs_cases (c j - c i) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      linarith [ht.1, ht.2, ht'.1, ht'.2]
  have hsum : ∑ _j : ι, ENNReal.ofReal θ ≤ ENNReal.ofReal (max A 0) := by
    refine (Finset.sum_le_sum fun j _ => hc j).trans ?_
    have hu := lintegral_iUnion (μ := volume)
      (fun j => (measurableSet_Ioo.prod measurableSet_Ioc :
        MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioc (c j - 2) (c j + 2)))) hdis
      fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)
    rw [tsum_fintype] at hu
    refine hu.symm.trans_le ((lintegral_mono_set ?_).trans
      (hA.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
    exact iUnion_subset fun j => prod_mono subset_rfl (subset_univ _)
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => hθ.le, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)] at hsum
  exact_mod_cast ((le_div_iff₀ hθ).2 hsum).trans (Nat.le_ceil _)

/-- Centres drifting apart are eventually at distance at least a given amount. -/
theorem eventually_le_abs_sub {ι : Type*} [Finite ι] {c : ℕ → ι → ℝ}
    (hgap : ∀ i j, i ≠ j → Tendsto (fun n => |c n j - c n i|) atTop atTop) (a : ℝ) :
    ∀ᶠ n in atTop, ∀ i j, i ≠ j → a ≤ |c n j - c n i| :=
  eventually_all.2 fun i => eventually_all.2 fun j => by
    by_cases h : i = j
    · exact Eventually.of_forall fun n h' => absurd h h'
    · exact ((hgap i j h).eventually_ge_atTop a).mono fun n hn _ => hn

/-- **Complete windows.**  A subsequence has ordered centres, drifting apart, outside of whose
neighbourhoods of some radius `R` the intervals of length four carry at most `θ`. -/
theorem exists_complete_windows {f : ℕ → ℝ × ℝ → W} {A θ : ℝ} (hθ : 0 < θ)
    (hA : ∀ n, dirichletIntegral (f n) univ ≤ ENNReal.ofReal A) :
    ∃ (σ : ℕ → ℕ) (k : ℕ) (c : ℕ → Fin k → ℝ) (R : ℝ), StrictMono σ ∧
      (∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop) ∧
      ∀ᶠ n in atTop, ∀ t, (∀ j, R < |t - c n j|) →
        dirichletIntegral (f (σ n)) (Ioc (t - 2) (t + 2)) ≤ ENNReal.ofReal θ := by
  obtain ⟨σ, k, c, R, hσ, hgap, hR⟩ := exists_complete_centres
    (P := fun n t => ENNReal.ofReal θ ≤ dirichletIntegral (f n) (Ioc (t - 2) (t + 2)))
    (M := ⌈max A 0 / θ⌉₊) fun k σ c _ hgap hc => by
      obtain ⟨n, hn⟩ := (eventually_le_abs_sub hgap 4).exists
      exact (Fintype.card_fin k).symm.trans_le (card_centres_le hθ (hA (σ n)) hn fun j => hc n j)
  exact ⟨σ, k, c, R, hσ, hgap, hR.mono fun n hn t ht => (not_le.1 (hn t ht)).le⟩

end FloerAnalysis
