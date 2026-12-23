/-
Pointwise bounded families of forms of finite order have a common order.
-/
import Canon.Lemmas.Analysis.JetCutoff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform boundedness for forms of finite order

A family of linear forms on smooth maps, each of finite order and all local to one compact set,
which is bounded on each map, is bounded by one finite number of derivatives.  The proof is by a
gliding hump.

## Main results

* `JetBoundedForm.exists_uniform_bound`: the common order.
-/

open Filter Set
open scoped ContDiff Topology

namespace JetBoundedForm

variable {ι X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [CompleteSpace V] {χ : X → ℝ} {H : ι → (X → V) → ℝ}

/-- **Uniform boundedness**: a pointwise bounded family of linear forms of finite order, which do
not feel the cut-off `χ`, has a common order on the support of `χ`. -/
theorem exists_uniform_bound (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hadd : ∀ τ g g', ContDiff ℝ ∞ g → ContDiff ℝ ∞ g' → H τ (g + g') = H τ g + H τ g')
    (hsmul : ∀ τ (a : ℝ) g, ContDiff ℝ ∞ g → H τ (a • g) = a * H τ g)
    (hloc : ∀ τ g, ContDiff ℝ ∞ g → H τ (fun y => χ y • g y) = H τ g)
    (hfin : ∀ τ, ∃ (N : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ g, ContDiff ℝ ∞ g → ∀ c : ℝ, 0 ≤ c →
      (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ c) → |H τ g| ≤ K * c)
    (hpt : ∀ g, ContDiff ℝ ∞ g → ∃ B : ℝ, ∀ τ, |H τ g| ≤ B) :
    ∃ (N : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ τ g, ContDiff ℝ ∞ g → ∀ c : ℝ, 0 ≤ c →
      (∀ i ≤ N, ∀ x ∈ tsupport χ, ‖iteratedFDeriv ℝ i g x‖ ≤ c) → |H τ g| ≤ K * c := by
  by_contra hn
  push Not at hn
  -- a form and a small map with a large value
  have hstep : ∀ (M : ℕ) (δ T : ℝ), 0 < δ → 0 ≤ T → ∃ τ u, ContDiff ℝ ∞ u ∧
      (∀ i ≤ M, ∀ x, ‖iteratedFDeriv ℝ i u x‖ ≤ δ) ∧ T ≤ |H τ u| := by
    intro M δ T hδ hT
    obtain ⟨A, hA, hAb⟩ := exists_cutoff_jet_bound (V := V) hχ hc M
    obtain ⟨τ, g, hg, c, hc0, hb, hlt⟩ :=
      hn M ((T + 1) * A / δ) (div_nonneg (mul_nonneg (by linarith) hA.le) hδ.le)
    have hpos : 0 < |H τ g| :=
      lt_of_le_of_lt (mul_nonneg (div_nonneg (mul_nonneg (by linarith) hA.le) hδ.le) hc0) hlt
    let a : ℝ := (T + 1) / |H τ g|
    have ha : 0 ≤ a := div_nonneg (by linarith) hpos.le
    have hag : ContDiff ℝ ∞ (a • g) := contDiff_const.smul hg
    refine ⟨τ, fun y => χ y • (a • g) y, hχ.smul hag, fun i hi x => ?_, ?_⟩
    · refine (hAb _ hag (a * c) (mul_nonneg ha hc0) (fun l hl y hy => ?_) i hi x).trans ?_
      · rw [iteratedFDeriv_const_smul_apply (i := l)
          ((hg.of_le (m := (l : ℕ)) (WithTop.coe_le_coe.2 le_top)).contDiffAt), norm_smul,
          Real.norm_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left (hb l hl y hy) ha
      · rw [div_mul_eq_mul_div, div_lt_iff₀ hδ] at hlt
        simp only [a]
        rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hpos]
        linarith [hlt]
    · rw [hloc _ _ hag, hsmul _ _ _ hg, abs_mul, abs_of_nonneg ha]
      simp only [a]
      rw [div_mul_cancel₀ _ hpos.ne']
      linarith
  choose N K hK hKb using hfin
  choose τ u hu hub hlow using hstep
  choose B hB using hpt
  have hB0 : ∀ g hg, 0 ≤ max (B g hg) 0 := fun g hg => le_max_right _ _
  -- the state before the `j`-th step: order, weight, sum of the bounds so far
  let next : ℕ → ℕ × {R : ℝ // 1 ≤ R} × {T : ℝ // 0 ≤ T} → ℕ × {R : ℝ // 1 ≤ R} × {T : ℝ // 0 ≤ T} :=
    fun j s =>
      let M := max j s.1
      let δ : ℝ := 2⁻¹ ^ j / s.2.1
      let hδ : 0 < δ := div_pos (by positivity) (lt_of_lt_of_le one_pos s.2.1.2)
      let T : ℝ := j + s.2.2 + 2
      let hT : 0 ≤ T := by linarith [s.2.2.2, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      (max s.1 (N (τ M δ T hδ hT)),
        ⟨max s.2.1 (K (τ M δ T hδ hT) + 1), le_max_of_le_left s.2.1.2⟩,
        ⟨s.2.2 + max (B _ (hu M δ T hδ hT)) 0, add_nonneg s.2.2.2 (le_max_right _ _)⟩)
  let st : ℕ → ℕ × {R : ℝ // 1 ≤ R} × {T : ℝ // 0 ≤ T} :=
    fun j => Nat.rec (0, ⟨1, le_rfl⟩, ⟨0, le_rfl⟩) next j
  let M : ℕ → ℕ := fun j => max j (st j).1
  let δ : ℕ → ℝ := fun j => 2⁻¹ ^ j / (st j).2.1
  have hδ : ∀ j, 0 < δ j := fun j => div_pos (by positivity) (lt_of_lt_of_le one_pos (st j).2.1.2)
  let T : ℕ → ℝ := fun j => j + (st j).2.2 + 2
  have hT : ∀ j, 0 ≤ T j := fun j => by
    have := (st j).2.2.2
    positivity
  let v : ℕ → X → V := fun j => u (M j) (δ j) (T j) (hδ j) (hT j)
  let φ : ℕ → ι := fun j => τ (M j) (δ j) (T j) (hδ j) (hT j)
  have hv : ∀ j, ContDiff ℝ ∞ (v j) := fun j => hu _ _ _ _ _
  have hstN : ∀ {l j}, l < j → N (φ l) ≤ (st j).1 ∧ K (φ l) + 1 ≤ ((st j).2.1 : ℝ) := by
    intro l j h
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact ⟨(ih h).1.trans (le_max_left _ _), (ih h).2.trans (le_max_left _ _)⟩
      · exact ⟨le_max_right _ _, le_max_right _ _⟩
  have hsum : ∀ j, ∑ l ∈ Finset.range j, max (B _ (hv l)) 0 = ((st j).2.2 : ℝ) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Finset.sum_range_succ, ih]
  have hvb : ∀ j, ∀ i ≤ M j, ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ δ j := fun j => hub _ _ _ _ _
  have hδ1 : ∀ j, δ j ≤ 2⁻¹ ^ j := fun j => div_le_self (by positivity) (st j).2.1.2
  have hgeom : Summable fun j : ℕ => (2⁻¹ : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hU : ∀ m : ℕ, ContDiff ℝ ∞ fun y => ∑' j, v (j + m) y := fun m =>
    contDiff_tsum_of_eventually (fun j => hv _) (v := fun _ j => 2⁻¹ ^ j) (fun _ _ => hgeom)
      fun i _ => by
        rw [Nat.cofinite_eq_atTop]
        filter_upwards [eventually_ge_atTop i] with j hj x
        exact ((hvb _ i (le_max_of_le_left (by omega)) x).trans (hδ1 _)).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  obtain ⟨Bu, hBu⟩ : ∃ Bu : ℝ, ∀ τ', |H τ' fun y => ∑' j, v (j + 0) y| ≤ Bu :=
    ⟨_, hB _ (hU 0)⟩
  obtain ⟨j, hj⟩ := exists_nat_gt Bu
  -- the tail is small for the `j`-th form
  have htail : |H (φ j) fun y => ∑' l, v (l + (j + 1)) y| ≤ 1 := by
    have hb : ∀ i ≤ N (φ j), ∀ (l : ℕ) (x : X),
        ‖iteratedFDeriv ℝ i (v (l + (j + 1))) x‖ ≤ 2⁻¹ ^ (l + (j + 1)) / (K (φ j) + 1) := by
      intro i hi l x
      obtain ⟨h1, h2⟩ := hstN (show j < l + (j + 1) by omega)
      exact (hvb _ i (le_max_of_le_right (hi.trans h1)) x).trans
        (div_le_div_of_nonneg_left (by positivity) (by linarith [hK (φ j)]) h2)
    refine (hKb (φ j) _ (hU (j + 1)) (1 / (K (φ j) + 1)) (by have := hK (φ j); positivity)
      fun i hi x => ?_).trans ?_
    · rw [iteratedFDeriv_tsum_apply (N := (N (φ j) : ℕ∞))
        (fun l => (hv _).of_le (WithTop.coe_le_coe.2 le_top))
        (v := fun _ l => 2⁻¹ ^ (l + (j + 1)) / (K (φ j) + 1))
        (fun _ _ => (((summable_nat_add_iff (f := fun l : ℕ => (2⁻¹ : ℝ) ^ l) (j + 1)).2
          hgeom).div_const _))
        (fun i' l y hi' => hb i' (by exact_mod_cast hi') l y) (by exact_mod_cast hi) x]
      refine tsum_of_norm_bounded ((((hasSum_geometric_of_lt_one (by norm_num)
        (by norm_num : (2⁻¹ : ℝ) < 1)).mul_right ((2⁻¹ : ℝ) ^ (j + 1))).div_const
          (K (φ j) + 1))) (fun l => (hb i hi l x).trans (by rw [pow_add])) |>.trans ?_
      refine div_le_div_of_nonneg_right ?_ (by linarith [hK (φ j)])
      rw [show (1 - (2⁻¹ : ℝ))⁻¹ = 2 by norm_num, pow_succ]
      have : (2⁻¹ : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    · rw [mul_one_div]
      exact (div_le_one (by linarith [hK (φ j)])).2 (by linarith)
  -- decompose
  have hsummable : ∀ y, Summable fun l => v (l + 0) y := fun y => by
    refine Summable.of_norm_bounded (hgeom) fun l => ?_
    have := (hvb (l + 0) 0 (Nat.zero_le _) y).trans (hδ1 _)
    simpa using this
  have hF : ∀ m, ContDiff ℝ ∞ (∑ l ∈ Finset.range m, v l) := fun m => by
    rw [show (∑ l ∈ Finset.range m, v l) = fun y => ∑ l ∈ Finset.range m, v l y from
      funext fun y => Finset.sum_apply ..]
    exact ContDiff.sum fun l _ => hv l
  have hsplit : (fun y => ∑' l, v (l + 0) y) =
      (∑ l ∈ Finset.range j, v l) + (v j + fun y => ∑' l, v (l + (j + 1)) y) := by
    funext y
    rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, ← add_assoc, ← Finset.sum_range_succ]
    have := hsummable y
    simp only [add_zero] at this ⊢
    exact (this.sum_add_tsum_nat_add (j + 1)).symm
  have hsumH : ∀ m, |H (φ j) (∑ l ∈ Finset.range m, v l)| ≤
      ∑ l ∈ Finset.range m, max (B _ (hv l)) 0 := fun m => by
    induction m with
    | zero =>
      have : H (φ j) (0 : X → V) = 0 := by simpa using hsmul (φ j) 0 0 contDiff_const
      simp [this]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hadd _ _ _ (hF m) (hv m)]
      exact (abs_add_le _ _).trans (add_le_add ih ((hB _ (hv m) _).trans (le_max_left _ _)))
  have hvt : ContDiff ℝ ∞ (v j + fun y => ∑' l, v (l + (j + 1)) y) := (hv j).add (hU (j + 1))
  have h := hBu (φ j)
  rw [hsplit, hadd _ _ _ (hF j) hvt, hadd _ _ _ (hv j) (hU (j + 1))] at h
  have hl : (j : ℝ) + ((st j).2.2 : ℝ) + 2 ≤ |H (φ j) (v j)| := hlow _ _ _ _ _
  have hS : |H (φ j) (∑ l ∈ Finset.range j, v l)| ≤ ((st j).2.2 : ℝ) := (hsumH j).trans (hsum j).le
  have htri : |H (φ j) (v j)| ≤
      |H (φ j) (∑ l ∈ Finset.range j, v l) + (H (φ j) (v j) + H (φ j) fun y =>
        ∑' l, v (l + (j + 1)) y)| + |H (φ j) (∑ l ∈ Finset.range j, v l)| +
      |H (φ j) fun y => ∑' l, v (l + (j + 1)) y| := by
    generalize H (φ j) (∑ l ∈ Finset.range j, v l) = a
    generalize (H (φ j) fun y => ∑' l, v (l + (j + 1)) y) = c
    calc |H (φ j) (v j)| = |(a + (H (φ j) (v j) + c)) + -a + -c| := by ring_nf
      _ ≤ |(a + (H (φ j) (v j) + c)) + -a| + |-c| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_neg]
        exact add_le_add ((abs_add_le _ _).trans (by rw [abs_neg])) le_rfl
  linarith

end JetBoundedForm
