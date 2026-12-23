/-
Functionals with compact support on Euclidean space are bounded by finitely many derivatives.
-/
import Canon.Lemmas.Analysis.JetCutoff
import Canon.Lemmas.Analysis.SpecialCurve
import Canon.Lemmas.FieldTheory.BV.Euclidean.Smooth
import Canon.Lemmas.FieldTheory.BV.Localisation

/-!
# The order of a functional with compact support

Smoothness on smooth families gives that a functional with compact support on a power of
Euclidean space is bounded by the derivatives up to some order on some compact set.

## Main results

* `BVTheory.IsDistribution.exists_bound`: the estimate.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {F : Functional E k}

/-- **A functional with compact support has finite order**: it is bounded by the derivatives up
to an order `N` on a compact set inside any given neighbourhood of its support. -/
theorem IsDistribution.exists_bound (hF : IsDistribution F) (hFc : IsCompact (distSupport F))
    {W : Set (Fin k → EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hFW : distSupport F ⊆ W) :
    ∃ L, IsCompact L ∧ L ⊆ W ∧ ∃ (N : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ s : Kernel E k, IsSmoothKernel s →
      ∀ c : ℝ, 0 ≤ c → (∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i s x‖ ≤ c) → |F s| ≤ K * c := by
  obtain ⟨χ, hχ, hχc, hχW, h1⟩ := exists_pow_cutoff (n := n) hFc hW hFW
  have hχd : ContDiff ℝ ∞ χ := contMDiff_pow_iff_contDiff.1 hχ
  refine ⟨tsupport χ, hχc, hχW, ?_⟩
  choose A hA0 hA using fun j : ℕ =>
    exists_cutoff_jet_bound (V := (Fin k → Fin E.size) → ℝ) hχd hχc j
  by_contra hn
  push Not at hn
  choose s hs c hc0 hb hlt using fun j =>
    hn j (A j / SpecialCurve.size j) (div_nonneg (hA0 j).le (SpecialCurve.size_pos j).le)
  have hFne : ∀ j, 0 < |F (s j)| := fun j => lt_of_le_of_lt
    (mul_nonneg (div_nonneg (hA0 j).le (SpecialCurve.size_pos j).le) (hc0 j)) (hlt j)
  have hcl : ∀ j, IsSmoothKernel ((F (s j))⁻¹ • s j) := fun j => (hs j).const_smul _
  let u : ℕ → Kernel E k := fun j => χ • (F (s j))⁻¹ • s j
  have hu : ∀ j, F (u j) = 1 := fun j => by
    rw [hF.apply_mul_fun hFc hχ h1 (hcl j), hF.map_smul _ _ ((isAdmissible_iff hFc).2 (hs j)),
      inv_mul_cancel₀ (abs_pos.1 (hFne j))]
  have hbound : ∀ j, ∀ m ≤ j, ∀ x, ‖iteratedFDeriv ℝ m (u j) x‖ ≤ SpecialCurve.size j := by
    intro j m hm x
    have hsj := isSmoothKernel_iff_contDiff.1 (hs j)
    refine (hA j _ (isSmoothKernel_iff_contDiff.1 (hcl j)) (|F (s j)|⁻¹ * c j)
      (mul_nonneg (inv_nonneg.2 (abs_nonneg _)) (hc0 j)) (fun i hi y hy => ?_) m hm x).trans ?_
    · rw [iteratedFDeriv_const_smul_apply (i := i)
        ((hsj.of_le (m := (i : ℕ)) (WithTop.coe_le_coe.2 le_top)).contDiffAt), norm_smul, norm_inv,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb j i hi y hy) (inv_nonneg.2 (abs_nonneg _))
    · have := hlt j
      rw [← mul_assoc, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (hFne j)]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (SpecialCurve.size_pos j)] at this
      linarith
  obtain ⟨σ, hσ, hσ0, hσu⟩ := SpecialCurve.exists_contDiff_family
    (u := fun j => (u j : (Fin k → EuclideanSpace ℝ (Fin n)) → (Fin k → Fin E.size) → ℝ))
    (fun j => hχd.smul (isSmoothKernel_iff_contDiff.1 (hcl j))) hbound
  let σ' : EuclideanSpace ℝ (Fin 1) → Kernel E k := fun t => σ (t 0)
  have hσ' : ContMDiff ((𝓡 1).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun p : EuclideanSpace ℝ (Fin 1) × (Fin k → EuclideanSpace ℝ (Fin n)) => σ' p.1 p.2 :=
    contMDiff_family_iff_contDiff.2 (hσ.comp (((EuclideanSpace.proj
      (0 : Fin 1)).contDiff.comp contDiff_fst).prodMk contDiff_snd))
  have hcont := (hF.contDiff_family 1 σ' hσ' fun _ => ⟨univ, univ_mem, _, hFc,
    fun _ _ => inter_subset_right⟩).continuous
  have hlim : Tendsto (fun j : ℕ => EuclideanSpace.single (0 : Fin 1) ((2⁻¹ : ℝ) ^ j)) atTop
      (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 (by
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num))
  have h := (hcont.tendsto 0).comp hlim
  have e : (fun j : ℕ => F (σ' (EuclideanSpace.single (0 : Fin 1) ((2⁻¹ : ℝ) ^ j)))) =
      fun _ => 1 := funext fun j => by
    show F (σ (EuclideanSpace.single (0 : Fin 1) ((2⁻¹ : ℝ) ^ j) 0)) = 1
    rw [show EuclideanSpace.single (0 : Fin 1) ((2⁻¹ : ℝ) ^ j) 0 = (2⁻¹ : ℝ) ^ j by simp, hσu,
      hu]
  rw [Function.comp_def, e, tendsto_const_nhds_iff] at h
  have h0 : σ' 0 = 0 := by simp [σ', hσ0]
  rw [h0, hF.map_zero] at h
  exact one_ne_zero h

end BVTheory
