/-
Linear scales: heights and separations given by linear maps.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.PairBound
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ProductIntegrable
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ScaleBound

/-!
# Forms bounded on vectors respecting linear scales

On a finite dimensional space let finitely many linear functionals give heights and finitely many
linear maps to `ℝ^(n+1)` give separations.  A vector respects these scales at a point if it is
bounded and, for one threshold, moves the scales below it as a dilation does and the others by at
most a multiple of themselves.  A form of top degree bounded on such vectors is bounded on a basis
by a function which is integrable on bounded sets.

* `BVBFV.IsLinearScaleTame`: these vectors.
* `BVBFV.exists_linearScaleBound`: the bound.
-/

open MeasureTheory Module Set Function

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- Some coordinate attains the largest absolute value. -/
theorem exists_abs_apply_eq_coordinateNorm (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ i, coordinateNorm v = |v i| := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
  refine ⟨i, le_antisymm ?_ (abs_apply_le_coordinateNorm v i)⟩
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  exact hi j (Finset.mem_univ _)

/-- A bound on the coordinates bounds the largest one. -/
theorem coordinateNorm_le {v : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (h : ∀ i, |v i| ≤ R) :
    coordinateNorm v ≤ R := by
  obtain ⟨i, hi⟩ := exists_abs_apply_eq_coordinateNorm v
  exact hi ▸ h i

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {J K : Type*}
  (H : J → X →L[ℝ] ℝ) (D : K → X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))

/-- The vector `x` at `z` respects, with constant `C`, the heights `H` and the separations `D`. -/
def IsLinearScaleTame (C : ℝ) (z x : X) : Prop :=
  ‖x‖ ≤ C ∧ ∃ σ lam : ℝ, 0 ≤ lam ∧ lam * σ ≤ C ∧
    (∀ j, (H j z ≤ σ → H j x = lam * H j z) ∧
      (σ < H j z → |H j x| ≤ C * H j z ∧ lam * σ ≤ C * H j z)) ∧
    ∀ a, (coordinateNorm (D a z) ≤ σ → D a x = lam • D a z) ∧
      (σ < coordinateNorm (D a z) → coordinateNorm (D a x) ≤ C * coordinateNorm (D a z) ∧
        lam * σ ≤ C * coordinateNorm (D a z))

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Fintype J] [Fintype K]

/-- A form of top degree bounded on vectors respecting the scales is bounded on a basis by a
locally integrable function. -/
theorem exists_linearScaleBound {N : ℕ} (μ : Measure X) [μ.IsAddHaarMeasure]
    (e : Basis (Fin N) ℝ X) :
    ∃ (C : ℝ) (g : X → ℝ), (∀ S : Set X, Bornology.IsBounded S → IntegrableOn g S μ) ∧
      ∀ z, (∀ j, 0 < H j z) → (∀ a, D a z ≠ 0) →
        ∀ (Ω : X [⋀^Fin N]→ₗ[ℝ] ℝ) (M : ℝ),
          (∀ x : Fin N → X, (∀ i, IsLinearScaleTame H D C z (x i)) → |Ω x| ≤ M) →
          |Ω e| ≤ M * g z := by
  classical
  let ℓ : Fin N ⊕ J ⊕ (K × Fin (n + 1)) → X →ₗ[ℝ] ℝ
    | Sum.inl i => e.coord i
    | Sum.inr (Sum.inl j) => (H j).toLinearMap
    | Sum.inr (Sum.inr (a, i)) => ((EuclideanSpace.proj i).comp (D a)).toLinearMap
  let ρ : X → Fin N ⊕ J ⊕ (K × Fin (n + 1)) → ℝ := fun z => fun
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl j) => min 1 (H j z)
    | Sum.inr (Sum.inr (a, _)) => min 1 (coordinateNorm (D a z))
  have hsep : ∀ v, (∀ a, ℓ a v = 0) → v = 0 := fun v hv =>
    e.forall_coord_eq_zero_iff.1 fun i => hv (Sum.inl i)
  obtain ⟨ε, C₀, hε, hε1, hC₀, hscale⟩ := exists_scaleBound ℓ e hsep
  let K₀ : ℝ := ∑ i, ‖e i‖
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let Good := Finset.univ.filter fun B : Fin N → Fin N ⊕ J ⊕ (K × Fin (n + 1)) =>
    Injective (LinearMap.pi fun i => ℓ (B i))
  refine ⟨max C₀ (C₀ * K₀), fun z => C₀ * ∑ B ∈ Good, ∏ i, |ρ z (B i)| ^ (ε - 1), ?_, ?_⟩
  · intro S hS
    refine Integrable.const_mul (integrable_finsetSum _ fun B hB => ?_) C₀
    have hinj : Injective (LinearMap.pi fun i => ℓ (B i)) := (Finset.mem_filter.1 hB).2
    have hbij : Bijective (LinearMap.pi fun i => ℓ (B i)) :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_eq_card_basis e, finrank_pi])).1 hinj⟩
    obtain ⟨R, hR⟩ := hS.subset_closedBall 0
    let L : ℝ := 1 + ∑ a, ‖LinearMap.toContinuousLinearMap (ℓ a)‖ * |R|
    have hL : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
    have hmeas : ∀ a, Continuous fun z => ρ z a := fun a => by
      rcases a with i | j | ⟨a, i⟩
      · exact continuous_const
      · exact continuous_const.min (H j).continuous
      · exact continuous_const.min (continuous_coordinateNorm.comp (D a).continuous)
    refine Integrable.mono' ((integrableOn_prod_abs_rpow μ _ hbij
      (by linarith : -1 < ε - 1) hS).const_mul (∏ _i : Fin N, L ^ (1 - ε))) ?_ ?_
    · exact (Measurable.aestronglyMeasurable
        (Finset.measurable_prod _ fun i _ => (hmeas (B i)).abs.measurable.pow_const _))
    have hnz : ∀ᵐ z ∂(μ.restrict S), ∀ i, ℓ (B i) z ≠ 0 := by
      rw [ae_all_iff]
      intro i
      refine ae_restrict_of_ae ?_
      have hne : LinearMap.ker (ℓ (B i)) ≠ ⊤ := by
        intro h
        obtain ⟨v, hv⟩ := hbij.2 (Pi.single i 1)
        have := congrFun hv i
        rw [LinearMap.pi_apply, LinearMap.ker_eq_top.1 h] at this
        simp at this
      rw [ae_iff]
      refine le_antisymm ((measure_mono fun z hz => ?_).trans_eq
        (Measure.addHaar_submodule μ _ hne)) bot_le
      simpa using hz
    have hball : ∀ z ∈ Metric.closedBall (0 : X) R, ∀ a, |ℓ a z| ≤ L := fun z hz a => by
      refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      refine le_trans ?_ (Finset.single_le_sum (fun b _ => by positivity) (Finset.mem_univ a))
      rw [← Real.norm_eq_abs]
      refine ((LinearMap.toContinuousLinearMap (ℓ a)).le_opNorm z).trans ?_
      exact mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.1 hz).trans (le_abs_self R))
        (norm_nonneg _)
    have hmem : ∀ᵐ z ∂(μ.restrict S), z ∈ Metric.closedBall (0 : X) R :=
      ae_restrict_of_ae_restrict_of_subset hR (ae_restrict_mem measurableSet_closedBall)
    filter_upwards [hnz, hmem] with z hz hzR
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ =>
      Real.rpow_nonneg (abs_nonneg _) _), ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) fun i _ => ?_
    set t := |ℓ (B i) z| with ht
    have ht0 : 0 < t := abs_pos.2 (hz i)
    have hle : t / L ≤ |ρ z (B i)| := by
      rw [div_le_iff₀ (zero_lt_one.trans_le hL)]
      have hcap : ∀ s : ℝ, t ≤ |s| → t ≤ |min 1 s| * L := fun s hs => by
        rcases le_total 1 s with h | h
        · rw [min_eq_left h, abs_one, one_mul]
          exact hball z hzR (B i)
        · rw [min_eq_right h]
          exact hs.trans (le_mul_of_one_le_right (abs_nonneg _) hL)
      rcases hBi : B i with j | j | ⟨a, l⟩
      · simp only [ρ, abs_one, one_mul]
        exact hball z hzR (B i)
      · refine hcap _ (le_of_eq ?_)
        rw [ht, hBi]
        rfl
      · refine hcap _ (le_trans (le_of_eq ?_) ((abs_apply_le_coordinateNorm (D a z) l).trans
          (le_abs_self _)))
        rw [ht, hBi]
        rfl
    refine (Real.rpow_le_rpow_of_nonpos (div_pos ht0 (zero_lt_one.trans_le hL)) hle
      (by linarith)).trans (le_of_eq ?_)
    rw [Real.div_rpow ht0.le (zero_le_one.trans hL), div_eq_mul_inv,
      ← Real.rpow_neg (zero_le_one.trans hL), neg_sub, mul_comm]
  intro z hH hD Ω M hΩ
  have hpos : ∀ a, 0 < ρ z a := by
    rintro (i | j | ⟨a, i⟩)
    · exact one_pos
    · exact lt_min one_pos (hH j)
    · exact lt_min one_pos (coordinateNorm_pos (hD a))
  have hC : 0 ≤ max C₀ (C₀ * K₀) := le_max_of_le_left (zero_le_one.trans hC₀)
  have hconv : ∀ x, IsScaleTame ℓ (ρ z) z C₀ x →
      IsLinearScaleTame H D (max C₀ (C₀ * K₀)) z x := by
    rintro x ⟨σ, lam, hσ1, hlam, hlamσ, hlow, hhigh⟩
    refine ⟨?_, σ, lam, hlam, hlamσ.trans (le_max_left _ _), fun j => ⟨fun h => ?_, fun h => ?_⟩,
      fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
    · refine le_trans ?_ (le_max_right _ _)
      rw [← e.sum_repr x, Finset.mul_sum]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa [ℓ, ρ, Basis.coord_apply] using (hhigh (Sum.inl i) hσ1).1
    · exact hlow (Sum.inr (Sum.inl j)) ((min_le_right _ _).trans h)
    · have h1 := hhigh (Sum.inr (Sum.inl j)) (lt_min hσ1 h)
      have hle : C₀ * ρ z (Sum.inr (Sum.inl j)) ≤ max C₀ (C₀ * K₀) * H j z :=
        mul_le_mul (le_max_left _ _) (min_le_right _ _) (hpos (Sum.inr (Sum.inl j))).le hC
      exact ⟨h1.1.trans hle, h1.2.trans hle⟩
    · ext i
      have h1 := hlow (Sum.inr (Sum.inr (a, i))) ((min_le_right _ _).trans h)
      simpa [ℓ] using h1
    · have hle : ∀ i, C₀ * ρ z (Sum.inr (Sum.inr (a, i))) ≤
          max C₀ (C₀ * K₀) * coordinateNorm (D a z) := fun i =>
        mul_le_mul (le_max_left _ _) (min_le_right _ _) (hpos (Sum.inr (Sum.inr (a, i)))).le hC
      refine ⟨coordinateNorm_le fun i => ?_, ?_⟩
      · exact (hhigh (Sum.inr (Sum.inr (a, i))) (lt_min hσ1 h)).1.trans (hle i)
      · exact (hhigh (Sum.inr (Sum.inr (a, 0))) (lt_min hσ1 h)).2.trans (hle 0)
  obtain ⟨B, hB, hbound⟩ := hscale (ρ z) z hpos
    (fun a => by
      rcases a with i | j | ⟨a, i⟩
      · exact le_rfl
      · exact min_le_left _ _
      · exact min_le_left _ _)
    (fun a ha => by
      rcases a with i | j | ⟨a, i⟩
      · exact absurd ha (lt_irrefl _)
      · rw [show ρ z (Sum.inr (Sum.inl j)) = H j z from
          min_eq_right (le_of_not_gt fun h => by simp [ρ, min_eq_left h.le] at ha)]
        exact (abs_of_pos (hH j)).le
      · rw [show ρ z (Sum.inr (Sum.inr (a, i))) = coordinateNorm (D a z) from
          min_eq_right (le_of_not_gt fun h => by simp [ρ, min_eq_left h.le] at ha)]
        exact abs_apply_le_coordinateNorm (D a z) i)
    (fun a ha => by
      rcases a with i | j | ⟨a, i⟩
      · exact absurd ha (lt_irrefl _)
      · exact ⟨Sum.inr (Sum.inl j), rfl, (min_le_right _ _).trans (le_abs_self _)⟩
      · obtain ⟨l, hl⟩ := exists_abs_apply_eq_coordinateNorm (D a z)
        exact ⟨Sum.inr (Sum.inr (a, l)), rfl, (min_le_right _ _).trans hl.le⟩)
    Ω M (fun x hx => hΩ x fun i => hconv _ (hx i))
  refine hbound.trans ?_
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΩ (fun _ => 0) fun i => hconv 0
    ⟨0, 0, one_pos, le_rfl, by simp [zero_le_one.trans hC₀],
      fun a ha => absurd ha (not_le.2 (hpos a)),
      fun a _ => ⟨by simpa using mul_nonneg (zero_le_one.trans hC₀) (hpos a).le,
        by simpa using mul_nonneg (zero_le_one.trans hC₀) (hpos a).le⟩⟩)
  rw [mul_comm C₀ M, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC₀)) hM
  refine le_of_eq_of_le (Finset.prod_congr rfl fun i _ => ?_)
    (Finset.single_le_sum (f := fun B : Fin N → Fin N ⊕ J ⊕ (K × Fin (n + 1)) =>
        ∏ i, |ρ z (B i)| ^ (ε - 1))
      (fun B _ => Finset.prod_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hB⟩))
  rw [abs_of_pos (hpos _)]

end BVBFV
