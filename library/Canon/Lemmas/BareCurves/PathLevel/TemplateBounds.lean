/-
Bounds for combinations of templates along a path.
-/
import Canon.Lemmas.BareCurves.Chain.Move
import Canon.Lemmas.BareCurves.NearbyTimes

/-!
# Bounds for combinations of templates

## Main result

* `BareCurves.IsTemplate.exists_forall_isWithin_mul_norm`: combinations of templates are bounded by
  their coefficients, uniformly for the times of an interval.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X} {L : Set X}

/-- Combinations of templates are bounded by their coefficients, uniformly for the times of an
interval. -/
theorem IsTemplate.exists_forall_isWithin_mul_norm {N : ℕ} {R : Fin N → EndoField E X}
    (hR : IsTemplate L R) (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hσ' : IsContinuousFamily σ J) : ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ (c : Fin N → ℝ) x,
      IsWithin (σ t) (J t) (C * ‖c‖) x (∑ j, c j • R j x) 0 := by
  obtain ⟨K, hK, -, hRK⟩ := hR.exists_support
  have h0 {x} (hx : x ∉ K) (c : Fin N → ℝ) : ∑ j, c j • R j x = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hRK j x hx, smul_zero]
  have hnn (t x) (v : E) : 0 ≤ (σ t).toFun x ![v, J t x v] :=
    apply_nonneg_of_isTamed (σ t) (hσ t) x v
  have hmono {t x} {B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {C C' : ℝ}
      {c : Fin N → ℝ} (h : IsWithin (σ t) (J t) (C * ‖c‖) x B 0) (hC : 0 ≤ C) (hCC : C ≤ C') :
      IsWithin (σ t) (J t) (C' * ‖c‖) x B 0 :=
    isWithin_mono (hσ t) (by positivity) (by gcongr) h
  refine isCompact_Icc.induction_on (p := fun S => ∃ C, 0 ≤ C ∧ ∀ t ∈ S, ∀ (c : Fin N → ℝ) x,
    IsWithin (σ t) (J t) (C * ‖c‖) x (∑ j, c j • R j x) 0) ⟨0, le_rfl, by simp⟩
    (fun S S' hS ⟨C, hC, h⟩ => ⟨C, hC, fun t ht => h t (hS ht)⟩)
    (fun S S' ⟨C, hC, h⟩ ⟨C', hC', h'⟩ => ⟨max C C', hC.trans (le_max_left _ _), fun t ht c x =>
      ht.elim (fun ht => hmono (h t ht c x) hC (le_max_left _ _))
        fun ht => hmono (h' t ht c x) hC' (le_max_right _ _)⟩) fun t₀ _ => ?_
  obtain ⟨δ, hδ, -, h1⟩ := hσ'.exists_forall_le_two_mul (hJ t₀).isAlmostComplexStructure (hσ t₀) hK
    one_pos
  obtain ⟨η, hη, h2⟩ := hR.exists_forall_isWithin_sum (hJ t₀).isAlmostComplexStructure (hσ t₀)
    one_pos
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (h1.and ((hJ t₀).eventually_isWithin (hσ t₀) hK hδ)),
    2 * η⁻¹, by positivity, fun t ht c x => ?_⟩
  have h4 : IsWithin (σ t₀) (J t₀) (η⁻¹ * ‖c‖) x (∑ j, c j • R j x) 0 := by
    refine (isWithin_iff_structureNorm (hσ t₀) (by positivity)).2 fun v => ?_
    obtain hc | hc := (norm_nonneg c).eq_or_lt
    · have h5 : ∑ j, c j • R j x = 0 := Finset.sum_eq_zero fun j _ => by
        rw [congrFun (norm_eq_zero.1 hc.symm) j, Pi.zero_apply, zero_smul]
      rw [h5, ← hc, mul_zero, zero_mul, sub_zero]
      exact (map_zero (structureNorm (hσ t₀) x)).le
    have h5 := (isWithin_iff_structureNorm (hσ t₀) zero_le_one).1
      (h2 0 ((η * ‖c‖⁻¹) • c) (by
        rw [sub_zero, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
          inv_mul_cancel₀ hc.ne', mul_one]) x) v
    have h6 : (∑ j, ((η * ‖c‖⁻¹) • c) j • R j x - ∑ j, (0 : Fin N → ℝ) j • R j x) v =
        (η * ‖c‖⁻¹) • (∑ j, c j • R j x - 0) v := by
      have h7 : ∑ j, ((η * ‖c‖⁻¹) • c) j • R j x = (η * ‖c‖⁻¹) • ∑ j, c j • R j x := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
      have h8 : ∑ j, (0 : Fin N → ℝ) j • R j x = 0 := Finset.sum_eq_zero fun j _ => zero_smul _ _
      rw [h7, h8, sub_zero, sub_zero]
      rfl
    rw [h6] at h5
    replace h5 := (map_smul_eq_mul (structureNorm (hσ t₀) x) (η * ‖c‖⁻¹)
      ((∑ j, c j • R j x - 0) v)).symm.trans_le h5
    rw [Real.norm_of_nonneg (by positivity), one_mul] at h5
    calc _ = η⁻¹ * ‖c‖ * (η * ‖c‖⁻¹ * structureNorm (hσ t₀) x ((∑ j, c j • R j x - 0) v)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  intro v
  by_cases hx : x ∈ K
  · have h3 := ht.1 x hx _ (ht.2 x hx)
    have h5 := (h3 v).1
    have h6 := (h3 ((∑ j, c j • R j x - 0) v)).2
    have h7 : (2 * η⁻¹ * ‖c‖) ^ 2 = 4 * (η⁻¹ * ‖c‖) ^ 2 := by ring
    rw [h7]
    nlinarith [sq_nonneg (η⁻¹ * ‖c‖), h4 v]
  · rw [h0 hx, sub_zero]
    exact ((σ t).toFun x).map_coord_zero 0 rfl |>.trans_le (mul_nonneg (sq_nonneg _) (hnn t x v))

end BareCurves
