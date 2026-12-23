/-
Bounded parts of the model around the standard tube.
-/
import Canon.Lemmas.BareCurves.Tube.ModelRigid
import Canon.Lemmas.BareCurves.Tube.ModelTube

/-!
# Bounded parts of the model

The model around the standard tube has a bounded part with all holomorphic curves. In it lies the
standard tube, which does not meet the curves with boundary on the third Lagrangian.

## Main definitions

* `BareCurves.modelBox`: the bounded part.
* `BareCurves.modelCore`: the annulus in the middle of the tube.

## Main results

* `BareCurves.isCompact_closure_modelBox`, `BareCurves.closure_range_modelTube_subset`: the closure
  of the bounded part is compact, and it contains the tube.
* `BareCurves.notMem_closure_range_modelTube`: the curves with boundary on the third Lagrangian do
  not meet the tube.
-/

open Set

noncomputable section

namespace BareCurves

/-- The part of the model in which its holomorphic curves lie. -/
def modelBox : Set modelSpace := {z | ‖z.1 0‖ ∈ Ioo (1 / 8) 16 ∧ ‖z.1 1‖ < 6 ∧ ‖z.1 2‖ < 6}

/-- The annulus in the middle of the tube. -/
def modelCore : Set modelSpace := {z | ‖z.1 0‖ ∈ Icc 1 2 ∧ z.1 1 = 0 ∧ z.1 2 = 0}

private theorem continuous_coordinate (k : Fin 3) : Continuous fun z : modelSpace => z.1 k :=
  (continuous_apply k).comp continuous_subtype_val

theorem isOpen_modelBox : IsOpen modelBox :=
  (isOpen_Ioo.preimage (continuous_coordinate 0).norm).inter
    ((isOpen_lt (continuous_coordinate 1).norm continuous_const).inter
      (isOpen_lt (continuous_coordinate 2).norm continuous_const))

/-- Closed boxes in the model are compact. -/
theorem isCompact_closedBox {a b c : ℝ} (ha : 0 < a) :
    IsCompact {z : modelSpace | ‖z.1 0‖ ∈ Icc a b ∧ ‖z.1 1‖ ≤ c ∧ ‖z.1 2‖ ≤ c} := by
  have h1 : IsCompact {z : Fin 3 → ℂ | ‖z 0‖ ∈ Icc a b ∧ ‖z 1‖ ≤ c ∧ ‖z 2‖ ≤ c} := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_Icc.preimage (continuous_apply 0).norm).inter
        ((isClosed_le (continuous_apply 1).norm continuous_const).inter
          (isClosed_le (continuous_apply 2).norm continuous_const)))
      ((Metric.isBounded_closedBall (x := 0) (r := max b c)).subset fun z hz => ?_)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg]
    · intro k
      fin_cases k
      exacts [le_max_of_le_left hz.1.2, le_max_of_le_right hz.2.1, le_max_of_le_right hz.2.2]
    · exact le_max_of_le_left (ha.le.trans (hz.1.1.trans hz.1.2))
  rw [Subtype.isCompact_iff]
  convert h1 using 1
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    exact ⟨⟨z, fun h0 => (ha.trans_le hz.1.1).ne' (by rw [h0, norm_zero])⟩, hz, rfl⟩

theorem isCompact_closure_modelBox : IsCompact (closure modelBox) :=
  (isCompact_closedBox (a := 1 / 8) (b := 16) (c := 6) (by norm_num)).closure_of_subset fun _ h =>
    ⟨Ioo_subset_Icc_self h.1, h.2.1.le, h.2.2.le⟩

theorem isCompact_modelCore : IsCompact modelCore := by
  simpa [modelCore] using isCompact_closedBox (a := 1) (b := 2) (c := 0) one_pos

/-- The tube in the model. -/
theorem mem_range_modelTube {ρ : ℝ} (hρ : ρ ≠ 0) {z : modelSpace} :
    z ∈ range (modelTube ρ) ↔ ‖z.1 0‖ ∈ Ioo (1 / 2) 4 ∧ ‖slopeCoordinate ρ (z.1 1)‖ < 1 ∧
      ‖slopeCoordinate ρ (z.1 2)‖ < 1 := by
  have h1 (w : ℂ) : slopeCoordinate ρ (w.re + ρ * w.im * Complex.I) = w := by
    apply Complex.ext <;> simp [slopeCoordinate_apply, hρ]
  have h2 (w : ℂ) : (slopeCoordinate ρ w).re + ρ * (slopeCoordinate ρ w).im * Complex.I = w := by
    apply Complex.ext <;> simp [slopeCoordinate_apply, hρ]
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨h3, h4, h5⟩ := w.2
    exact ⟨h3, by simpa [modelTube, h1] using h4, by simpa [modelTube, h1] using h5⟩
  · rintro ⟨h3, h4, h5⟩
    refine ⟨⟨![z.1 0, slopeCoordinate ρ (z.1 1), slopeCoordinate ρ (z.1 2)], h3, h4, h5⟩,
      Subtype.ext ?_⟩
    funext k
    fin_cases k
    exacts [rfl, h2 _, h2 _]

theorem modelCore_subset_range_modelTube {ρ : ℝ} (hρ : ρ ≠ 0) :
    modelCore ⊆ range (modelTube ρ) := fun z hz => by
  rw [mem_range_modelTube hρ, hz.2.1, hz.2.2, map_zero, norm_zero]
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, one_pos, one_pos⟩

private theorem closure_subset {ρ : ℝ} (hρ : ρ ≠ 0) : closure (range (modelTube ρ)) ⊆
    {z | ‖z.1 0‖ ∈ Icc (1 / 2) 4 ∧ ‖slopeCoordinate ρ (z.1 1)‖ ≤ 1 ∧
      ‖slopeCoordinate ρ (z.1 2)‖ ≤ 1} := by
  refine closure_minimal (fun z hz => ?_)
    ((isClosed_Icc.preimage (continuous_coordinate 0).norm).inter ((isClosed_le
      ((slopeCoordinate ρ).continuous.comp (continuous_coordinate 1)).norm continuous_const).inter
        (isClosed_le ((slopeCoordinate ρ).continuous.comp (continuous_coordinate 2)).norm
          continuous_const)))
  obtain ⟨h1, h2, h3⟩ := (mem_range_modelTube hρ).1 hz
  exact ⟨Ioo_subset_Icc_self h1, h2.le, h3.le⟩

/-- The tube lies in the bounded part of the model. -/
theorem closure_range_modelTube_subset {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) :
    closure (range (modelTube ρ)) ⊆ modelBox := by
  have h2 (z : ℂ) (hz : ‖slopeCoordinate ρ z‖ ≤ 1) : ‖z‖ < 6 := by
    refine (le_trans ?_ hz).trans_lt (by norm_num)
    rw [slopeCoordinate_apply, Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
    refine Real.sqrt_le_sqrt (add_le_add_right (sq_le_sq.2 ?_) _)
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) ((one_le_inv₀ h0).2 h1 |>.trans (le_abs_self _))
  refine (closure_subset h0.ne').trans fun z h => ⟨⟨?_, ?_⟩, h2 _ h.2.1, h2 _ h.2.2⟩
  · linarith [h.1.1]
  · linarith [h.1.2]

theorem modelSlope_le_one (t v : ℝ) : modelSlope t v ≤ 1 := by
  have h := mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg t)
    (Real.smoothTransition.nonneg (4 * v - 1))) (Real.smoothTransition.nonneg (2 - v / 4))
  rw [modelSlope]
  linarith

/-- The curves with boundary on the third Lagrangian do not meet the tube. -/
theorem notMem_closure_range_modelTube {t x : ℝ} (ht : t = 0 ∨ t = 1) (hx : x ∈ modelPoints t)
    {z : modelSpace} (hz : z ∈ modelPiece x (modelSlope t x)) :
    z ∉ closure (range (modelTube (modelSlope t 2))) := by
  intro h
  obtain ⟨h1, h2, h3⟩ := closure_subset (modelSlope_pos t 2).ne' h
  obtain ⟨h4, h5, -⟩ := hz
  have hx0 : 0 < x := by rcases hx with hx | hx | hx <;> linarith [hx.1]
  rw [h4, Complex.norm_real, Real.norm_of_nonneg hx0.le] at h1
  rw [modelSlope_eq t h1] at h5
  have h6 : ‖slopeCoordinate (modelSlope t 2) (z.1 1) ^ 2 +
      slopeCoordinate (modelSlope t 2) (z.1 2) ^ 2‖ ≤ 1 ^ 2 + 1 ^ 2 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    all_goals
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (by assumption) 2
  have h7 (l : ℝ) (w : ℂ) : slopeCoordinate l w = w.re + l⁻¹ * w.im * Complex.I := by
    apply Complex.ext <;> simp [slopeCoordinate_apply]
  rw [h7, h7] at h6
  refine absurd (h5 ▸ h6) (not_le.2 ?_)
  rw [Complex.norm_real]
  rcases ht with rfl | rfl
  · rw [modelSlope_zero]
    norm_num
  · rw [modelSlope_one ⟨by norm_num, by norm_num⟩]
    norm_num

end BareCurves
