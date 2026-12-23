import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedGrid
import Canon.CobordismGeneral.Generation.Proofs.Exports.TurnedCorner

/-!
# The corner of a birth in the shifted placement, turned round

The turned profiles stay between `-61` and `100` over the intervals of the turned corner.  So with
the square of the time before they give planar models of the corner in `j + 3` directions, joining
that of the birth to that of the mirrored one, and the minimum is their only critical point.

## Main results

* `CobordismGeneral.Generation.turnedProfile_mem_bounds`: the values over the corner.
* `CobordismGeneral.Generation.isPlanarModel_shiftedTurned`: the models.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow CobordismLow.Sites
open CobordismLow.Local (Index vertexMap)

noncomputable section

namespace CobordismGeneral.Generation

/-- The turned profiles over the intervals of the corner. -/
theorem turnedProfile_mem_bounds {c X : ℝ} (h₁ : -1 ≤ c) (h₂ : c ≤ 1) (hX : X ∈ Icc (-4 : ℝ) 4) :
    turnedProfile c X ∈ Icc (-61 : ℝ) 100 := by
  have hc : -5 ≤ c * (X - c) ∧ c * (X - c) ≤ 4 := by
    constructor <;> nlinarith [hX.1, hX.2, mul_nonneg (sub_nonneg.2 h₂) (sub_nonneg.2 hX.1),
      mul_nonneg (sub_nonneg.2 h₂) (sub_nonneg.2 hX.2), mul_nonneg (sub_nonneg.2 h₁)
      (sub_nonneg.2 hX.1), mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 hX.2)]
  have hsq : (X - c) ^ 2 ≤ 25 := by nlinarith [hX.1, hX.2]
  rw [show turnedProfile c X = -1 + (X - c) ^ 2 * (3 + c * (X - c)) / 2 by
    simp only [turnedProfile]; ring]
  constructor <;> nlinarith [hc.1, hc.2, sq_nonneg (X - c), hsq]

variable {j m : ℕ} {P : Type} [TopologicalSpace P] (f : C(P, ℝ))
  (hf : ∀ s, f s ∈ Icc (-1 : ℝ) 1)

/-- **The turned corner in the shifted placement is a planar model.** -/
theorem isPlanarModel_shiftedTurned {c : ℕ} {B : C(P, FramingSpace (c + 2) (j + 3))}
    (hc : c ≤ j + 1) {d : Index (j + 3)} (z : Index.mk 1 (cubePairIndex (j + 1)) ⟶ d)
    (hz : Local.face z ∈ cubeCorner (j + 1)) (ho : (colour z).isSome) :
    IsPlanarModel (faceGrid (shiftedGrid (turnedGrid f hf) j) z)
      (shiftedProfile fun q ↦ turnedProfile (f q.2) q.1) B := by
  have h := isTurnedFace_cubeCorner f hf (j + 1) z hz
  obtain ⟨u, v, hu, hv, hu0, hv2, -⟩ := h.exists_vertices ho
  refine isPlanarModel_shiftedGrid (turnedGrid f hf) _ h.isBirthModel.smooth hc (fun s ↦ ?_)
    (fun s X hX ↦ ?_) (h.isBirthModel.first ho) fun s X hX hd y hI ↦ ?_
  · have e₀ := (hv 0 s).1
    have e₁ := (hv (Fin.last _) s).2
    simp only [MovingGrid.reindex] at e₀ e₁ ⊢
    refine ⟨le_of_le_of_eq ?_ e₀.symm, le_of_eq_of_le e₁ ?_⟩
    · generalize v 0 = a
      fin_cases a <;> norm_num
    · generalize v (Fin.last _) = a
      fin_cases a <;> norm_num
  · refine turnedProfile_mem_bounds (hf s).1 (hf s).2 ?_
    have e₀ := (hu 0 s).1
    have e₁ := (hu (Fin.last _) s).2
    have hlo : turnedLo (f s) 1 ≤ turnedLo (f s) (u 0) := monotone_turnedLo (hf s).1 (hf s).2
      ((by decide : ∀ a : Fin 4, a ≠ 0 → (1 : Fin 4) ≤ a) _ (hu0 0))
    have hhi : turnedHi (f s) (u (Fin.last _)) ≤ turnedHi (f s) 3 :=
      monotone_turnedHi (hf s).1 (hf s).2 (Fin.le_last _)
    have h₁ : (-4 : ℝ) ≤ turnedLo (f s) 1 := by
      simp only [turnedLo, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith [(hf s).1]
    have h₂ : turnedHi (f s) 3 ≤ 4 := by
      simp [turnedHi]
      linarith [(hf s).2]
    exact ⟨(h₁.trans hlo).trans (e₀.symm.trans_le hX.1.le),
      (hX.2.le.trans_eq e₁).trans (hhi.trans h₂)⟩
  · obtain ⟨-, e⟩ := h.eq_of_critical ho hX hd
    have e₀ := (hv y s).1
    have e₁ := (hv y s).2
    simp only [MovingGrid.reindex] at e₀ e₁ hI
    rw [e] at hI
    generalize v y = a at e₀ e₁
    have h₀ : (![-3, 1 / 16, 2] : Fin 3 → ℝ) a ≤ -1 := le_of_eq_of_le e₀.symm hI.1
    have h₁ : (-1 : ℝ) ≤ (![-2, 1 / 8, 3] : Fin 3 → ℝ) a := le_of_le_of_eq hI.2 e₁
    fin_cases a <;> first | (norm_num at h₀; done) | (norm_num at h₁)

end CobordismGeneral.Generation
