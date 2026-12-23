/-
A handle of index two as a product of two discs.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.PlaneCharts
import Canon.FurtherTheorems.TuraevShadow.Proofs.HandleRegions

/-!
# Disc coordinates on a handle of index two

A homeomorphism carries the cube `[-1, 1]⁴` to the product of two unit discs, the attaching region
to the product of a circle and a disc, and the free region to that of a disc and a circle.

## Main results

* `FurtherTheorems.ShadowExistence.exists_discCoordinates`
-/

open Set Metric Geometry.SimplicialComplex

namespace FurtherTheorems.ShadowExistence

/-- A square is the unit disc for the greatest coordinate. -/
theorem norm_le_one_iff {u : Fin 2 → ℝ} : ‖u‖ ≤ 1 ↔ |u 0| ≤ 1 ∧ |u 1| ≤ 1 := by
  simp [pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_two]

/-- The points of the boundary of the square. -/
theorem norm_eq_one_iff {u : Fin 2 → ℝ} :
    ‖u‖ = 1 ↔ (|u 0| ≤ 1 ∧ |u 1| ≤ 1) ∧ (|u 0| = 1 ∨ |u 1| = 1) := by
  constructor
  · intro h
    refine ⟨norm_le_one_iff.1 h.le, ?_⟩
    by_contra! hne
    have h1 := norm_le_one_iff.1 h.le
    refine ((pi_norm_lt_iff one_pos).2 fun i => ?_).ne h
    fin_cases i
    · exact h1.1.lt_of_ne hne.1
    · exact h1.2.lt_of_ne hne.2
  · rintro ⟨h, h'⟩
    refine le_antisymm (norm_le_one_iff.2 h) ?_
    rcases h' with h' | h'
    · exact h'.ge.trans (norm_le_pi_norm u 0)
    · exact h'.ge.trans (norm_le_pi_norm u 1)

/-- The first and the last two coordinates. -/
def splitCoordinates : (Fin 4 → ℝ) ≃ₜ (Fin 2 → ℝ) × (Fin 2 → ℝ) where
  toFun p := (![p 0, p 1], ![p 2, p 3])
  invFun q := ![q.1 0, q.1 1, q.2 0, q.2 1]
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv q := by ext i <;> fin_cases i <;> rfl
  continuous_toFun := by
    refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_) <;> fin_cases i <;>
      exact continuous_apply _
  continuous_invFun := by
    have h1 (i : Fin 2) : Continuous fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.1 i :=
      (continuous_apply i).comp continuous_fst
    have h2 (i : Fin 2) : Continuous fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.2 i :=
      (continuous_apply i).comp continuous_snd
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [h1 0, h1 1, h2 0, h2 1]

/-- **Disc coordinates.**  The cube is a product of two discs, with the attaching region and the
free region as the products of the boundary of one of them with the other. -/
theorem exists_discCoordinates : ∃ Φ : (Fin 4 → ℝ) ≃ₜ ℂ × ℂ, ∀ p,
    (p ∈ Icc (-1 : Fin 4 → ℝ) 1 ↔ ‖(Φ p).1‖ ≤ 1 ∧ ‖(Φ p).2‖ ≤ 1) ∧
      (p ∈ attachingRegion 4 2 ↔ ‖(Φ p).1‖ = 1 ∧ ‖(Φ p).2‖ ≤ 1) ∧
        (p ∈ freeRegion ↔ ‖(Φ p).1‖ ≤ 1 ∧ ‖(Φ p).2‖ = 1) := by
  obtain ⟨Q, hQ⟩ := Manifold3.SeifertIsotopy.exists_normHomeomorph
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Fin 2 → ℝ) (F := ℂ) (by simp))
  refine ⟨splitCoordinates.trans (Q.prodCongr Q), fun p => ?_⟩
  have h1 : ‖((splitCoordinates.trans (Q.prodCongr Q)) p).1‖ = ‖![p 0, p 1]‖ := hQ _
  have h2 : ‖((splitCoordinates.trans (Q.prodCongr Q)) p).2‖ = ‖![p 2, p 3]‖ := hQ _
  rw [h1, h2]
  simp only [norm_le_one_iff, norm_eq_one_iff, freeRegion, attachingRegion, mem_ofPred_eq, mem_Icc,
    Pi.le_def, Fin.forall_fin_succ, Fin.exists_fin_succ, abs_le]
  simp
  tauto

end FurtherTheorems.ShadowExistence
