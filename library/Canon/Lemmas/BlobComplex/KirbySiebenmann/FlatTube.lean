/-
The product neighbourhood of the zeros of a flat projection.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.FibreProduct
import Canon.Lemmas.BlobComplex.KirbySiebenmann.LevelTube

/-!
# The product neighbourhood of the zeros of a flat projection

A flat projection `ℝ³ × ℝ² → ℝ²` is a product over a small square.

## Main results

* `KirbySiebenmann.IsFlatProjection.exists_tube`.
-/

open Set Topology PLTopology

namespace KirbySiebenmann

variable {f : (Fin 3 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ}

/-- **The tube round the zeros** of a flat projection. -/
theorem IsFlatProjection.exists_tube (hf : IsFlatProjection f) :
    ∃ ε > 0, ∃ e : {x | f x = 0} × Metric.ball (0 : Fin 2 → ℝ) ε ≃ₜ {x | ‖f x‖ < ε},
      (∀ p, f (e p) = p.2) ∧ ∀ p, (p.2 : Fin 2 → ℝ) = 0 → (e p).1 = p.1 := by
  obtain ⟨R, hR⟩ := hf.exists_eq
  obtain ⟨ε, hε, e, he, he0, -⟩ := exists_levelTube
    (isPLOn_norm_prod (isPLOn_norm univ) (isPLOn_norm univ) univ) hf.continuous hf.selection
    (L := LinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)) (v₀ := LinearMap.inr ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
    (fun _ => rfl) (R := max 1 R) (fun x hx => hR x.1 x.2 (by
      rcases le_max_iff.1 hx with h | h
      · obtain ⟨i, hi⟩ : ∃ i, 1 ≤ |x.1 i| := by
          by_contra! h'
          exact (((pi_norm_lt_iff one_pos).2 h').trans_le ((le_max_left _ _).trans h)).false
        exact Or.inl ⟨i, hi⟩
      · exact Or.inr ((le_max_right _ _).trans h))) hf.hasStraightSection
  let e' : PLBlob.PLHomeo ({x | f x = 0} ×ˢ Metric.ball (0 : Fin 2 → ℝ) ε) {x | ‖f x‖ < ε} :=
    e.restrict (prod_mono_right Metric.ball_subset_closedBall)
      (ofPred_subset_ofPred.2 fun _ => le_of_lt) fun p => by
      rw [mem_ofPred_eq, he]
      exact ⟨fun h => mem_ball_zero_iff.1 h.2, fun h => ⟨p.2.1, mem_ball_zero_iff.2 h⟩⟩
  exact ⟨ε, hε, (Homeomorph.Set.prod _ _).symm.trans e'.toHomeomorph, fun p => he _,
    fun p hp => he0 _ hp⟩

end KirbySiebenmann
