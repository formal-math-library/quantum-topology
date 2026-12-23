import Canon.CobordismGeneral.Generation.Proofs.Models.BirthModel

/-!
# Straight births are birth models

The intervals and critical values of a straight birth meet the conditions of a birth model, so with
a family of framings they give profile models.

## Main results

* `CobordismGeneral.Generation.IsStraightBirth.isBirthModel`: the conditions of a model hold.
-/

open Set Canon Canon.Bordism CobordismLow CobordismLow.Sites

namespace CobordismGeneral.Generation

variable {P : Type} [TopologicalSpace P] {j i m : ℕ} {k : Fin (j + 2) → ℕ} {D : MovingGrid P k}
  {μ : ℝ × P → ℝ} {p q : C(P, ℝ)}

/-- **A straight birth meets the conditions of a birth model.** -/
theorem IsStraightBirth.isBirthModel (h : IsStraightBirth i D μ p q) (o : Option (Fin m)) :
    IsBirthModel i D μ o where
  smooth := h.fold.smooth
  untimed _ := h.untimed
  row _ r hr hr' c s t ht X hX := h.row r hr hr' c s t ht X hX
  first _ s X hX hT c hc := by
    have hI : X ∈ Ioo (p s) (q s) := h.fold.mem_Ioo_of_mem_span fun r ↦ by
      fin_cases r
      exacts [hX, hT]
    rcases h.fold.first s c with hle | hle
    · exact hI.1.not_ge (hc.2.trans hle)
    · exact hI.2.not_ge (hle.trans hc.1)
  last _ s X hX hT hd c hc := by
    have hI : X ∈ Ioo (p s) (q s) := h.fold.mem_Ioo_of_mem_span fun r ↦ by
      fin_cases r
      exacts [hX, hT]
    exact (h.fold.rise s X (Ioo_subset_Icc_self hI) c hc).ne' hd

end CobordismGeneral.Generation
