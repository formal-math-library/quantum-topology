import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Blend
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.StarPart
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.LabelledPatch

/-!
# The stages of deformations of star families

A family moving to standard positions has at each time the chart of the fold of the data.  In a
family without critical points the fold of a chart has none, and a straight fold without critical
values over the box rises between its two times.

## Main definitions

* `CobordismLow.Sites.IsModelPatch.blendedChart`: the chart of the moving family.

## Main results

* `CobordismLow.Sites.BirthChart.forall_deriv_ne_zero_of_noCritical`: without critical points the
  fold has none.
* `CobordismLow.Sites.IsStraightFold.deriv_pos_of_ne_zero`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (value)

noncomputable section

namespace CobordismLow.Sites

variable {m N : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory} {ε : ℝ}
  {σ : StructuredFamily (fieldStructure labelType) m k a}

/-- In a family without critical points the fold of a chart has none. -/
theorem BirthChart.forall_deriv_ne_zero_of_noCritical (C : BirthChart ε σ)
    (h : HasCriticalPointsIn (fun _ ↦ False) σ) (s : Canon.TopologicalSimplex a.len) {x : ℝ}
    (hx : x ∈ C.foldSet s) : deriv (fun y ↦ C.profile (y, s)) x ≠ 0 :=
  C.forall_deriv_ne_zero_of_earlier (fun _ _ _ _ _ _ h ↦ h) (fun _ _ _ _ _ _ _ ↦ id)
    (fun _ _ _ _ _ _ _ _ ↦ id) h s hx

/-- A straight fold without critical values over the box rises between the two times. -/
theorem IsStraightFold.deriv_pos_of_ne_zero {P : Type} [TopologicalSpace P] {D : MovingGrid P k}
    {μ : ℝ × P → ℝ} {p q : C(P, ℝ)} (h : IsStraightFold D μ p q) {s : P}
    (hne : ∀ X ∈ spanFold D μ s, deriv (fun x ↦ μ (x, s)) X ≠ 0) {X : ℝ}
    (hX : X ∈ Icc (p s) (q s)) : 0 < deriv (fun x ↦ μ (x, s)) X := by
  by_contra! hle
  have hc : Continuous fun Y ↦ deriv (fun x ↦ μ (x, s)) Y :=
    h.continuous_slope.comp (Continuous.prodMk_left s)
  obtain ⟨Y, hY, hY0⟩ := intermediate_value_Icc' hX.1 hc.continuousOn
    ⟨hle, (h.deriv_ends s).1.le⟩
  have hY' : Y ∈ Icc (p s) (q s) := ⟨hY.1, hY.2.trans hX.2⟩
  refine hne Y (fun r ↦ ?_) hY0
  fin_cases r
  · exact ⟨(h.inside s).1.trans_le hY'.1, hY'.2.trans_lt (h.inside s).2.2⟩
  · exact h.window s Y hY' hY0

/-- The points of the model on the fold over the box. -/
theorem foldTimes_fold_mem_iff {P : Type} [TopologicalSpace P] {D : MovingGrid P k}
    {μ : ℝ × P → ℝ} {s : P} {x : ℝ} :
    foldTimes ε μ (![x, 0], s) ∈ D.span s ↔ x ∈ spanFold D μ s := by
  simp [foldTimes, spanFold]

namespace IsModelPatch

variable {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
  {X : BirthData (Canon.TopologicalSimplex a.len) k m ε} (h : IsModelPatch σ φ X)
  (w : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len × unitInterval))

/-- The chart of the moving family. -/
def blendedChart : BirthChart ε (h.blended w) :=
  let hp := h.isPlaced.isPatchOf_labelled
    (tag := fun _ q ↦ X.tag (q.1, q.2.1)) h.continuousOn_tag w (0 : Fin 1) fun _ ↦
      Subsingleton.elim (α := Fin 1) _ _
  BirthChart.ofLevels (μ := fun z ↦ X.profile (z.1, (w z.2).1)) X.sign hp
    ((X.model.smooth.pullback (continuous_fst.comp w.continuous)).mono fun _ _ ↦ trivial)
    (fun s ↦ X.third (w s).1)
    (fun q hq ↦ ⟨(congrFun (h.times (q.1, (w q.2).1) hq) 0).trans rfl,
      (congrFun (h.times (q.1, (w q.2).1) hq) 1).trans rfl⟩)
    (fun q hq hmem ↦ by
      have e₂ : ∀ z : ((Fin h.movedPatches.coords → ℝ) × (Fin 2 → ℝ)) ×
          Canon.TopologicalSimplex b.len, (inclPoint h.movedPatches.coords z).2 = z.2 := fun z ↦ by
        rw [inclPoint_eq]
      have hv := h.isPlaced.value_labelled h.continuousOn_tag w ⟨_, hmem⟩ (i := (0 : Fin 1))
        (u := q.1) (by simp only [e₂]; exact hq) (by simp only [inclPoint_eq]; rfl)
      simp only [e₂] at hv
      refine ⟨X.frame (q.1, (w q.2).1), fun j ↦ congrFun (congrArg Prod.fst hv) j, ?_⟩
      rw [show (value (h.blended w) ⟨_, hmem⟩).2 = X.tag (q.1, (w q.2).1) from
        congrArg Prod.snd hv]
      exact X.aligned (q.1, (w q.2).1) hq)
    (fun s j v hv ↦ by
      obtain ⟨x, hx, ex⟩ := X.star.exists_level (w s).1 j v hv
      exact ⟨x, ⟨foldTimes_fold_mem_iff.2 hx, ex⟩, fun y hy ↦ X.star.unique (w s).1 j v hv y
        (foldTimes_fold_mem_iff.1 hy.1) x hx hy.2 ex⟩)
    fun s j v hv x hx ex ↦
      X.star.rise (w s).1 j v hv x (foldTimes_fold_mem_iff.1 hx) ex

/-- The fold of the chart of the moving family. -/
theorem foldSet_blendedChart (s : Canon.TopologicalSimplex b.len) :
    (h.blendedChart w).foldSet s = spanFold X.grid X.profile (w s).1 := by
  ext x
  exact foldTimes_fold_mem_iff

end IsModelPatch

end CobordismLow.Sites
