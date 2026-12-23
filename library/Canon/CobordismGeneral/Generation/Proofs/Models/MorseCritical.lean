import Canon.CobordismGeneral.Generation.Proofs.Models.MorseModel
import Canon.CobordismGeneral.Generation.Proofs.Models.QuadraticCritical
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseAttached

/-!
# The Morse point of a model of the step of index `c`

The data at the origin of Morse data are a Morse point of index `c` with the slope of the step,
and the rows of its framing are those the data are read by.  So the families of Morse data are in
the step of index `c`, their new points are the images of the origin, and the reading of the step
gives back the framings.

## Main results

* `CobordismGeneral.Generation.QuadraticData.IsMorseData.isMorse_centreData`,
  `isMorseStepData_centreData`, `framingRows_centreData`.
* `IsMorseData.hasCriticalPointsIn_isMorseStepData`,
  `not_hasCriticalPointsIn_isInFiltration`, `not_isCriticalIn_iff`.
* `IsMorseData.readAt_centre`: the reading is the framing.
-/

open CategoryTheory Set Function Canon Canon.Bordism CobordismLow Matrix
open CobordismLow.Opens (value)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation.QuadraticData

variable {n m c : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (n + 1) → ℕ}

/-- The data of the origin are regular. -/
theorem isRegular_centreData (X : QuadraticData n P k) (p : P) : (X.centreData p).IsRegular := by
  have hz := isRegular_ofJet (n := n + 1)
    ⟨(X.form p + (X.form p).flip, 0, 0, X.label p), fun v w ↦ by simp [add_comm]⟩
  exact ⟨hz.hessian_eq, hz.transpose_eq, fun t u ↦ by simp [centreData]⟩

variable {X : QuadraticData n P k} {B : C(P, FramingSpace c (n + 1))}
  {θ : ∀ r, Fin (k r + 1) →o Fin 2}

namespace IsMorseData

variable (h : X.IsMorseData B θ) (p : P)
include h

/-- The span of the framing splits the Hessian at the origin. -/
theorem isSplitting_centreData :
    (X.centreData p).IsSplitting c (frameProjection (B p).1) ∧
      ∀ u, frameProjection (B p).1 u = 0 → u ≠ 0 → 0 < (X.centreData p).hessian u u := by
  refine ⟨⟨frameProjection_idempotent (B p).2, dotProduct_frameProjection (B p).1,
    finrank_range_frameProjection (B p).2, fun u w ↦ ?_, fun u hu ↦ ?_⟩, fun u hu h0 ↦ ?_⟩
  · simp only [centreData, ((h.shape p).orth u w).1, ((h.shape p).orth u w).2, add_zero, and_self]
  · simp only [centreData]
    linarith [(h.shape p).neg u hu]
  · simp only [centreData]
    linarith [(h.shape p).pos u hu h0]

/-- **The origin is a Morse point of index `c`.** -/
theorem isMorse_centreData : (X.centreData p).IsMorse c :=
  ⟨(B p).le, _, (h.isSplitting_centreData p).1, (h.isSplitting_centreData p).2, by
    convert (B p).2 using 1
    exact funext fun i ↦ h.label p i⟩

/-- The negative projection at the origin is that of the framing, where there is one. -/
theorem negativeProjection_centreData :
    IsNegativeProjection (X.centreData p).hessianMatrix c
        (LinearMap.toMatrix' (frameProjection (B p).1)) ∧
      IsNegativeOn (X.centreData p).hessianMatrix
        (LinearMap.toMatrix' (frameProjection (B p).1)) := by
  obtain ⟨hs, hpos⟩ := h.isSplitting_centreData p
  refine hs.isNegativeProjection (X.isRegular_centreData p) fun u hu ↦ ?_
  rcases eq_or_ne u 0 with rfl | h0
  · simp [centreData]
  · exact (hpos u hu h0).le

/-- **The rows of the framing at the origin are those of the model.** -/
theorem framingRows_centreData : (X.centreData p).framingRows c = (B p).1 := by
  obtain ⟨hM, hneg⟩ := h.negativeProjection_centreData p
  funext i
  rw [CriticalData.framingRows_eq (B p).le, CriticalData.framingProjection_eq hM (Or.inl hneg),
    LinearMap.toMatrix'_mulVec]
  exact h.label p i

/-- **The origin has the slope of the step.** -/
theorem isMorseSlope_centreData : (X.centreData p).IsMorseSlope c := by
  intro hc Q hQ u hu hneg
  obtain ⟨hM, hMneg⟩ := h.negativeProjection_centreData p
  obtain rfl := hM.eq_of_isNegativeOn hQ hMneg
  simp only [CriticalData.morsePairing, centreData] at hneg ⊢
  refine ((h.shape p).slope hc u hu (by linarith)).trans_eq (Eq.symm ?_)
  refine Fintype.sum_of_injective (fun i : Fin c ↦ (⟨n + i - c, by omega⟩ : Fin n))
    (fun i j e ↦ Fin.ext (by simp only [Fin.mk.injEq] at e; omega)) _
    (fun j ↦ X.rows p u j * timedRow (B p).1 u j) (fun j hj ↦ ?_) fun i ↦ ?_
  · have hlt : (j : ℕ) + c < n := by
      by_contra hle
      exact hj ⟨⟨(j : ℕ) + c - n, by omega⟩, Fin.ext (by simp only; omega)⟩
    rw [(h.shape p).untimed u j (by rw [morseStart, if_pos hc]; omega), zero_mul]
  · rw [timedRow_apply_row (B p).1 u (i := i) (by simp only; omega), LinearMap.toMatrix'_mulVec,
      h.label p i]
    congr 1
    rw [show (rowDir i : Fin (n + 1)) = Fin.castSucc ⟨n + i - c, by omega⟩ from
      Fin.ext (by simp [val_rowDir]), Fin.snoc_castSucc]

/-- The data of the origin are allowed at the step. -/
theorem isMorseStepData_centreData : IsMorseStepData c (X.centreData p) :=
  ⟨CriticalData.IsMorse.isBeforeBirths (h.isMorse_centreData p) le_rfl,
    h.isMorseSlope_centreData p⟩

/-- The data of the origin are outside the class before the step. -/
theorem not_isInFiltration_centreData {l : ℕ} (hl : l ≤ c) :
    ¬ CriticalData.IsInFiltration l (X.centreData p) :=
  CriticalData.IsMorse.not_isInFiltration (X.isRegular_centreData p) (h.isMorse_centreData p) hl

omit p

variable [T2Space P] (β : Fin m) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

/-- **A family of Morse data is in the step of its index.** -/
theorem hasCriticalPointsIn_isMorseStepData :
    HasCriticalPointsIn (IsMorseStepData c) (h.admissible.family β g) :=
  h.admissible.hasCriticalPointsIn β g (isOpenCondition_morseStep c).isKernelDetermined
    h.isMorseStepData_centreData

/-- The origin is outside the class before the step. -/
theorem not_isCriticalIn_centre {l : ℕ} (hl : l ≤ c) (s : Canon.TopologicalSimplex a.len) :
    ¬ IsCriticalIn (CriticalData.IsInFiltration l) (h.admissible.family β g)
      ⟨_, h.admissible.centrePoint_mem β g s⟩ := fun hs ↦ by
  obtain ⟨c', hc, hcrit, hdata, -⟩ := h.admissible.exists_chart_centre β g s
  have := hs c' hc hcrit
  rw [hdata] at this
  exact h.not_isInFiltration_centreData (g s) hl this

/-- **The new points are the images of the origin.** -/
theorem not_isCriticalIn_iff {l : ℕ} (hl : l ≤ c) (q : (h.admissible.family β g).family.total) :
    ¬ IsCriticalIn (CriticalData.IsInFiltration l) (h.admissible.family β g) q ↔
      q.1.1 = X.centrePoint (g q.1.2) := by
  refine ⟨fun hq ↦ (h.admissible.isCentre_iff β g _ _).1 (isCentre_of_not_isCriticalIn hq),
    fun he ↦ ?_⟩
  obtain ⟨⟨e, s⟩, hq⟩ := q
  obtain rfl : e = X.centrePoint (g s) := he
  exact h.not_isCriticalIn_centre β g hl s

/-- **A family of Morse data is outside the class before its index.** -/
theorem not_hasCriticalPointsIn_isInFiltration {l : ℕ} (hl : l ≤ c) :
    ¬ HasCriticalPointsIn (CriticalData.IsInFiltration l) (h.admissible.family β g) := fun hs ↦
  h.not_isCriticalIn_centre β g hl (stdSimplex.vertex 0) (hs _)

/-- **The reading at the origin is the framing.** -/
theorem readAt_centre (q : (h.admissible.family β g).family.total)
    (hq : q.1.1 = X.centrePoint (g q.1.2)) :
    readAt (fun J ↦ J.framingRows c) (h.admissible.family β g) q = (B (g q.1.2)).1 := by
  obtain ⟨⟨e, s⟩, hmem⟩ := q
  obtain rfl : e = X.centrePoint (g s) := hq
  obtain ⟨c', hc, hcrit, hdata, -⟩ := h.admissible.exists_chart_centre β g s
  rw [readAt_eq (isReadable_framingRows c) (p := ⟨_, hmem⟩) hc hcrit, hdata,
    h.framingRows_centreData]

end IsMorseData

end CobordismGeneral.Generation.QuadraticData
