import Canon.CobordismGeneral.Slices.Proofs.Straighten
import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily
import Canon.CobordismLow.Structured.Proofs.Opens.Fields

/-!
# Straightening bordisms with frames as fields

Straightening in the last time, for families whose field is a frame, so that moves of the ambient
space and pullbacks along maps of parameters apply to straightened families.  The last times of a
frame are kept, each earlier time changes along them, and a chart bound is kept.

## Main definitions

* `CobordismProgram.Walls.toFraming σ`, `toFrames σ`: between frames as fields and framings.
* `CobordismProgram.Walls.straightenFrames σ h u`: the family at a stage of straightening.

## Main results

* `CobordismProgram.Walls.straightenFrames_eq_self`, `straightenFrames_reindex`.
* `CobordismProgram.Walls.timesRow_upperFrame_straightTime`: the earlier times of a straightened
  frame.
* `CobordismProgram.Walls.isChartBound_straightenFrames`.
-/

open CategoryTheory Set Canon Canon.Bordism Matrix
open CobordismLow (Opens.value)
open CobordismLow.Slices (IsRegular)
open CobordismLow.Generic (IsChartBound)
open CobordismGeneral.Slices (lastTimes straighten straightTime straightGrid rate
  isUpperTimeChange_straight straighten_eq_self straighten_reindex timesLift_last_eq
  fibreDeriv_straightTime)

noncomputable section

namespace CobordismProgram.Walls

variable {n m N : ℕ} {a b : SimplexCategory}

/-- The times of one direction of a tuple of vectors. -/
def timesRow {r : ℕ} (i : Fin n) (w : Fin r → Ambient n) (j : Fin r) : ℝ := (w j).2 i

/-- A family with a frame as field, with its framing. -/
def toFraming {k : Fin n → ℕ} (σ : StructuredFamily (fieldStructure (frameType n n)) m k a) :
    StructuredFamily (framingStructure n) m k a :=
  let φ : TangentField (frameType n n) σ.family.total := σ.str
  ⟨σ.family,
    { vec := φ.value
      continuous_vec := φ.continuous_value
      linearIndependent := fun p ↦ (φ.isAdmissible p).1
      span_eq := fun p ↦ by
        obtain ⟨hrank, hfin⟩ := σ.family.finrank_verticalTangent_total p.2
        refine Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.2 (range_subset_iff.2 (φ.isAdmissible p).2)) ?_
        rw [finrank_span_eq_card (φ.isAdmissible p).1, hrank, Fintype.card_fin] }⟩

/-- Taking the framing commutes with reindexing. -/
theorem toFraming_reindex {k : Fin n → ℕ}
    (σ : StructuredFamily (fieldStructure (frameType n n)) m k b) (f : a ⟶ b) :
    toFraming (σ.reindex some (fun _ ↦ OrderHom.id) f) =
      (toFraming σ).reindex some (fun _ ↦ OrderHom.id) f :=
  StructuredFamily.eq_of_vec_eq rfl fun _ _ _ ↦ rfl

/-- A framed family, with its frame as field. -/
def toFrames {k : Fin n → ℕ} (σ : StructuredFamily (framingStructure n) m k a) :
    StructuredFamily (fieldStructure (frameType n n)) m k a :=
  ⟨σ.family, Framing.toTangentField σ.str⟩

variable {k : Fin (n + 1) → ℕ}
  (σ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m k a)

/-- A family with a frame as field at a stage of straightening. -/
def straightenFrames (h : IsRegular σ.family)
    (u : C(Canon.TopologicalSimplex a.len, unitInterval)) :
    StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m k a :=
  toFrames (straighten (toFraming σ) h u)

/-- At the first stage nothing changes. -/
theorem straightenFrames_eq_self (h : IsRegular σ.family)
    (u : C(Canon.TopologicalSimplex a.len, unitInterval)) (hu : ∀ s, (u s : ℝ) = 0) :
    straightenFrames σ h u = σ := by
  rw [straightenFrames, straighten_eq_self (toFraming σ) h u hu]
  exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

/-- Straightening commutes with reindexing along maps of parameters. -/
theorem straightenFrames_reindex
    (σ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m k b)
    (h : IsRegular σ.family) (u : C(Canon.TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b) :
    (straightenFrames σ h u).reindex some (fun _ ↦ OrderHom.id) f =
      straightenFrames (σ.reindex some (fun _ ↦ OrderHom.id) f) (h.reindex _ _ _)
        (u.comp (Canon.TopologicalSimplex.map f)) := by
  have key : ∀ S T : StructuredFamily (framingStructure (n + 1)) m k a, S = T →
      ∀ (hS : IsRegular S.family) (hT : IsRegular T.family)
        (u : C(Canon.TopologicalSimplex a.len, unitInterval)),
        toFrames (straighten S hS u) = toFrames (straighten T hT u) := by
    rintro S T rfl hS hT u
    rfl
  refine Eq.trans (b := toFrames ((straighten (toFraming σ) h u).reindex some
    (fun _ ↦ OrderHom.id) f)) (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl) ?_
  exact (congrArg toFrames (straighten_reindex (toFraming σ) h u f)).trans
    (key _ _ (toFraming_reindex σ f).symm _ _ _)

/-- The point of the family under a point of the straightened one. -/
theorem timePoint_mem_of_straightenFrames (h : IsRegular σ.family)
    (u : C(Canon.TopologicalSimplex a.len, unitInterval))
    (q : (straightenFrames σ h u).family.total) :
    timePoint (straightTime σ.family.intervals u) q.1 ∈ σ.family.total :=
  StructuredFamily.timePoint_mem_total
    (isUpperTimeChange_straight (toFraming σ) h u).isTimeChange q.2

/-- The frame at a point of a straightened family. -/
theorem value_straightenFrames (h : IsRegular σ.family)
    (u : C(Canon.TopologicalSimplex a.len, unitInterval))
    (q : (straightenFrames σ h u).family.total) :
    Opens.value (straightenFrames σ h u) q =
      upperFrame (straightTime σ.family.intervals u) (Fin.last n)
        (Opens.value σ ⟨_, timePoint_mem_of_straightenFrames σ h u q⟩) (timeParam q.1) :=
  StructuredFamily.vec_upperPullback (isUpperTimeChange_straight (toFraming σ) h u) q.2

/-- **The times of a straightened frame.** The last times are kept and each other direction
changes along them. -/
theorem timesRow_upperFrame_straightTime {l : ℕ} (I : IntervalGrid k l)
    (u : C(Canon.TopologicalSimplex l, unitInterval)) {v : Fin (n + 1) → Ambient (n + 1)}
    (hv : lastTimes v ≠ 0)
    (hs : SurjectsOntoTimesFrom (Submodule.span ℝ (range v)) (Fin.last n))
    (x : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex l) (i : Fin n) :
    timesRow i.castSucc (upperFrame (straightTime I u) (Fin.last n) v x) =
      timesRow i.castSucc v + ((rate I u x.2 - 1) * (lastTimes v ⬝ᵥ timesRow i.castSucc v) /
        (lastTimes v ⬝ᵥ lastTimes v)) • lastTimes v := by
  funext j
  have hup : upperFrame (straightTime I u) (Fin.last n) v x j =
      v j + timeMask (Fin.last n) (timesLift (Fin.last n) v
        (fibreDeriv (straightTime I u) x (v j).2 - (v j).2)) := rfl
  have hm : ∀ e : Ambient (n + 1), (timeMask (Fin.last n) e).2 i.castSucc = e.2 i.castSucc :=
    fun e ↦ by
      change (Matrix.diagonal fun j : Fin (n + 1) ↦ if Fin.last n ≤ j then (0 : ℝ) else 1).mulVec
        e.2 i.castSucc = _
      rw [Matrix.mulVec_diagonal, if_neg (Fin.castSucc_lt_last i).not_ge, one_mul]
  change (upperFrame (straightTime I u) (Fin.last n) v x j).2 i.castSucc = _
  rw [hup, Prod.snd_add, Pi.add_apply, hm, timesLift_last_eq v hv hs, fibreDeriv_straightTime]
  simp only [timesRow, dotProduct, lastTimes, Prod.smul_snd, Prod.snd_sum, Finset.sum_apply,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, if_true]
  ring

/-- A chart bound of a family is one of a pullback of it along a change of time. -/
theorem isChartBound_timePullback {k' k : Fin n → ℕ} {τ : BordismFamily n m k a.len}
    {f : (Fin n → ℝ) × Canon.TopologicalSimplex a.len → Fin n → ℝ} {J : IntervalGrid k' a.len}
    (h : IsTimeChange f τ.intervals J τ.total) (hN : IsChartBound τ N) :
    IsChartBound (τ.timePullback f J h) N := by
  let C := (Fin N → ℝ) × (Fin n → ℝ)
  let Ψ : C × Canon.TopologicalSimplex a.len → C := fun q ↦ (q.1.1, f (q.1.2, q.2))
  have hΨ : IsSmoothAlongFibres Ψ univ :=
    IsSmoothAlongFibres.prodMk (IsSmoothAlongFibres.of_contDiff (g := Prod.fst) contDiff_fst)
      ((h.smooth.comp_right isOpen_univ
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ))).mono fun _ _ ↦ mem_univ _)
  have htrans : ∀ q ∈ inclPoint N ⁻¹' (timeParam ⁻¹' J.box),
      (Ψ q, q.2) ∈ inclPoint N ⁻¹' τ.total →
        (fibreDeriv Ψ q).range ⊔ Submodule.span ℝ
          (tangentConeAt ℝ {x | (x, q.2) ∈ inclPoint N ⁻¹' τ.total} (Ψ q)) = ⊤ := by
    intro q hq hqτ
    have hd : fibreDeriv Ψ q = (ContinuousLinearMap.fst ℝ _ _).prod
        ((fibreDeriv f (q.1.2, q.2)).comp (ContinuousLinearMap.snd ℝ _ _)) :=
      (hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := fun t ↦ f (t, q.2)) q.1
        (h.smooth.hasFDerivAt (q := (q.1.2, q.2)) (mem_univ _)) hasFDerivAt_snd)).fderiv
    refine Submodule.eq_top_iff'.2 fun w ↦ ?_
    obtain ⟨c, hc, e, hce⟩ := h.transverse (inclPoint N q) ⟨hq, hqτ⟩ w.2
    rw [show timePoint f (inclPoint N q) = inclPoint N (Ψ q, q.2) from rfl,
      verticalTangent_inclPoint hN.zero] at hc
    obtain ⟨c, hc, rfl⟩ := hc
    refine Submodule.mem_sup.2 ⟨fibreDeriv Ψ q (w.1 - c.1, e), ⟨_, rfl⟩, c, hc, ?_⟩
    rw [hd]
    exact Prod.ext (sub_add_cancel _ _) ((add_comm _ _).trans hce)
  obtain ⟨hsub, -⟩ := hN.total.preimage_transverse (d' := n) continuous_id
    ((J.isOpen_box.preimage continuous_timeParam).preimage (continuous_inclPoint N))
    (hΨ.mono (subset_univ _)) rfl htrans
  have htot : IsFibrewiseSubmanifold n (inclPoint N ⁻¹' (τ.timePullback f J h).total) := by
    rw [τ.total_timePullback h]
    exact hsub
  refine ⟨fun p hp j hj ↦ ?_, fun β ↦ BordismFamily.isFibrewiseSubmanifold_part _ htot β, htot⟩
  rw [τ.total_timePullback h] at hp
  exact hN.zero _ hp.2 j hj

/-- Straightening keeps chart bounds. -/
theorem isChartBound_straightenFrames (h : IsRegular σ.family)
    (u : C(Canon.TopologicalSimplex a.len, unitInterval)) (hN : IsChartBound σ.family N) :
    IsChartBound (straightenFrames σ h u).family N :=
  isChartBound_timePullback (isUpperTimeChange_straight (toFraming σ) h u).isTimeChange hN

end CobordismProgram.Walls
