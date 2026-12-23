import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalCompact
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Chart
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Regular
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart

/-!
# Frame charts, in any dimension

At each point of a labelled family of bordisms the member has a chart with differential the
frame.  So the last time has a critical point in such charts exactly where the member does not
project submersively to it, and the first class of the filtration by index consists of the
bordisms without critical points of the last time.

## Main results

* `CobordismGeneral.exists_smooth_isFrameChart`, `exists_isFrameChart`: the chart.
* `CobordismGeneral.mem_criticalPoints_iff`: where the last time is critical.
* `CobordismGeneral.Generation.filtration_zero_eq`: no critical data means no critical points.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow
open CobordismLow.Opens (value)
open CobordismLow.DimensionTwo (criticalPoints)
open CobordismLow.Slices (IsRegular regularSub)
open scoped ContDiff Topology

namespace CobordismGeneral

variable {n m : ℕ} {L : Type} [TopologicalSpace L] {k : Fin n → ℕ} {a : SimplexCategory}

/-- An admissible frame at a point of a family of members spans the tangent space. -/
theorem span_eq_verticalTangent_of_isAdmissible {D : FieldType n}
    (σ : StructuredFamily (fieldStructure D) m k a) (p : σ.family.total) {u : Fin n → Ambient n}
    (h : (frameType n n).IsAdmissible (verticalTangent σ.family.total p.1) u) :
    Submodule.span ℝ (range u) = verticalTangent σ.family.total p.1 := by
  obtain ⟨hd, hfin⟩ := σ.family.finrank_verticalTangent_total p.2
  exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 h.2))
    ((finrank_span_eq_card h.1).trans ((Fintype.card_fin n).trans hd.symm))

/-- The vectors of the frame at a point span the tangent space. -/
theorem span_frame_eq (σ : StructuredFamily (fieldStructure (labelType n L)) m k a)
    (p : σ.family.total) :
    Submodule.span ℝ (range (value σ p).1) = verticalTangent σ.family.total p.1 :=
  span_eq_verticalTangent_of_isAdmissible σ p
    ((σ.str : TangentField (labelType n L) σ.family.total).isAdmissible p)

/-- **Each point has a chart of its member with differential the frame**, which is a smooth
injective immersion of an open set into the coordinates of the family. -/
theorem exists_smooth_isFrameChart
    (σ : StructuredFamily (fieldStructure (labelType n L)) m k a) {N : ℕ}
    (hN : ∀ q ∈ σ.family.total, ∀ j, N ≤ j → q.1.1 j = 0)
    (hfam : IsFibrewiseSubmanifold n (inclPoint N ⁻¹' σ.family.total)) (p : σ.family.total) :
    ∃ (D : Set (Fin n → ℝ)) (ψ : (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ)),
      IsOpen D ∧ 0 ∈ D ∧ ContDiffOn ℝ ∞ ψ D ∧ InjOn ψ D ∧
      (∀ ξ ∈ D, Function.Injective (fderiv ℝ ψ ξ)) ∧
      (∀ ξ ∈ D, inclPoint N (ψ ξ, p.1.2) ∈ σ.family.total) ∧
      IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1
        fun ξ ↦ inclLinear n N (ψ ξ) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨⟨e, s⟩, rfl⟩ := exists_inclPoint (hN p hp)
  have hS := hfam.preimage (f := fun _ : Canon.TopologicalSimplex 0 ↦ s) continuous_const
  have hv : ∀ i, ∃ u ∈ Submodule.span ℝ
      (tangentConeAt ℝ {v | (v, s) ∈ inclPoint N ⁻¹' σ.family.total} e),
      inclLinear n N u = (value σ ⟨_, hp⟩).1 i := fun i ↦ by
    have := ((σ.str : TangentField (labelType n L) σ.family.total).isAdmissible ⟨_, hp⟩).2 i
    rwa [verticalTangent_inclPoint hN] at this
  choose u hu huv using hv
  have hLu : LinearIndependent ℝ u :=
    LinearIndependent.of_comp (inclLinear n N).toLinearMap (by
      simpa [Function.comp_def, huv] using
        ((σ.str : TangentField (labelType n L) σ.family.total).isAdmissible ⟨_, hp⟩).1)
  let A : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
    (Fintype.linearCombination ℝ u).toContinuousLinearMap
  have hLS : ∀ y, A y ∈ Submodule.span ℝ
      (tangentConeAt ℝ {v | (v, s) ∈ inclPoint N ⁻¹' σ.family.total} e) := fun y ↦ by
    change Fintype.linearCombination ℝ u y ∈ _
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hu i)
  have hLv : ∀ w, inclLinear n N (A w) = ∑ i, w i • (value σ ⟨_, hp⟩).1 i := fun w ↦ by
    change inclLinear n N (Fintype.linearCombination ℝ u w) = _
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, huv]
  obtain ⟨ρ, φ, hρ, hφ, hφ0, hφd, hφS, hφinj, hφimm, -⟩ :=
    CobordismLow.Sites.exists_centred_chart hS (ContinuousMap.const _ e) (fun _ ↦ hp)
      (ContinuousMap.const _ A) (fun _ ↦ hLu.fintypeLinearCombination_injective)
      fun _ y ↦ hLS y
  obtain ⟨q⟩ : Nonempty (Canon.TopologicalSimplex 0) := inferInstance
  have hD : ∀ ξ ∈ Metric.ball (0 : Fin n → ℝ) ρ, (ξ, q) ∈ Metric.ball (0 : Fin n → ℝ) ρ ×ˢ univ :=
    fun ξ hξ ↦ ⟨hξ, trivial⟩
  have h0 := hD 0 (Metric.mem_ball_self hρ)
  have hd : HasFDerivAt (fun ξ ↦ φ (ξ, q)) A 0 := by
    have := hφ.hasFDerivAt (q := (0, q)) h0
    rwa [hφd] at this
  have hs : ContDiffAt ℝ ∞ (fun ξ ↦ φ (ξ, q)) 0 := hφ.1 (0, q) h0
  let T : ℕ → ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ := fun j ↦
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)).comp (inclLinear n N)
  let Z : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ)).comp (inclLinear n N)
  refine ⟨Metric.ball 0 ρ, fun ξ ↦ φ (ξ, q), Metric.isOpen_ball, Metric.mem_ball_self hρ,
    fun ξ hξ ↦ (hφ.1 _ (hD ξ hξ)).contDiffWithinAt,
    fun ξ hξ η hη he ↦
      congrArg Prod.fst (hφinj (hD ξ hξ) (hD η hη) (Prod.ext he rfl)),
    fun ξ hξ ↦ hφimm _ (hD ξ hξ), fun ξ hξ ↦ hφS _ (hD ξ hξ),
    { apply_zero := ?_, eventually_mem := ?_, contDiffAt_fst := fun j ↦ ?_, contDiffAt_snd := ?_,
      fderiv_fst := fun j w ↦ ?_, fderiv_snd := fun w ↦ ?_ }⟩
  · change inclLinear n N (φ (0, q)) = _
    rw [hφ0]
    exact (congrArg Prod.fst (inclPoint_eq (e, s))).symm
  · filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) hρ] with ξ hξ
    have h : inclPoint N (φ (ξ, q), s) ∈ σ.family.total := hφS (ξ, q) ⟨hξ, trivial⟩
    rwa [inclPoint_eq] at h
  · exact (T j).contDiff.contDiffAt.comp 0 hs
  · exact Z.contDiff.contDiffAt.comp 0 hs
  · refine (DFunLike.congr_fun ((T j).hasFDerivAt.comp 0 hd).fderiv w).trans ?_
    refine (congrArg (fun e : Ambient n ↦ e.1 j) (hLv w)).trans ?_
    simp [Prod.fst_sum, Finset.sum_apply]
  · refine (DFunLike.congr_fun (Z.hasFDerivAt.comp 0 hd).fderiv w).trans ?_
    refine (congrArg Prod.snd (hLv w)).trans ?_
    simp [Prod.snd_sum]

/-- Each point has a chart of its member with differential the frame. -/
theorem exists_isFrameChart (σ : StructuredFamily (fieldStructure (labelType n L)) m k a)
    (p : σ.family.total) :
    ∃ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c := by
  obtain ⟨N, hN, hfam⟩ := σ.family.isBordismFamily_total.exists_chart
  obtain ⟨-, ψ, -, -, -, -, -, -, hc⟩ := exists_smooth_isFrameChart σ hN hfam p
  exact ⟨_, hc⟩

/-- The differential of a time in a frame chart. -/
theorem fderiv_time {S : Set (Ambient n)} {x : Ambient n} {v : Fin n → Ambient n}
    {c : (Fin n → ℝ) → Ambient n} (hc : IsFrameChart S x v c) (j : Fin n) (w : (Fin n → ℝ)) :
    fderiv ℝ (fun ξ ↦ (c ξ).2 j) 0 w = ∑ i, w i * (v i).2 j := by
  rw [fderiv_apply (hc.contDiffAt_snd.differentiableAt (by simp)) j,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hc.fderiv_snd]
  simp [Finset.sum_apply]

/-- A time is critical at the centre of a frame chart exactly when it vanishes on the vectors of
the frame. -/
theorem fderiv_time_eq_zero_iff {S : Set (Ambient n)} {x : Ambient n} {v : Fin n → Ambient n}
    {c : (Fin n → ℝ) → Ambient n} (hc : IsFrameChart S x v c) (j : Fin n) :
    fderiv ℝ (fun ξ ↦ (c ξ).2 j) 0 = 0 ↔ ∀ i, (v i).2 j = 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun w ↦ by simp [fderiv_time hc, h]⟩
  simpa [h, Pi.single_apply] using (fderiv_time hc j (Pi.single i 1)).symm

section Regular

variable {k : Fin (n + 1) → ℕ} (σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a)

/-- A point has no critical frame chart exactly when the member submerses there onto the last
time. -/
theorem forall_frameChart_iff_surjects (p : σ.family.total) :
    (∀ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c →
        fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 ≠ 0) ↔
      SurjectsOntoTimesFrom (verticalTangent σ.family.total p.1) (Fin.last n) := by
  refine ⟨fun h w ↦ ?_, fun h c hc hcrit ↦ ?_⟩
  · obtain ⟨c, hc⟩ := exists_isFrameChart σ p
    obtain ⟨i, hi⟩ : ∃ i, ((value σ p).1 i).2 (Fin.last n) ≠ 0 := by
      by_contra! hz
      exact h c hc ((fderiv_time_eq_zero_iff hc _).2 hz)
    refine ⟨(w (Fin.last n) / ((value σ p).1 i).2 (Fin.last n)) • (value σ p).1 i, ?_,
      fun j hj ↦ ?_⟩
    · rw [← span_frame_eq σ p]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
    · obtain rfl : j = Fin.last n := le_antisymm (Fin.le_last j) hj
      exact div_mul_cancel₀ (w (Fin.last n)) hi
  · obtain ⟨e, he, hew⟩ := h fun _ ↦ 1
    rw [← span_frame_eq σ p, Submodule.mem_span_range_iff_exists_fun] at he
    obtain ⟨w, rfl⟩ := he
    have h1 := hew (Fin.last n) le_rfl
    simp [Prod.snd_sum, Finset.sum_apply, (fderiv_time_eq_zero_iff hc _).1 hcrit] at h1

variable {σ}

/-- The member does not project submersively to the last time exactly where no vector of the frame
has a component there. -/
theorem mem_criticalPoints_iff (p : σ.family.total) :
    p.1 ∈ criticalPoints σ.family (Fin.last n) ↔
      ∀ i, ((value σ p).1 i).2 (Fin.last n) = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨p.2, fun hs ↦ ?_⟩⟩
  · by_contra hne
    exact h.2 ((forall_frameChart_iff_surjects σ p).1 fun c hc hcrit ↦
      hne ((fderiv_time_eq_zero_iff hc _).1 hcrit))
  · obtain ⟨c, hc⟩ := exists_isFrameChart σ p
    exact (forall_frameChart_iff_surjects σ p).2 hs c hc ((fderiv_time_eq_zero_iff hc _).2 h)

/-- A critical chart is centred at a critical point. -/
theorem mem_criticalPoints_of_isFrameChart {p : σ.family.total}
    {c : (Fin (n + 1) → ℝ) → Ambient (n + 1)}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) :
    p.1 ∈ criticalPoints σ.family (Fin.last n) :=
  (mem_criticalPoints_iff p).2 ((fderiv_time_eq_zero_iff hc _).1 hcrit)

variable (σ)

/-- Members without allowed critical data are those which project submersively to the last
time. -/
theorem hasCriticalPointsIn_iff_isRegular {Q : CriticalData (n + 1) L → Prop} (hQ : ∀ J, ¬ Q J) :
    HasCriticalPointsIn Q σ ↔ IsRegular σ.family :=
  ⟨fun h p hp ↦ (forall_frameChart_iff_surjects σ ⟨p, hp⟩).1 fun c hc hcrit ↦
      hQ _ (h ⟨p, hp⟩ c hc hcrit),
    fun h p c hc hcrit ↦
      ((forall_frameChart_iff_surjects σ p).2 (h p.1 p.2) c hc hcrit).elim⟩

end Regular

/-- The bordisms without allowed critical data are those without critical points of the last
time. -/
theorem criticalSub_eq_regularSub {Q : CriticalData (n + 1) L → Prop} (hQ : ∀ J, ¬ Q J) :
    criticalSub Q = regularSub (fieldStructure (labelType (n + 1) L)) :=
  Local.Sub.ext fun z ↦ hasCriticalPointsIn_iff_isRegular
    (z : StructuredFamily _ _ _ _) hQ

namespace Generation

/-- **The first class of the filtration is that of the bordisms without critical points of the
last time.** -/
theorem filtration_zero_eq :
    filtration n 0 = regularSub (fieldStructure (labelType (n + 1))) :=
  criticalSub_eq_regularSub fun J ↦ CriticalData.not_isInFiltration_zero J

end Generation

end CobordismGeneral
