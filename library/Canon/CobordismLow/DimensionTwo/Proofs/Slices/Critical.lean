import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Classes
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Chart
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Regular
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart

/-!
# Bordisms without critical points in frame charts

Each point of a labelled family of surfaces has a chart of its member with differential the
frame. So the last time has no critical point in such charts exactly when each member projects
submersively to it at each point.

## Main results

* `CobordismLow.Slices.exists_smooth_isFrameChart`, `exists_isFrameChart`: the chart.
* `CobordismLow.Slices.criticalSub_false_eq`: the class without critical data is that of the
  bordisms without critical points of the last time.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.DimensionTwo.Framed
open scoped ContDiff Topology

namespace CobordismLow.Slices

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure labelType) m k a)

/-- The two vectors of the frame at a point span the tangent space. -/
theorem span_frame_eq (p : σ.family.total) :
    Submodule.span ℝ (range (value σ p).1) = verticalTangent σ.family.total p.1 := by
  have h : (frameType 2 2).IsAdmissible (verticalTangent σ.family.total p.1) (value σ p).1 :=
    (σ.str : TangentField labelType σ.family.total).isAdmissible p
  obtain ⟨hd, hfin⟩ := σ.family.finrank_verticalTangent_total p.2
  exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 h.2))
    ((finrank_span_eq_card h.1).trans ((Fintype.card_fin 2).trans hd.symm))

/-- The frame at a point, in the coordinates of the family, as an injective linear map into the
tangent space of the member. -/
theorem exists_frameLinear {N : ℕ} (hN : ∀ q ∈ σ.family.total, ∀ j, N ≤ j → q.1.1 j = 0)
    {e : (Fin N → ℝ) × (Fin 2 → ℝ)} {s : Canon.TopologicalSimplex a.len}
    (hp : inclPoint N (e, s) ∈ σ.family.total) :
    ∃ L : (Fin 2 → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin 2 → ℝ), Function.Injective L ∧
      (∀ y, L y ∈ Submodule.span ℝ
        (tangentConeAt ℝ {v | (v, s) ∈ inclPoint N ⁻¹' σ.family.total} e)) ∧
      ∀ y, inclLinear 2 N (L y) =
        y 0 • (value σ ⟨_, hp⟩).1 0 + y 1 • (value σ ⟨_, hp⟩).1 1 := by
  have hadm : (frameType 2 2).IsAdmissible (verticalTangent σ.family.total (inclPoint N (e, s)))
      (value σ ⟨_, hp⟩).1 := (σ.str : TangentField labelType σ.family.total).isAdmissible ⟨_, hp⟩
  have hv : ∀ i, ∃ u ∈ Submodule.span ℝ
      (tangentConeAt ℝ {v | (v, s) ∈ inclPoint N ⁻¹' σ.family.total} e),
      inclLinear 2 N u = (value σ ⟨_, hp⟩).1 i := fun i ↦ by
    have := hadm.2 i
    rwa [verticalTangent_inclPoint hN] at this
  choose u hu huv using hv
  have hLu : LinearIndependent ℝ u :=
    LinearIndependent.of_comp (inclLinear 2 N).toLinearMap
      (by simpa [Function.comp_def, huv] using hadm.1)
  refine ⟨(Fintype.linearCombination ℝ u).toContinuousLinearMap,
    hLu.fintypeLinearCombination_injective, fun y ↦ ?_, fun y ↦ ?_⟩
  · show Fintype.linearCombination ℝ u y ∈ _
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hu i)
  · show inclLinear 2 N (Fintype.linearCombination ℝ u y) = _
    rw [Fintype.linearCombination_apply, Fin.sum_univ_two, map_add, map_smul, map_smul, huv, huv]

/-- Each point has a chart of its member with differential the frame, which is a smooth injective
immersion on an open set into the coordinates of the family. -/
theorem exists_smooth_isFrameChart {N : ℕ}
    (hN : ∀ q ∈ σ.family.total, ∀ j, N ≤ j → q.1.1 j = 0)
    (hfam : IsFibrewiseSubmanifold 2 (inclPoint N ⁻¹' σ.family.total)) (p : σ.family.total) :
    ∃ (D : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → (Fin N → ℝ) × (Fin 2 → ℝ)),
      IsOpen D ∧ (0 : ℝ × ℝ) ∈ D ∧ ContDiffOn ℝ ∞ ψ D ∧ InjOn ψ D ∧
      (∀ ξ ∈ D, Function.Injective (fderiv ℝ ψ ξ)) ∧
      (∀ ξ ∈ D, inclPoint N (ψ ξ, p.1.2) ∈ σ.family.total) ∧
      IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1
        fun ξ ↦ inclLinear 2 N (ψ ξ) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨⟨e, s⟩, rfl⟩ := exists_inclPoint (hN p hp)
  have hS := hfam.preimage (f := fun _ : Canon.TopologicalSimplex 0 ↦ s) continuous_const
  obtain ⟨L, hL, hLS, hLv⟩ := exists_frameLinear σ hN hp
  obtain ⟨ρ, φ, hρ, hφ, hφ0, hφd, hφS, hφinj, hφimm, -⟩ :=
    Sites.exists_centred_chart hS (ContinuousMap.const _ e) (fun _ ↦ hp)
      (ContinuousMap.const _ L) (fun _ ↦ hL) fun _ y ↦ hLS y
  obtain ⟨q⟩ : Nonempty (Canon.TopologicalSimplex 0) := inferInstance
  let ι : ℝ × ℝ →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]
  have h0 : ((0 : Fin 2 → ℝ), q) ∈ Metric.ball (0 : Fin 2 → ℝ) ρ ×ˢ univ :=
    ⟨Metric.mem_ball_self hρ, trivial⟩
  have hd : HasFDerivAt (fun ξ : ℝ × ℝ ↦ φ (ι ξ, q)) (L.comp ι) 0 := by
    have hg : HasFDerivAt (fun y ↦ φ (y, q)) L (ι 0) := by
      have := hφ.hasFDerivAt (q := (0, q)) h0
      rw [hφd] at this
      rw [map_zero]
      exact this
    exact hg.comp (0 : ℝ × ℝ) ι.hasFDerivAt
  have hs : ContDiffAt ℝ ∞ (fun ξ : ℝ × ℝ ↦ φ (ι ξ, q)) 0 :=
    ContDiffAt.comp (g := fun y ↦ φ (y, q)) (0 : ℝ × ℝ)
      (by rw [map_zero]; exact hφ.1 (0, q) h0) ι.contDiff.contDiffAt
  have hLι : ∀ w : ℝ × ℝ, inclLinear 2 N (L (ι w)) =
      w.1 • (value σ ⟨_, hp⟩).1 0 + w.2 • (value σ ⟨_, hp⟩).1 1 := fun w ↦ hLv (ι w)
  let T : ℕ → ((Fin N → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ := fun j ↦
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)).comp (inclLinear 2 N)
  let Z : ((Fin N → ℝ) × (Fin 2 → ℝ)) →L[ℝ] (Fin 2 → ℝ) :=
    (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin 2 → ℝ)).comp (inclLinear 2 N)
  let D : Set (ℝ × ℝ) := ι ⁻¹' Metric.ball 0 ρ
  have hι : Function.Injective ι := fun x y hxy ↦
    Prod.ext (congrFun hxy 0) (congrFun hxy 1)
  have hD : ∀ ξ ∈ D, (ι ξ, q) ∈ Metric.ball (0 : Fin 2 → ℝ) ρ ×ˢ univ := fun ξ hξ ↦ ⟨hξ, trivial⟩
  have hdD : ∀ ξ ∈ D, HasFDerivAt (fun ξ ↦ φ (ι ξ, q)) ((fibreDeriv φ (ι ξ, q)).comp ι) ξ :=
    fun ξ hξ ↦ HasFDerivAt.comp (g := fun y ↦ φ (y, q)) ξ (hφ.hasFDerivAt (hD ξ hξ)) ι.hasFDerivAt
  refine ⟨D, fun ξ ↦ φ (ι ξ, q), Metric.isOpen_ball.preimage ι.continuous,
    by simp [D, hρ], fun ξ hξ ↦ (ContDiffAt.comp (g := fun y ↦ φ (y, q)) ξ (hφ.1 _ (hD ξ hξ))
      ι.contDiff.contDiffAt).contDiffWithinAt,
    fun ξ hξ η hη he ↦ hι (congrArg Prod.fst (hφinj (hD ξ hξ) (hD η hη) (Prod.ext he rfl))),
    fun ξ hξ ↦ ?_, fun ξ hξ ↦ hφS _ (hD ξ hξ),
    { apply_zero := ?_, eventually_mem := ?_, contDiffAt_fst := fun j ↦ ?_, contDiffAt_snd := ?_,
      fderiv_fst := fun j w ↦ ?_, fderiv_snd := fun w ↦ ?_ }⟩
  · rw [(hdD ξ hξ).fderiv]
    exact (hφimm _ (hD ξ hξ)).comp hι
  · show inclLinear 2 N (φ (ι 0, q)) = _
    rw [map_zero, hφ0]
    exact (congrArg Prod.fst (inclPoint_eq (e, s))).symm
  · have hb : ∀ᶠ ξ in 𝓝 (0 : ℝ × ℝ), ι ξ ∈ Metric.ball (0 : Fin 2 → ℝ) ρ :=
      ι.continuous.continuousAt.eventually
        (Metric.isOpen_ball.eventually_mem (by rw [map_zero]; exact Metric.mem_ball_self hρ))
    filter_upwards [hb] with ξ hξ
    have h : inclPoint N (φ (ι ξ, q), s) ∈ σ.family.total := hφS (ι ξ, q) ⟨hξ, trivial⟩
    rwa [inclPoint_eq] at h
  · exact (T j).contDiff.contDiffAt.comp 0 hs
  · exact Z.contDiff.contDiffAt.comp 0 hs
  · refine (DFunLike.congr_fun ((T j).hasFDerivAt.comp 0 hd).fderiv w).trans ?_
    exact (congrArg (fun e : Ambient 2 ↦ e.1 j) (hLι w)).trans rfl
  · refine (DFunLike.congr_fun (Z.hasFDerivAt.comp 0 hd).fderiv w).trans ?_
    exact (congrArg Prod.snd (hLι w)).trans rfl

/-- Each point has a chart of its member with differential the frame. -/
theorem exists_isFrameChart (p : σ.family.total) :
    ∃ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c := by
  obtain ⟨N, hN, hfam⟩ := σ.family.isBordismFamily_total.exists_chart
  obtain ⟨-, ψ, -, -, -, -, -, -, hc⟩ := exists_smooth_isFrameChart σ hN hfam p
  exact ⟨_, hc⟩

/-- The differential of the last time in a frame chart. -/
theorem fderiv_lastTime {S : Set (Ambient 2)} {x : Ambient 2} {v : Fin 2 → Ambient 2}
    {c : ℝ × ℝ → Ambient 2} (hc : IsFrameChart S x v c) (w : ℝ × ℝ) :
    fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 w = w.1 * (v 0).2 1 + w.2 * (v 1).2 1 := by
  rw [fderiv_apply (hc.contDiffAt_snd.differentiableAt (by simp)) 1,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hc.fderiv_snd]
  rfl

/-- The last time is critical at the centre of a frame chart exactly when its components on the two
vectors of the frame vanish. -/
theorem fderiv_lastTime_eq_zero_iff {S : Set (Ambient 2)} {x : Ambient 2} {v : Fin 2 → Ambient 2}
    {c : ℝ × ℝ → Ambient 2} (hc : IsFrameChart S x v c) :
    fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 ↔ ∀ i, (v i).2 1 = 0 := by
  refine ⟨fun h ↦ Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun h ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
  · simpa [h] using (fderiv_lastTime hc (1, 0)).symm
  · simpa [h] using (fderiv_lastTime hc (0, 1)).symm
  · rw [fderiv_lastTime hc, h, h]
    simp

/-- A point has no critical frame chart exactly when the member submerses there onto the last
time. -/
theorem forall_frameChart_iff_surjects (p : σ.family.total) :
    (∀ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c →
        fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 ≠ 0) ↔
      SurjectsOntoTimesFrom (verticalTangent σ.family.total p.1) 1 := by
  refine ⟨fun h ↦ ?_, fun h c hc hcrit ↦ ?_⟩
  · obtain ⟨c, hc⟩ := exists_isFrameChart σ p
    by_contra hns
    refine h c hc ((fderiv_lastTime_eq_zero_iff hc).2 fun i ↦ ?_)
    have hz : ∀ i, ((value σ p).1 i).2 1 = 0 := fun i ↦ by
      by_contra hi
      refine hns fun w ↦ ⟨(w 1 / ((value σ p).1 i).2 1) • (value σ p).1 i, ?_, ?_⟩
      · rw [← span_frame_eq σ p]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
      · intro j hj
        obtain rfl : j = 1 := le_antisymm (Fin.le_last j) hj
        exact div_mul_cancel₀ (w 1) hi
    exact hz i
  · obtain ⟨e, he, hew⟩ := h fun _ ↦ 1
    rw [← span_frame_eq σ p] at he
    let T : Ambient 2 →ₗ[ℝ] ℝ :=
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp (LinearMap.snd ℝ (ℕ → ℝ) _)
    have hv : ∀ i, T ((value σ p).1 i) = 0 := (fderiv_lastTime_eq_zero_iff hc).1 hcrit
    have h0 : e.2 1 = 0 :=
      (Submodule.span_le (p := LinearMap.ker T)).2 (range_subset_iff.2 hv) he
    exact one_ne_zero ((hew 1 le_rfl).symm.trans h0)

/-- Members without critical points in frame charts are those which project submersively to the
last time. -/
theorem hasCriticalPointsIn_false_iff :
    HasCriticalPointsIn (fun _ ↦ False) σ ↔ IsRegular σ.family :=
  ⟨fun h p hp ↦ (forall_frameChart_iff_surjects σ ⟨p, hp⟩).1 (h ⟨p, hp⟩),
    fun h p ↦ (forall_frameChart_iff_surjects σ p).2 (h p.1 p.2)⟩

/-- **The labelled bordisms without critical data are those without critical points of the last
time.** -/
theorem criticalSub_false_eq :
    criticalSub (fun _ ↦ False) = regularSub (fieldStructure labelType) :=
  Local.Sub.ext fun z ↦ hasCriticalPointsIn_false_iff (z : StructuredFamily _ _ _ _)

end CobordismLow.Slices
