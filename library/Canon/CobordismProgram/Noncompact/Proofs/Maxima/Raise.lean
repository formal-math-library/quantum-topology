import Canon.CobordismProgram.Noncompact.Proofs.Classes
import Canon.CobordismProgram.Noncompact.Proofs.Escape
import Canon.CobordismProgram.Noncompact.Proofs.Maxima.Exponential
import Canon.CobordismProgram.Noncompact.Proofs.Maxima.Gaps
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Widen
import Canon.Lemmas.CobordismLow.Generic.SimplexBoundary

/-!
# The raise of the last time of a family meeting its upper cuts

In a family of surfaces whose components meet their upper cuts each critical point of the last
time lies in a gap and is joined inside it to points arbitrarily near its top.  So a function
supported in the gaps raises the last time, below the tops, until every point rises, without any
change over the boundary when the points rise there.

## Main results

* `CobordismProgram.Maxima.exists_gapRaise`
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism
open CobordismLow.Generic (IsChartBound atParam)
open CobordismLow.DimensionTwo (criticalPoints isCompact_criticalPoints)
open CobordismGeneral.FramedFunctions (Coords criticalSet isCompact_criticalSet)
open CobordismProgram.Noncompact (IsUpper IsRising)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Maxima

variable {m N : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory} {D : FieldType 2}

/-- The last time on the coordinates. -/
def lastTime (N : ℕ) : Coords 2 N →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _)

variable {x : StructuredFamily (fieldStructure D) m k b}

/-- The vertical tangents in coordinates. -/
theorem verticalTangent_eq_map (hN : IsChartBound x.family N)
    {q : Coords 2 N × TopologicalSimplex b.len} :
    verticalTangent x.family.total (inclPoint N q) = (Submodule.span ℝ (tangentConeAt ℝ
      {e | (e, q.2) ∈ inclPoint N ⁻¹' x.family.total} q.1)).map (inclLinear 2 N).toLinearMap :=
  verticalTangent_inclPoint hN.zero q

/-- The critical points are those at which the last time is constant to first order. -/
theorem mem_criticalSet_iff_tangent (hN : IsChartBound x.family N)
    {q : Coords 2 N × TopologicalSimplex b.len} :
    q ∈ criticalSet x N ↔ q ∈ inclPoint N ⁻¹' x.family.total ∧
      ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ
        {e | (e, q.2) ∈ inclPoint N ⁻¹' x.family.total} q.1), v.2 1 = 0 := by
  refine and_congr_right fun _ ↦ ?_
  rw [verticalTangent_eq_map hN]
  refine ⟨fun h v hv ↦ by_contra fun hne ↦ h fun w ↦
      ⟨inclLinear 2 N ((w 1 / v.2 1) • v),
        Submodule.mem_map_of_mem (Submodule.smul_mem _ _ hv), fun j hj ↦ ?_⟩, fun h hs ↦ ?_⟩
  · obtain rfl : j = 1 := le_antisymm (Fin.le_last j) hj
    simp [inclLinear, hne]
  · obtain ⟨_, ⟨v, hv, rfl⟩, hew⟩ := hs fun _ ↦ 1
    have h1 := hew 1 le_rfl
    simp [inclLinear, h v hv] at h1

/-- A rising point of the member at a parameter rises in the coordinates. -/
theorem hasRisingCurve_of_isRising (hN : IsChartBound x.family N)
    {q : Coords 2 N × TopologicalSimplex b.len} (hq : inclPoint N q ∈ x.family.total)
    (h : IsRising (atParam x q.2).family) :
    HasRisingCurve {e | (e, q.2) ∈ inclPoint N ⁻¹' x.family.total}
      (fun e ↦ lastTime N e) q.1 := by
  have hfib : fibre (atParam x q.2).family.total (stdSimplex.vertex 0) =
      fibre x.family.total q.2 :=
    CobordismLow.DimensionOne.fibre_total_pullFamily _ _ _
  have hq' : inclLinear 2 N q.1 ∈ fibre x.family.total q.2 := by rwa [inclPoint_eq] at hq
  obtain ⟨γ, hγ0, hγS, h₁, h₂, h₃⟩ :=
    h (inclLinear 2 N q.1, stdSimplex.vertex 0) (by rwa [← hfib] at hq')
  rw [hfib] at hγS
  refine ⟨fun r ↦ projLinear 2 N (γ r), by simp [hγ0, projLinear_inclLinear], ?_, ?_, ?_⟩
  · filter_upwards [hγS] with r hr
    show inclPoint N (projLinear 2 N (γ r), q.2) ∈ x.family.total
    rwa [inclPoint_projLinear (p := (γ r, q.2)) (hN.zero _ hr)]
  · exact (contDiffAt_pi.2 fun j : Fin N ↦ h₁ j).prodMk h₂
  · rw [iteratedDeriv_succ, iteratedDeriv_one] at h₃
    exact h₃

/-- **The raise.** -/
theorem exists_gapRaise (hN : IsChartBound x.family N) (hx : IsUpper x.family)
    (hbd : ∀ s, (∃ i, s i = 0) → IsRising (atParam x s).family) :
    ∃ h : Coords 2 N × TopologicalSimplex b.len → ℝ, IsSmoothAlongFibres h univ ∧
      IsCompact (tsupport h) ∧ tsupport h ⊆ (⋃ c, gap x.family N c) ∧
      (∃ P₁, IsCompact P₁ ∧ (∀ s ∈ P₁, ∀ i, s i ≠ 0) ∧ ∀ q, h q ≠ 0 → q.2 ∈ P₁) ∧
      (∀ c, ∀ q ∈ gap x.family N c, 0 ≤ h q ∧
        q.1.2 1 + h q < (x.family.intervals 1).lo c.2.succ q.2) ∧
      ∀ q, inclPoint N q ∈ x.family.total →
        HasRisingCurve {e | (e, q.2) ∈ inclPoint N ⁻¹' x.family.total}
          (fun e ↦ e.2 1 + h (e, q.2)) q.1 := by
  classical
  let S := inclPoint N ⁻¹' x.family.total
  let I := x.family.intervals
  let t : Coords 2 N × TopologicalSimplex b.len → ℝ := fun q ↦ lastTime N q.1
  have ht : IsSmoothAlongFibres t univ :=
    IsSmoothAlongFibres.of_contDiff (g := lastTime N) (lastTime N).contDiff
  have htd : ∀ q v, fibreDeriv t q v = v.2 1 := fun q v ↦ by
    rw [show fibreDeriv t q = lastTime N from (lastTime N).fderiv]
    rfl
  -- the part of the members between the first and the last intervals
  let Kt : Set ((Fin 2 → ℝ) × TopologicalSimplex b.len) :=
    CobordismLow.Tower.closedTimeBox I ∩ ⋂ i : Fin 2,
      {q | (I i).hi 0 q.2 ≤ q.1 i ∧ q.1 i ≤ (I i).lo (Fin.last _) q.2}
  have hKt : IsCompact Kt := (CobordismLow.Tower.isCompact_closedTimeBox _).inter_right
    (isClosed_iInter fun i ↦ (isClosed_le (((I i).continuous_hi 0).comp continuous_snd)
        ((continuous_apply i).comp continuous_fst)).inter
      (isClosed_le ((continuous_apply i).comp continuous_fst)
        (((I i).continuous_lo _).comp continuous_snd)))
  have hKbox : Kt ⊆ I.box := fun q hq i ↦ by
    obtain ⟨h₀, h₁⟩ := mem_iInter.1 hq.2 i
    exact ⟨((I i).lo_lt_hi 0 q.2).trans_le h₀, h₁.trans_lt ((I i).lo_lt_hi _ q.2)⟩
  let K := (fun p : Point 2 b.len ↦ (projLinear 2 N p.1, p.2)) ''
    (x.family.total ∩ timeParam ⁻¹' Kt)
  have hK : IsCompact K := (x.family.isBordismFamily_total.proper Kt hKt hKbox).image
    (((projLinear 2 N).continuous.comp continuous_fst).prodMk continuous_snd)
  have hKS : K ⊆ S := by
    rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
    show inclPoint N (projLinear 2 N p.1, p.2) ∈ x.family.total
    rwa [inclPoint_projLinear (hN.zero p hp)]
  have hbox : ∀ q ∈ S, (q.1.2, q.2) ∈ I.box := fun q hq ↦ by
    have := x.family.isBordismFamily_total.mem_box _ hq
    rwa [inclPoint_eq] at this
  have hΩK : ∀ c, ∀ q ∈ S, q ∈ gap x.family N c → q ∈ K := fun c q hq hc ↦ by
    refine ⟨inclPoint N q, ⟨hq, ?_⟩, by simp [inclPoint_eq, projLinear_inclLinear]⟩
    rw [inclPoint_eq]
    refine ⟨fun i ↦ ⟨(hbox q hq i).1.le, (hbox q hq i).2.le⟩, mem_iInter.2 fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨(((I 0).monotone_hi q.2 (Fin.zero_le _)).trans_lt hc.1.1).le,
        (hc.1.2.trans_le ((I 0).monotone_lo q.2 (Fin.le_last _))).le⟩
    · exact ⟨(((I 1).monotone_hi q.2 (Fin.zero_le _)).trans_lt hc.2.1).le,
        (hc.2.2.trans_le ((I 1).monotone_lo q.2 (Fin.le_last _))).le⟩
  have hCr : IsCompact (criticalSet x N) := isCompact_criticalSet hN
  have hbetween : ∀ q ∈ criticalSet x N, ∀ i,
      CobordismLow.Sites.IsBetween (I i) (q.1.2 i) q.2 := fun q hq i ↦ by
    have := CobordismLow.Sites.isBetween_of_not_surjects hq.1 (Fin.le_last i) hq.2
    rwa [inclPoint_eq] at this
  -- the levels
  have hlevel : ∀ c : Fin (k 0) × Fin (k 1), ∃ δ > 0, ∀ q ∈ criticalSet x N,
      q ∈ gap x.family N c → δ ≤ (I 1).lo c.2.succ q.2 - t q := fun c ↦ by
    obtain ⟨δ, hδ, hδle⟩ := (hCr.inter_right (isClosed_le
      (continuousOn_univ.1 ht.continuousOn) (((I 1).continuous_lo c.2.succ).comp
        continuous_snd))).exists_forall_le'
      ((((I 1).continuous_lo c.2.succ).comp continuous_snd).sub
        (continuousOn_univ.1 ht.continuousOn)).continuousOn
      fun q hq ↦ sub_pos.2 (hq.2.lt_of_ne fun e ↦ hbetween q hq.1 1 c.2.succ
        ⟨e.ge, (e.le.trans ((I 1).lo_lt_hi _ q.2).le)⟩)
    exact ⟨δ, hδ, fun q hq hc ↦ hδle q ⟨hq, hc.2.2.le⟩⟩
  choose δ hδ hδle using hlevel
  let L : Fin (k 0) × Fin (k 1) → C(TopologicalSimplex b.len, ℝ) := fun c ↦
    ⟨fun s ↦ (I 1).lo c.2.succ s - δ c / 2, ((I 1).continuous_lo _).sub continuous_const⟩
  let U : Fin (k 0) × Fin (k 1) → C(TopologicalSimplex b.len, ℝ) := fun c ↦
    ⟨(I 1).lo c.2.succ, (I 1).continuous_lo _⟩
  obtain ⟨h, hh, hhc, hhgap, ⟨P₁, hP₁, hP₁B, hhP⟩, hhU, hrise⟩ := exists_raise (S := S)
    hN.total two_pos ht (Ω := gap x.family N) isOpen_gap pairwise_disjoint_gap (L := L) (U := U)
    (fun c s ↦ sub_lt_self _ (half_pos (hδ c))) (fun c q hq ↦ hq.2.2) hK hKS hΩK hCr
    (fun q ↦ by simp only [mem_criticalSet_iff_tangent hN, htd]; rfl)
    (CobordismLow.isClosed_setOf_exists_eq_zero (ι := Fin (b.len + 1)))
    (fun q hq hB ↦ hasRisingCurve_of_isRising hN hq.1 (hbd q.2 hB))
    (fun q hq ↦ by
      obtain ⟨c, hc⟩ := exists_mem_gap (σ := x.family) (hbox q hq.1) (hbetween q hq)
      refine ⟨c, hc, ?_, ?_⟩
      · show t q < (I 1).lo c.2.succ q.2 - δ c / 2
        linarith [hδle c q hq hc, hδ c]
      obtain ⟨C, hC, hqC, hCsub, hCtop⟩ := hx.exists_escape hq.1
        (i' := c.1.castSucc) (i := c.1.succ) (j' := c.2.castSucc) (j := c.2.succ)
        (by rw [inclPoint_eq]; exact hc.1) (by rw [inclPoint_eq]; exact hc.2)
      rw [inclPoint_eq] at hqC hCsub hCtop
      refine ⟨projLinear 2 N '' C, hC.image _ (projLinear 2 N).continuous.continuousOn,
        ⟨_, hqC, projLinear_inclLinear _⟩, ?_, ?_⟩
      · rintro _ ⟨e, he, rfl⟩
        obtain ⟨heS, hegap⟩ := hCsub he
        refine ⟨?_, hegap⟩
        show inclPoint N (projLinear 2 N e, q.2) ∈ x.family.total
        rwa [inclPoint_projLinear (p := (e, q.2)) (hN.zero _ heS)]
      · obtain ⟨e, he, hlt⟩ := hCtop ((I 1).lo c.2.succ q.2 - δ c / 2)
          (sub_lt_self _ (half_pos (hδ c)))
        exact ⟨_, ⟨e, he, rfl⟩, hlt⟩)
  exact ⟨h, hh, hhc, hhgap,
    ⟨P₁, hP₁, fun s hs i hi ↦ disjoint_left.1 hP₁B hs ⟨i, hi⟩, hhP⟩, hhU, hrise⟩

end CobordismProgram.Maxima
