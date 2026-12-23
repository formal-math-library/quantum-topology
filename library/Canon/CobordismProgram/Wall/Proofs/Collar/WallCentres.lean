import Canon.CobordismGeneral.Generation.Proofs.Classes.Isolated
import Canon.CobordismProgram.Wall.Proofs.Relative.AtWall

/-!
# Finitely many centres on the wall

A critical point with allowed data has no other critical point near it in its member.  So when the
data at the critical points on the wall are allowed each member has finitely many of them there,
whatever the critical points off the wall.

## Main results

* `CobordismProgram.Collar.finite_wallCentres`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.DimensionTwo (criticalPoints isCompact_criticalPoints)
open CobordismLow (eventually_fderiv_ne_zero_of_cubic)
open CobordismGeneral (labelType IsCriticalIn frameMap_apply mem_criticalPoints_iff
  fderiv_time_eq_zero_iff exists_isFrameChart criticalData_eq_ofJet)
open CobordismGeneral.Generation (Coord exists_smul_cubic_ne_zero)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

open CobordismLow

variable {n m l : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k b}

/-- **Finitely many centres on the wall** in each member, with allowed data there. -/
theorem finite_wallCentres
    (hσ : ∀ q, Relative.atWall (IsCriticalIn fun J ↦ J.IsAllowed l) σ q)
    (s : Canon.TopologicalSimplex b.len) :
    ({z : Point (n + 1) b.len | z ∈ criticalPoints σ.family (Fin.last n) ∧ z.1.1 0 = 0} ∩
      Prod.snd ⁻¹' {s}).Finite := by
  obtain ⟨N, hN⟩ := CobordismLow.Generic.exists_isChartBound σ.family
  have hclosed : IsClosed {z : Point (n + 1) b.len | z.1.1 0 = 0} :=
    isClosed_eq ((continuous_apply 0).comp continuous_fst.fst) continuous_const
  refine (((isCompact_criticalPoints σ.family Fin.le_last).inter_right hclosed).inter_right
    (isClosed_singleton.preimage continuous_snd)).finite
      (isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2 ?_))
  rintro ⟨e, s'⟩ ⟨⟨hz, h0⟩, rfl : s' = s⟩
  let p : σ.family.total := ⟨(e, s'), hz.1⟩
  obtain ⟨c, hc⟩ := exists_isFrameChart σ p
  have hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 :=
    (fderiv_time_eq_zero_iff hc _).2 ((mem_criticalPoints_iff p).1 hz)
  have hinj : Function.Injective
      (CobordismGeneral.frameMap fun i ↦ projLinear (n + 1) N ((Opens.value σ p).1 i)) := by
    have hadm := (σ.str : TangentField (labelType (n + 1)) σ.family.total).isAdmissible p
    have hp : inclPoint N (projLinear (n + 1) N e, s') = p.1 :=
      inclPoint_projLinear (p := ((e, s') : Point (n + 1) b.len)) (hN.zero _ hz.1)
    have hv : ∀ i, inclLinear (n + 1) N (projLinear (n + 1) N ((Opens.value σ p).1 i)) =
        (Opens.value σ p).1 i := fun i ↦ by
      have h := hadm.2 i
      rw [← hp, verticalTangent_inclPoint hN.zero] at h
      obtain ⟨y, -, he⟩ := h
      rw [← he]
      exact congrArg _ (projLinear_inclLinear y)
    refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_
    have h := congrArg (inclLinear (n + 1) N) hξ
    simp only [frameMap_apply, map_sum, map_smul, hv, map_zero] at h
    exact funext (Fintype.linearIndependent_iff.1 hadm.1 ξ h)
  have hchart : CobordismGeneral.FramedFunctions.IsMemberChart σ.family s'
      (projLinear (n + 1) N e) fun ξ ↦ projLinear (n + 1) N (c ξ) :=
    { apply_zero := by rw [hc.apply_zero]
      eventually_mem := hc.eventually_mem.mono fun ξ hξ ↦ by
        rwa [inclPoint_projLinear (p := ((c ξ, s') : Point (n + 1) b.len)) (hN.zero _ hξ)]
      contDiffAt := hc.contDiffAt_projLinear N
      injective := by rwa [(hc.hasFDerivAt_projLinear N).fderiv] }
  have hiso := eventually_fderiv_ne_zero_of_cubic
    (f := fun ξ ↦ (c ξ).2 (Fin.last n)) (CobordismGeneral.contDiffAt_lastTime hc.contDiffAt_snd)
    hcrit fun w hw hker ↦ by
      have hdata := hσ p h0 c hc hcrit
      rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hdata
      obtain ⟨u, r, hwu, hu⟩ := exists_smul_cubic_ne_zero hdata hw hker
      exact ⟨u, r, hwu, (congrArg (fun J : CobordismGeneral.CriticalData (n + 1) ↦ J.cubic u)
        (criticalData_eq_ofJet hc.contDiffAt_snd (Opens.value σ p).2)).trans_ne hu⟩
  rw [eventually_nhdsWithin_iff] at hiso
  rw [← disjoint_iff]
  refine disjoint_principal_right.2 ?_
  rw [mem_nhdsWithin_iff_eventually]
  have hP : Continuous fun z : Point (n + 1) b.len ↦ projLinear (n + 1) N z.1 :=
    (projLinear (n + 1) N).continuous.comp continuous_fst
  filter_upwards [(hP.tendsto ((e, s') : Point (n + 1) b.len)).eventually
    (hchart.eventually_exists hN Fin.le_last (by simp) hiso)] with z hz' hzne
  rintro ⟨⟨hzc, -⟩, hzs : z.2 = s'⟩
  have hzi : inclPoint N (projLinear (n + 1) N z.1, s') = z := by
    rw [← hzs]
    exact inclPoint_projLinear (hN.zero _ hzc.1)
  obtain ⟨ξ, hξ, hcξ, hd⟩ := hz' (by rw [hzi]; exact hzc)
  refine hξ (fun h₀ ↦ hzne ?_) hd
  have he : z = inclPoint N (projLinear (n + 1) N e, s') := by
    rw [← hzi, ← hcξ, show ξ = 0 from h₀, hchart.apply_zero]
  rw [mem_singleton_iff, he]
  exact inclPoint_projLinear (p := ((e, s') : Point (n + 1) b.len)) (hN.zero _ hz.1)

end CobordismProgram.Collar
