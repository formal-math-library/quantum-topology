import Canon.CobordismGeneral.Generation.Proofs.Classes.CriticalOpen
import Canon.CobordismGeneral.FramedFunctions.Proofs.Generic.IsolatedCritical

/-!
# Small clusters relative to a class of critical data

Let the data of a class have no kernel vector of the Hessian without cubic term, as Morse points
and births do.  A member with critical data in the class has finitely many critical points, so a
family with boundary in the class deforms, fixing the boundary, to one whose members have their
critical points in clusters as small as wished.

## Main results

* `CobordismGeneral.FramedFunctions.finite_criticalSlice_of_hasCriticalPointsIn`.
* `CobordismGeneral.FramedFunctions.exists_deformation_hasClustersIn_of_boundary`.
-/

open CategoryTheory Simplicial Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.Generic (atParam)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory} {L : Type} [TopologicalSpace L]
  {Q : CriticalData (n + 1) L → Prop}

/-- A frame chart in finitely many coordinates parametrises the member. -/
theorem _root_.CobordismGeneral.IsFrameChart.isMemberChart
    {σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b} {N : ℕ}
    (hN : CobordismLow.Generic.IsChartBound σ.family N) {p : σ.family.total}
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c) :
    IsMemberChart σ.family p.1.2 (projLinear (n + 1) N p.1.1)
      fun ξ ↦ projLinear (n + 1) N (c ξ) := by
  refine ⟨congrArg _ hc.apply_zero, hc.eventually_mem.mono fun ξ hξ ↦ ?_,
    hc.contDiffAt_projLinear N, ?_⟩
  · rw [inclPoint_projLinear (p := (c ξ, p.1.2)) (hN.zero _ hξ)]
    exact hξ
  · rw [(hc.hasFDerivAt_projLinear N).fderiv]
    have hadm := (σ.str : TangentField (labelType (n + 1) L) σ.family.total).isAdmissible p
    have hv : ∀ i, inclLinear (n + 1) N (projLinear (n + 1) N ((value σ p).1 i)) =
        (value σ p).1 i := fun i ↦ by
      have h := hadm.2 i
      rw [← inclPoint_projLinear (p := p.1) (hN.zero p.1 p.2), verticalTangent_inclPoint hN.zero]
        at h
      obtain ⟨y, -, hy⟩ := h
      calc inclLinear (n + 1) N (projLinear (n + 1) N ((value σ p).1 i))
          = inclLinear (n + 1) N (projLinear (n + 1) N (inclLinear (n + 1) N y)) :=
            congrArg (fun u ↦ inclLinear (n + 1) N (projLinear (n + 1) N u)) hy.symm
        _ = inclLinear (n + 1) N y := congrArg _ (projLinear_inclLinear y)
        _ = (value σ p).1 i := hy
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
    have h := congrArg (inclLinear (n + 1) N) hw
    simp only [frameMap_apply, map_sum, map_smul, hv, map_zero] at h
    exact funext (Fintype.linearIndependent_iff.1 hadm.1 w h)

/-- **Finitely many critical points.** If the data of a class have a nonzero cubic term on every
kernel vector of the Hessian, a member with data in the class has finitely many critical points. -/
theorem finite_criticalSlice_of_hasCriticalPointsIn
    (hQ : ∀ z : CriticalJet (n + 1) L, Q (ofJet z) → ∀ w ≠ 0, z.1 w = 0 → z.2.1 w w w ≠ 0)
    {σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b}
    (hσ : HasCriticalPointsIn Q σ) (t : TopologicalSimplex b.len) :
    (criticalSlice σ.family (Fin.last n) t).Finite := by
  obtain ⟨N, hN⟩ := CobordismLow.Generic.exists_isChartBound σ.family
  refine finite_criticalSlice (E := Fin (n + 1) → ℝ) hN Fin.le_last (Module.finrank_fin_fun ℝ) t
    fun x hx ↦ ?_
  obtain ⟨X, c, -, hpX, hchart, -⟩ := exists_frameCharts σ ⟨inclPoint N (x, t), hx.1⟩
  have hc := hchart ⟨_, hpX⟩
  have hmc := hc.isMemberChart hN
  have hx' : projLinear (n + 1) N (inclPoint N (x, t)).1 = x := by
    rw [inclPoint_eq]
    exact projLinear_inclLinear x
  have ht : (inclPoint N (x, t)).2 = t := congrArg Prod.snd (inclPoint_eq ..)
  simp only [hx', ht] at hmc
  refine ⟨_, hmc, fun w hw hker ↦ ⟨w, 1, (one_smul ℝ w).symm, ?_⟩⟩
  have hcrit : fderiv ℝ (fun ξ ↦ (c ⟨_, hpX⟩ ξ).2 (Fin.last n)) 0 = 0 :=
    fderiv_time_eq_zero hN.zero Fin.le_last (hmc.contDiffAt.differentiableAt (by simp))
      hmc.eventually_mem (by rw [hmc.apply_zero]; exact hx)
  have hJ := hσ _ _ hc hcrit
  rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hJ
  have h := hQ _ hJ w hw hker
  have e := congrArg (fun J : CriticalData (n + 1) L ↦ J.cubic w)
    (criticalData_eq_ofJet hc.contDiffAt_snd (value σ ⟨inclPoint N (x, t), hx.1⟩).2)
  exact fun h0 ↦ h (e.symm.trans h0)

/-- **Small clusters relative to a class.** A family whose members over the boundary have data in
such a class deforms, fixing the boundary and keeping an open property, to one whose members have
their critical points in clusters of a given open cover; the deformation is tracked in given
coordinates sufficient for the family, inside a given open set around it. -/
theorem exists_deformation_hasClustersIn_of_boundary
    (hQ : ∀ z : CriticalJet (n + 1) L, Q (ofJet z) → ∀ w ≠ 0, z.1 w = 0 → z.2.1 w w w ≠ 0)
    (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
    (hx : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) → HasCriticalPointsIn Q (atParam x s))
    {N : ℕ} (hN : CobordismLow.Generic.IsChartBound x.family N)
    {U : Set (((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × TopologicalSimplex b.len)} (hU : IsOpen U)
    (hxU : ∀ q, inclPoint N q ∈ x.family.total → q ∈ U)
    {𝒰 : Set (Set (Canon.Bordism.Ambient (n + 1)))} (h𝒰 : ∀ V ∈ 𝒰, IsOpen V)
    (hcov : ⋃₀ 𝒰 = univ)
    (P : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k ⦋0⦌ → Prop)
    (hPopen : ∀ {a : SimplexCategory}
      (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a),
        IsOpen {t | P (atParam y t)})
    (hP : ∀ s, P (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
      (G : CobordismLow.Tower.Deformation x y),
      G.FixesOver {s | ∃ i, s i = 0} ∧ G.KeepsOver P univ ∧
      (∀ s, HasClustersIn 𝒰 y.family (Fin.last n) s) ∧
      IsTracked G N U :=
  exists_deformation_hasClustersIn x hN hU hxU Fin.le_last h𝒰 hcov P (fun y ↦ hPopen y) hP
    fun s hs ↦
    (hasClustersIn_atParam 𝒰 x (Fin.last n) s (stdSimplex.vertex 0)).1 <|
      hasClustersIn_of_finite h𝒰 hcov Fin.le_last
        (finite_criticalSlice_of_hasCriticalPointsIn hQ (hx s hs) _)

end CobordismGeneral.FramedFunctions
