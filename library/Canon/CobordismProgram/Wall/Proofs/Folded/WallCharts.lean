import Canon.CobordismGeneral.Generation.Proofs.Classes.CriticalOpen

/-!
# Frame charts on submanifolds with fields of frames

A family of submanifolds, closed over nothing and cut by no grid, with a continuous field of
frames and labels has near each point frame charts with continuous jets, which see every critical
point of the last time as any other frame chart does.  So an open condition on critical data holds
on an open set of points.  This is what a wall of a family of bordisms needs, as it need not be a
family of bordisms itself.

## Main results

* `CobordismProgram.Folded.isOpen_setOf_chartsIn`: openness of a condition on critical data.
-/

open Set Filter Canon Canon.Bordism
open CobordismGeneral (CriticalData SymmetricJet IsFrameChart IsKernelDetermined IsOpenCondition
  ofJet chartJet chartJet_symm criticalData criticalData_eq_ofJet planeChart frameMap
  frameMap_apply isFrameChart_planeChart continuous_chartJet_planeChart mem_of_planeChart
  inclLinear_fibreDeriv_project bijective_frameMap_of_finrank)
open scoped ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace CobordismProgram.Folded

variable {n l : ℕ} {M : Set (Point (n + 1) l)} {L : Type} [TopologicalSpace L]
  {v : M → Fin (n + 1) → Ambient (n + 1)} {a : M → L} {Q : CriticalData (n + 1) L → Prop}

/-- Every frame chart at a point of a set with frames and labels that is critical for the last time
has data in `Q`. -/
def ChartsIn (Q : CriticalData (n + 1) L → Prop) (v : M → Fin (n + 1) → Ambient (n + 1))
    (a : M → L) (p : M) : Prop :=
  ∀ c, IsFrameChart (fibre M p.1.2) p.1.1 (v p) c →
    fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 → Q (criticalData c (a p))

/-- **Open conditions on critical data hold on open sets of points.** -/
theorem isOpen_setOf_chartsIn {N : ℕ} (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0)
    (hfam : IsFibrewiseSubmanifold (n + 1) (inclPoint N ⁻¹' M)) (hv : Continuous v)
    (ha : Continuous a) (hind : ∀ p, LinearIndependent ℝ (v p))
    (htan : ∀ p i, v p i ∈ verticalTangent M p.1) (hQ : IsOpenCondition Q) :
    IsOpen {p | ChartsIn Q v a p} := by
  classical
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  let pr : M → ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × TopologicalSimplex l :=
    fun q ↦ (projLinear (n + 1) N q.1.1, q.1.2)
  have hpr : Continuous pr :=
    ((projLinear (n + 1) N).continuous.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd
  have hincl : ∀ q, inclPoint N (pr q) = q.1 := fun q ↦ inclPoint_projLinear (hN q.1 q.2)
  have hS : ∀ q, pr q ∈ inclPoint N ⁻¹' M := fun q ↦ (congrArg (· ∈ M) (hincl q)).mpr q.2
  -- a graph over the tangent space at the point
  let T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, (pr p).2) ∈ inclPoint N ⁻¹' M} (pr p).1)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : (Fin N → ℝ) × (Fin (n + 1) → ℝ) →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ y : T, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  obtain ⟨O, W, sec, hO, hW, hpW, hsec, hval, huniq⟩ :=
    hfam.exists_graph (p := pr p) (hS p) rfl π hπ
  let X : Set M := pr ⁻¹' W
  let base : ↥X → T × TopologicalSimplex l := fun q ↦ (π (pr q.1).1, (pr q.1).2)
  let vec : ↥X → Fin (n + 1) → T := fun q i ↦ π (projLinear (n + 1) N (v q.1 i))
  have hbase : Continuous base :=
    (π.continuous.comp (hpr.comp continuous_subtype_val).fst).prodMk
      (hpr.comp continuous_subtype_val).snd
  have hvec : Continuous vec := continuous_pi fun i ↦ π.continuous.comp
    ((projLinear (n + 1) N).continuous.comp
      ((continuous_apply i).comp (hv.comp continuous_subtype_val)))
  have hmem : ∀ q : ↥X, base q ∈ O ∧ sec (base q) = (pr q.1).1 := fun q ↦ huniq _ q.2 (hS q.1)
  have hframe : ∀ (q : ↥X) i,
      inclLinear (n + 1) N (fibreDeriv sec (base q) (vec q i)) = v q.1 i := fun q i ↦
    inclLinear_fibreDeriv_project hN π hπ hO hW hsec hval huniq q.2 (hS q.1)
      (by rw [hincl]; exact htan q.1 i)
  let c : ↥X → (Fin (n + 1) → ℝ) → Ambient (n + 1) := fun q ↦ planeChart sec (base q) (vec q)
  have hchart : ∀ q, IsFrameChart (fibre M q.1.1.2) q.1.1.1 (v q.1) (c q) := fun q ↦ by
    have h := isFrameChart_planeChart (S := fibre M q.1.1.2) hsec hO (hmem q).1
      (fun e he ↦ show (inclLinear (n + 1) N (sec (e, q.1.1.2)), q.1.1.2) ∈ M by
        rw [← inclPoint_eq (sec (e, q.1.1.2), q.1.1.2)]
        exact (hval _ he).1) (hframe q)
    rwa [(hmem q).2, show inclLinear (n + 1) N (pr q.1).1 = q.1.1.1 from
      congrArg Prod.fst ((inclPoint_eq (pr q.1)).symm.trans (hincl q.1))] at h
  obtain ⟨hjet, -⟩ := continuous_chartJet_planeChart hsec hO hbase hvec
    (ha.comp continuous_subtype_val) fun q ↦ (hmem q).1
  have hd := (continuous_chartJet_planeChart hsec hO hbase hvec (lab := fun _ ↦ (0 : ℝ))
    continuous_const fun q ↦ (hmem q).1).2
  -- another chart at the same point reads the same
  have hother : ∀ (q : ↥X) c', IsFrameChart (fibre M q.1.1.2) q.1.1.1 (v q.1) c' →
      fderiv ℝ (fun ξ ↦ (c' ξ).2 (Fin.last n)) 0 = 0 →
        fderiv ℝ (fun ξ ↦ (c q ξ).2 (Fin.last n)) 0 = 0 ∧
          (Q (criticalData (c q) (a q.1)) → Q (criticalData c' (a q.1))) := fun q c' hc' hcrit ↦ by
    have hu : LinearIndependent ℝ (vec q) := LinearIndependent.of_comp
      ((inclLinear (n + 1) N).comp (fibreDeriv sec (base q))).toLinearMap <| by
        simpa [Function.comp_def, hframe q] using hind q.1
    refine mem_of_planeChart hsec (hmem q).1
      (bijective_frameMap_of_finrank (hfam.finrank_span_tangentConeAt (hS p)) hu).2
      hc'.contDiffAt_snd (ψ := fun ξ ↦ π (projLinear (n + 1) N (c' ξ)))
      (π.contDiff.contDiffAt.comp 0 (hc'.contDiffAt_projLinear N))
      (congrArg (fun e ↦ π (projLinear (n + 1) N e)) hc'.apply_zero)
      ((π.hasFDerivAt.comp (0 : Fin (n + 1) → ℝ) (hc'.hasFDerivAt_projLinear N)).congr_fderiv
        (ContinuousLinearMap.ext fun ξ ↦ by simp [frameMap_apply, vec])) ?_ hcrit
      hQ.isKernelDetermined _
    have hnear : Tendsto (fun ξ ↦ (projLinear (n + 1) N (c' ξ), (pr q.1).2)) (𝓝 0)
        (𝓝 (pr q.1)) := by
      have h := ((projLinear (n + 1) N).continuous.continuousAt.comp hc'.continuousAt).prodMk
        (continuousAt_const (y := (pr q.1).2))
      simp only [ContinuousAt, Function.comp_def, hc'.apply_zero] at h
      exact h
    filter_upwards [hc'.eventually_mem, hnear.eventually (hW.mem_nhds q.2)] with ξ hξ hξW
    have hin : inclPoint N (projLinear (n + 1) N (c' ξ), (pr q.1).2) = (c' ξ, q.1.1.2) :=
      inclPoint_projLinear (p := ((c' ξ, q.1.1.2) : Point (n + 1) l)) (hN _ hξ)
    exact (congrArg Prod.snd
      (huniq _ hξW (show inclPoint N _ ∈ M by rw [hin]; exact hξ)).2).symm
  have hXp : X ∈ 𝓝 p := (hW.preimage hpr).mem_nhds hpW
  have key : ∀ᶠ q : ↥X in 𝓝 ⟨p, hpW⟩, ChartsIn Q v a q.1 := by
    by_cases h₀ : fderiv ℝ (fun ξ ↦ (c ⟨p, hpW⟩ ξ).2 (Fin.last n)) 0 = 0
    · have hQp := hp _ (hchart ⟨p, hpW⟩) h₀
      rw [criticalData_eq_ofJet (hchart ⟨p, hpW⟩).contDiffAt_snd] at hQp
      filter_upwards [(hQ.isOpen.preimage (hjet.subtype_mk fun q ↦
          chartJet_symm (hchart q).contDiffAt_snd _)).mem_nhds
        (show (⟨p, hpW⟩ : ↥X) ∈ _ from hQp)] with q hq c' hc' hcrit
      refine (hother q c' hc' hcrit).2 ?_
      rw [criticalData_eq_ofJet (hchart q).contDiffAt_snd]
      exact hq
    · filter_upwards [hd.continuousAt.eventually_ne h₀] with q hq c' hc' hcrit
      exact absurd (hother q c' hc' hcrit).1 hq
  rw [nhds_subtype_eq_comap, eventually_comap] at key
  filter_upwards [key, hXp] with q hq hqX
  exact hq ⟨q, hqX⟩ rfl

end CobordismProgram.Folded
