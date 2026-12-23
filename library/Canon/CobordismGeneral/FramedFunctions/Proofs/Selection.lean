import Canon.CobordismGeneral.FramedFunctions.Proofs.Lifting
import Canon.CobordismGeneral.Generation.Proofs.Classes.CriticalOpen
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Selecting labels inside an open convex condition

Let an open condition on critical data be convex in some directions of the label and be reachable
in these directions from every datum of a second class.  Then a family with data in the second
class is deformed, by changing labels alone, to one with data in the condition; where the members
have their data in the condition already, on a closed set of parameters, nothing changes.

## Main definitions

* `CobordismGeneral.CriticalData.shiftLabel`: the data with a translated label.

## Main results

* `CobordismGeneral.IsOpenCondition.shiftLabel`: translated open conditions are open.
* `CobordismGeneral.FramedFunctions.exists_labelSelection`.
-/

open Set Filter Canon.Bordism TopologicalSpace
open CobordismLow
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismGeneral

variable {n : ℕ} {L : Type} [AddCommGroup L]

/-- Critical data with the label translated. -/
def CriticalData.shiftLabel (J : CriticalData n L) (v : L) : CriticalData n L :=
  { J with label := J.label + v }

/-- Translating the label by zero changes nothing. -/
theorem CriticalData.shiftLabel_zero (J : CriticalData n L) : J.shiftLabel 0 = J := by
  simp [CriticalData.shiftLabel]

set_option maxSynthPendingDepth 3 in
/-- A translated open condition is an open condition. -/
theorem IsOpenCondition.shiftLabel [TopologicalSpace L] [ContinuousAdd L]
    {P : CriticalData (n + 1) L → Prop} (hP : IsOpenCondition P) (v : L) :
    IsOpenCondition fun J ↦ P (J.shiftLabel v) where
  isOpen := hP.isOpen.preimage
    (f := fun z : SymmetricJet (n + 1) (L := L) ↦
      (⟨(z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2 + v), z.2⟩ : SymmetricJet (n + 1) (L := L)))
    ((continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_snd)).add continuous_const)))).comp
          continuous_subtype_val |>.subtype_mk _)
  isKernelDetermined z z' hs h₁ h₂ h₃ h := hP.isKernelDetermined
    (z.1, z.2.1, z.2.2.1, z.2.2.2 + v) (z'.1, z'.2.1, z'.2.2.1, z'.2.2.2 + v) hs h₁
    (by simp only [h₂]) h₃ h

namespace FramedFunctions

variable [TopologicalSpace L] [IsTopologicalAddGroup L] [Module ℝ L] [ContinuousSMul ℝ L]
  {M : Type} [TopologicalSpace M] [AddCommGroup M] [Module ℝ M] [ContinuousAdd M]
  [ContinuousSMul ℝ M] (ι : M →L[ℝ] L) {P R : CriticalData (n + 1) L → Prop}
  {m : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory}

/-- **Selection of labels.** Let `P` be an open condition, convex in the directions `ι` of the
label and met in these directions from all data in `R`.  A family with data in `R` deforms
through families with the same members into one with data in `P`, keeping `P` over a closed set
of parameters where the members have it. -/
theorem exists_labelSelection (hP : IsOpenCondition P)
    (hconv : ∀ J : CriticalData (n + 1) L, Convex ℝ {v | P (J.shiftLabel (ι v))})
    (hne : ∀ z : CriticalJet (n + 1) L, (∀ v w, z.1 v w = z.1 w v) → R (ofJet z) →
      ∃ v, P ((ofJet z).shiftLabel (ι v)))
    (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
    (hx : HasCriticalPointsIn R x) {S : Set (Canon.TopologicalSimplex b.len)} (hSc : IsClosed S)
    (hS : ∀ s ∈ S, HasCriticalPointsIn P (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
      (G : Tower.Deformation x y),
      (∀ s r, (G.member s r).family = (atParam x s).family) ∧
        G.KeepsOver (HasCriticalPointsIn P) S ∧ HasCriticalPointsIn P y := by
  classical
  let : MetricSpace x.family.total := metrizableSpaceMetric _
  -- the admissible changes at a point
  let t : x.family.total → Set M := fun p ↦ {v | (p.1.2 ∈ S → v = 0) ∧
    ∀ c, IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 →
        P ((criticalData c (value x p).2).shiftLabel (ι v))}
  have hopen : ∀ v : M, IsOpen {p | ∀ c,
      IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 →
        P ((criticalData c (value x p).2).shiftLabel (ι v))} := fun v ↦
    (isPointProperty_isCriticalIn (hP.shiftLabel (ι v))).isOpen x
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const (t := t)
    (fun p v hv w hw r r' hr hr' hrr' ↦ ⟨fun h ↦ by simp [hv.1 h, hw.1 h], fun c hc hcrit ↦
      hconv _ (hv.2 c hc hcrit) (hw.2 c hc hcrit) hr hr' hrr'⟩)
    fun p ↦ by
      by_cases hp : p.1.2 ∈ S
      · refine ⟨0, ?_⟩
        have h₀ : ∀ c, IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 c →
            fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 →
              P ((criticalData c (value x p).2).shiftLabel (ι 0)) := fun c hc hcrit ↦ by
          rw [map_zero, CriticalData.shiftLabel_zero]
          exact criticalData_of_atParam (hS _ hp) hc hcrit
        filter_upwards [(hopen 0).mem_nhds h₀] with q hq using ⟨fun _ ↦ rfl, hq⟩
      · obtain ⟨X, c₀, -, hpX, hchart, -, -, hind⟩ := exists_frameCharts x p
        obtain ⟨v, hv⟩ : ∃ v, ∀ c,
            IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 c →
            fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 →
              P ((criticalData c (value x p).2).shiftLabel (ι v)) := by
          by_cases hcr : fderiv ℝ (fun ξ ↦ (c₀ ⟨p, hpX⟩ ξ).2 (Fin.last n)) 0 = 0
          · have hJ := hx p _ (hchart ⟨p, hpX⟩) hcr
            rw [criticalData_eq_ofJet (hchart ⟨p, hpX⟩).contDiffAt_snd] at hJ
            obtain ⟨v, hv⟩ := hne _
              (chartJet_symm (hchart ⟨p, hpX⟩).contDiffAt_snd _) hJ
            rw [← criticalData_eq_ofJet (hchart ⟨p, hpX⟩).contDiffAt_snd] at hv
            exact ⟨v, fun c hc hcrit ↦ (hind ⟨p, hpX⟩ c hc hcrit
              (hP.shiftLabel (ι v)).isKernelDetermined).2 hv⟩
          · exact ⟨0, fun c hc hcrit ↦ absurd
              (hind ⟨p, hpX⟩ c hc hcrit hP.isKernelDetermined).1 hcr⟩
        refine ⟨v, ?_⟩
        filter_upwards [(hopen v).mem_nhds hv,
          ((hSc.preimage (continuous_snd.comp continuous_subtype_val)).isOpen_compl.mem_nhds
            (show p ∈ _ from hp))] with q hq hqS using ⟨fun h ↦ (hqS h).elim, hq⟩
  obtain ⟨y, G, hy, hfam, hval, hkeep⟩ :=
    exists_labelDeformation x ⟨fun p ↦ ι (g p), ι.continuous.comp g.continuous⟩
  refine ⟨y, G, hfam, hkeep _ S (fun p hp ↦ by simp [(hg p).1 hp]) hS, fun p c hc hcrit ↦ ?_⟩
  rw [hval p.1 p.2] at hc ⊢
  simp only [hy] at hc
  exact (hg ⟨p.1, hy ▸ p.2⟩).2 c hc hcrit

end FramedFunctions

end CobordismGeneral
