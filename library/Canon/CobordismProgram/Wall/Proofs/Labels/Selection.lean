import Canon.CobordismGeneral.FramedFunctions.Proofs.RightInverse
import Canon.CobordismProgram.Wall.Proofs.Labels.Values

/-!
# Selecting labels on the wall

Let an open condition on critical data be convex in some directions of the label and be reachable
in these directions from every datum of a second class.  A labelled family with a wall, whose wall
has data in the second class, is deformed through families with a wall, by changing labels alone,
to one whose wall has data in the condition; nothing changes over a closed set of parameters
where the members have it already.  In particular adapted data are completed.

## Main results

* `CobordismProgram.Wall.exists_wallSelection`.
* `CobordismProgram.Wall.exists_completedWall`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism TopologicalSpace
open CobordismGeneral (CriticalData CriticalJet HasCriticalPointsIn IsOpenCondition labelType
  criticalData criticalData_eq_ofJet criticalData_of_atParam chartJet_symm exists_frameCharts
  isPointProperty_isCriticalIn ofJet IsFrameChart)
open CobordismGeneral.FramedFunctions (IsAdaptedData IsCompletedData PairLabel labelCovector
  convex_setOf_isCompletedData_shiftLabel isAdaptedData_ofJet_iff isAdaptedWith_ofJet_iff
  isOpenCondition_isCompletedData mixFrame_one)
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (value)
open CobordismLow.Tower (Deformation)
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Wall

variable {n : ℕ} {L : Type} [TopologicalSpace L] [AddCommGroup L] [IsTopologicalAddGroup L]
  [Module ℝ L] [ContinuousSMul ℝ L] {M : Type} [TopologicalSpace M] [AddCommGroup M] [Module ℝ M]
  [ContinuousAdd M] [ContinuousSMul ℝ M] (ι : M →L[ℝ] L) {P R : CriticalData (n + 1) L → Prop}
  {m : ℕ} {b : SimplexCategory}

omit [ContinuousSMul ℝ L] in
/-- Changes of the labels in the directions `ι` into an open condition which is convex in them,
zero over a closed set of parameters where the condition holds, are chosen continuously. -/
theorem exists_labelChange {k : Fin (n + 1) → ℕ} (hP : IsOpenCondition P)
    (hconv : ∀ J : CriticalData (n + 1) L, Convex ℝ {v | P (J.shiftLabel (ι v))})
    (hne : ∀ z : CriticalJet (n + 1) L, (∀ v w, z.1 v w = z.1 w v) → R (ofJet z) →
      ∃ v, P ((ofJet z).shiftLabel (ι v)))
    (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
    (hx : HasCriticalPointsIn R x) {S : Set (TopologicalSimplex b.len)} (hSc : IsClosed S)
    (hS : ∀ s ∈ S, HasCriticalPointsIn P (atParam x s)) :
    ∃ g : C(x.family.total, L), (∀ p, p.1.2 ∈ S → g p = 0) ∧ ∀ p c,
      IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 →
        P ((criticalData c (value x p).2).shiftLabel (g p)) := by
  classical
  let : MetricSpace x.family.total := metrizableSpaceMetric _
  let G : x.family.total → M → Prop := fun p v ↦ ∀ c,
    IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 →
        P ((criticalData c (value x p).2).shiftLabel (ι v))
  have hopen : ∀ v, IsOpen {p | G p v} := fun v ↦
    (isPointProperty_isCriticalIn (hP.shiftLabel (ι v))).isOpen x
  have hstart : ∀ p, ∃ v, G p v ∧ (p.1.2 ∈ S → v = 0) := fun p ↦ by
    by_cases hp : p.1.2 ∈ S
    · refine ⟨0, fun c hc hcrit ↦ ?_, fun _ ↦ rfl⟩
      rw [map_zero, CriticalData.shiftLabel_zero]
      exact criticalData_of_atParam (hS _ hp) hc hcrit
    obtain ⟨X, c₀, -, hpX, hchart, -, -, hind⟩ := exists_frameCharts x p
    by_cases hcr : fderiv ℝ (fun ξ ↦ (c₀ ⟨p, hpX⟩ ξ).2 (Fin.last n)) 0 = 0
    · have e := criticalData_eq_ofJet (hchart ⟨p, hpX⟩).contDiffAt_snd (a := (value x p).2)
      obtain ⟨v, hv⟩ := hne _ (chartJet_symm (hchart ⟨p, hpX⟩).contDiffAt_snd _)
        (e ▸ hx p _ (hchart ⟨p, hpX⟩) hcr)
      exact ⟨v, fun c hc hcrit ↦ (hind ⟨p, hpX⟩ c hc hcrit
        (hP.shiftLabel (ι v)).isKernelDetermined).2 (e ▸ hv), fun h ↦ absurd h hp⟩
    · exact ⟨0, fun c hc hcrit ↦ absurd (hind ⟨p, hpX⟩ c hc hcrit hP.isKernelDetermined).1 hcr,
        fun _ ↦ rfl⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun p ↦ {v | G p v ∧ (p.1.2 ∈ S → v = 0)})
    (fun p v hv w hw r r' hr hr' hrr' ↦
      ⟨fun c hc hcrit ↦ hconv _ (hv.1 c hc hcrit) (hw.1 c hc hcrit) hr hr' hrr',
        fun h ↦ by simp [hv.2 h, hw.2 h]⟩)
    fun p ↦ by
      obtain ⟨v, hv, hvS⟩ := hstart p
      refine ⟨v, ?_⟩
      by_cases hp : p.1.2 ∈ S
      · filter_upwards [(hopen v).mem_nhds hv] with q hq using ⟨hq, fun _ ↦ hvS hp⟩
      · filter_upwards [(hopen v).mem_nhds hv,
          (hSc.preimage (continuous_snd.comp continuous_subtype_val)).isOpen_compl.mem_nhds
            (show p ∈ _ from hp)] with q hq hqS using ⟨hq, fun h ↦ (hqS h).elim⟩
  exact ⟨⟨fun p ↦ ι (g p), ι.continuous.comp g.continuous⟩,
    fun p hp ↦ by simp [(hg p).2 hp], fun p ↦ (hg p).1⟩

variable [TietzeExtension.{0} L] {k : Fin (n + 2) → ℕ}

/-- **Selection of labels on the wall.** A family with a wall with data in `R` deforms through
families with a wall into one whose wall has data in `P`, fixing a closed set of parameters where
the walls of the members have data in `P`. -/
theorem exists_wallSelection (hP : IsOpenCondition P)
    (hconv : ∀ J : CriticalData (n + 1) L, Convex ℝ {v | P (J.shiftLabel (ι v))})
    (hne : ∀ z : CriticalJet (n + 1) L, (∀ v w, z.1 v w = z.1 w v) → R (ofJet z) →
      ∃ v, P ((ofJet z).shiftLabel (ι v)))
    (x : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k b)
    (hx : IsWallDataIn R x) {S : Set (TopologicalSimplex b.len)} (hSc : IsClosed S)
    (hS : ∀ s ∈ S, IsWallDataIn P (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k b) (G : Deformation x y),
      G.FixesOver S ∧ G.KeepsOver IsWalled univ ∧ IsWallDataIn P y := by
  obtain ⟨hw, hR⟩ := hx
  obtain ⟨g, hg0, hg⟩ := exists_labelChange ι hP hconv hne (wallFamily hw) hR hSc fun s hs ↦ by
    obtain ⟨h, hh⟩ := hS s hs
    change HasCriticalPointsIn P (CobordismLow.DimensionOne.pullField _ (wallFamily hw))
    rw [← wallFamily_pullField hw]
    exact hh
  obtain ⟨y, hy, G, hf, -, hfix, hval, hmem⟩ := exists_liftedValues hw
    (ContinuousMap.const _ 1) (fun _ ↦ by simp) (fun _ ↦ rfl) g hSc
    (fun _ _ _ ↦ rfl) hg0
  refine ⟨y, G, hfix, fun s _ r ↦ (hmem s r).1, hy, fun p c hc hcrit ↦ ?_⟩
  rw [hval p.1 p.2, ContinuousMap.const_apply, mixFrame_one] at hc ⊢
  simp only [hf] at hc
  exact hg ⟨p.1, hf ▸ p.2⟩ c hc hcrit

/-- **Completing the wall.** A family with a wall with adapted data deforms through families with
a wall, fixing a closed set of parameters where the walls of the members are completed, into one
with a completed wall. -/
theorem exists_completedWall {k : Fin (n + 2) → ℕ}
    (x : StructuredFamily (fieldStructure (labelType (n + 2) (PairLabel n))) m k b)
    (hx : IsWallDataIn (IsAdaptedData labelCovector) x) {S : Set (TopologicalSimplex b.len)}
    (hSc : IsClosed S) (hS : ∀ s ∈ S, IsWallDataIn IsCompletedData (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 2) (PairLabel n))) m k b)
      (G : Deformation x y),
      G.FixesOver S ∧ G.KeepsOver IsWalled univ ∧ IsWallDataIn IsCompletedData y :=
  exists_wallSelection (R := IsAdaptedData labelCovector)
    (ContinuousLinearMap.inr ℝ (Fin (n + 1) → ℝ) (Fin (n + 1) → Fin (n + 1) → ℝ))
    isOpenCondition_isCompletedData (fun J ↦ convex_setOf_isCompletedData_shiftLabel J)
    (fun j hj hR ↦ by
      have hA := (isAdaptedData_ofJet_iff j).1 hR
      obtain ⟨w, hw⟩ := hA.exists_isCompleted hj
      refine ⟨w - j.2.2.2.2, hj, (isAdaptedWith_ofJet_iff
        (j.1, j.2.1, j.2.2.1, j.2.2.2 + (0, w - j.2.2.2.2))).2 ⟨?_, ?_⟩⟩
      · simpa using hA
      · simpa using hw)
    x hx hSc hS

end CobordismProgram.Wall
