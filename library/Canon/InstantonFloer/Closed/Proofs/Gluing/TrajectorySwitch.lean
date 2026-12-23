/-
Signs of trajectories from the switch theory.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.AuxiliaryPair
import Canon.InstantonFloer.Closed.Proofs.Naturality.PointFraming
import Canon.InstantonFloer.Closed.Proofs.Naturality.RotatedClasses
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.IndexOneOrientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SolutionSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SwitchTheory

/-!
# Signs of trajectories from the switch theory

Where the switch theory holds, a regular trajectory of index one between non-degenerate
irreducible critical points has a sign for framings of its ends: any two auxiliary borders are
positive on the velocity, which spans the kernel, so they give one orientation.

## Main results

* `FarTopology.InstantonClosed.HasSwitchTheory.exists_isTrajectorySign`: the sign.
* `FarTopology.InstantonClosed.HasSwitchTheory.existsUnique_isOrbitSign`: one sign for each orbit.
-/

open scoped Manifold ContDiff
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A : ℝ → Form M}
  {bA c : Border (PairPath M) (PairPath M)}

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The borders of an auxiliary pair frame the operators of the switch square's two ends. -/
theorem isPathFraming_of_isAuxiliaryPair (h : IsAuxiliaryPair P π bA c A) :
    IsPathFraming e (fun t => hessian P π (A t)) bA ∧
      IsPathComplexFraming e (fun t => hessian P π (A t)) c := by
  obtain ⟨hm, -, hb, -, hc⟩ := h
  refine ⟨⟨by simp [hm], ?_⟩, ?_⟩
  · rw [pathOperator_hessian_zero, coe_orientationSubmodule]
    exact hb
  · rw [IsPathComplexFraming, coe_orientationSubmodule]
    exact hc

omit [ConnectedSpace M] in
/-- All auxiliary pairs give one orientation at the two ends. -/
theorem IsSwitchable.eventually_relSign_auxiliary {fα fβ : Border (PairPath M) (PairPath M)}
    (hA : IsSwitchable e (fun t => hessian P π (A t)) fα fβ) (h : IsFlowLine P π α β A)
    {bA' c' : Border (PairPath M) (PairPath M)} (hp : IsAuxiliaryPair P π bA c A)
    (hp' : IsAuxiliaryPair P π bA' c' A) : ∀ᶠ T : ℝ in atTop,
      relSign (switchOperator (fun t => hessian P π (A t)) (T, -T))
          (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
          (gluedBorder bA' fα (T, -T)) (gluedBorder bA fα (T, -T)) = 1 ∧
        relSign (switchOperator (fun t => hessian P π (A t)) (-T, T))
          (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
          (gluedBorder c fβ (-T, T)) (gluedBorder c' fβ (-T, T)) = 1 := by
  obtain ⟨hb, hc⟩ := isPathFraming_of_isAuxiliaryPair hp
  obtain ⟨hb', hc'⟩ := isPathFraming_of_isAuxiliaryPair hp'
  have hv : velocity A ∈ orientationSubmodule e := by
    refine sectionsSubmodule_le_orientationSubmodule ?_
    rw [← SetLike.mem_coe, coe_sectionsSubmodule]
    exact velocity_mem_sections h
  have h1 := relSign_eq_one_of_pos_of_mem_ker hA.linear hv
    (by rw [pathOperator_hessian_zero]; exact linearizedOperator_velocity h)
    hp'.1 hp'.2.1 hp.1 hp.2.1 hb'.2 hb.2 hp'.2.2.2.1 hp.2.2.2.1
  exact ((hA.relSign_early bA bA' hb hb').and (hA.relSign_late c c' hc hc')).mono
    fun T hT => ⟨hT.1.trans h1, hT.2⟩

/-- **A trajectory has a sign** for framings of its ends. -/
theorem HasSwitchTheory.exists_isTrajectorySign (hS : HasSwitchTheory P π)
    {fα fβ : Border (PairPath M) (PairPath M)} (hα : IsEndFraming P π α fα)
    (hβ : IsEndFraming P π β fβ) (hndα : IsNondegenerate P π α) (hndβ : IsNondegenerate P π β)
    (h : IsFlowLine P π α β A) (hreg : IsRegular P π A) (hone : HasIndexOne P π A) :
    ∃ σ, IsTrajectorySign P π fα fβ A σ := by
  have hA := hS.switchable α β A fα fβ hα hβ (isEndPath_of_isFlowLine h)
  obtain ⟨σ, hσ⟩ := exists_isTrajectorySign_translate hA.framed
    (exists_isAuxiliaryPair hα.1 hβ.1 hα.2.1 hβ.2.1 hndα hndβ h hreg hone)
    (fun bA c hp => hA.exists_glued bA c (isPathFraming_of_isAuxiliaryPair hp).1
      (isPathFraming_of_isAuxiliaryPair hp).2)
    fun _ _ _ _ hp hp' => hA.eventually_relSign_auxiliary h hp hp'
  exact ⟨σ, by simpa using hσ 0⟩

/-- **An orbit of index one has exactly one sign**, for admissible data with a switch theory. -/
theorem HasSwitchTheory.existsUnique_isOrbitSign (hS : HasSwitchTheory P π)
    (ha : IsAdmissible P π) (d : OrientationData P π) {a b : IrreducibleCriticalClass P π}
    {O : Set (ℝ → Form M)} (hO : O ∈ trajectoryOrbits d a b) : ∃! σ, IsOrbitSign d a b O σ := by
  have hends : ∀ p ∈ indexOneTrajectories d a b, IsEndFraming P π (d.rep a) (d.framing a) ∧
      IsEndFraming P π (gaugeTransform e p.2 (d.rep b))
        ((d.framing b).transport (gaugeConj p.2) (gaugeConj p.2⁻¹)) := fun p hp => by
    rw [← pointFraming_rep d a, ← pointFraming_rep_gauge d b hp.1]
    exact ⟨isEndFraming_pointFraming d (mem_criticalSet_rep d a) (isIrreducible_rep d a),
      isEndFraming_pointFraming d
        (gaugeTransform_mem_criticalSet P π hp.1 (mem_criticalSet_rep d b))
        (isIrreducible_gaugeTransform (isIrreducible_rep d b) hp.1)⟩
  have hsw := fun p hp => hS.switchable _ _ p.1 _ _ (hends p hp).1 (hends p hp).2
    (isEndPath_of_isFlowLine hp.2.1)
  exact existsUnique_isOrbitSign_of_switch d hO (fun p hp => (hsw p hp).framed)
    (fun p hp => exists_isAuxiliaryPair (hends p hp).1.1 (hends p hp).2.1 (hends p hp).1.2.1
      (hends p hp).2.2.1 (ha.2.1 _ (hends p hp).1.1) (ha.2.1 _ (hends p hp).2.1) hp.2.1
      (ha.2.2 _ (hends p hp).1.1 _ (hends p hp).2.1 _ hp.2.1) hp.2.2)
    (fun p hp bA c hpair => (hsw p hp).exists_glued bA c
      (isPathFraming_of_isAuxiliaryPair hpair).1 (isPathFraming_of_isAuxiliaryPair hpair).2)
    fun p hp _ _ _ _ hpair hpair' => (hsw p hp).eventually_relSign_auxiliary hp.2.1 hpair hpair'

end FarTopology.InstantonClosed

end
