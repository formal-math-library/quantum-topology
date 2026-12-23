/-
The homology of admissible data in a rotated frame.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Cylinder.EndFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectorySwitch
import Canon.InstantonFloer.Closed.Proofs.Grading.IndexOne
import Canon.InstantonFloer.Closed.Proofs.Naturality.PairSign
import Canon.InstantonFloer.Closed.Proofs.Spectral.FlowGauge
import Canon.InstantonFloer.Closed.Proofs.Spectral.Shift
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.SignCharacter

/-!
# The homology in a rotated frame

A rotation of the frame changes the sign of each trajectory of index one by the sign of its pair
of ends.  This sign is a cocycle whose character is a power of the degree, so admissible data and
their rotation have the same homology in every degree.

## Main results

* `FarTopology.InstantonClosed.IsRotation.isTrajectorySign_turn_iff`: trajectories.
* `FarTopology.InstantonClosed.IsRotation.exists_gradedHomology_equiv`: the homology.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element}

omit [CompactSpace M] [T2Space M] in
/-- The velocity of a trajectory is the vector field along it. -/
theorem velocity_eq_of_isFlowLine {α β : Form M} {A : ℝ → Form M} (h : IsFlowLine P π α β A) :
    velocity A = fun t => (0, vectorField P π (A t)) :=
  funext fun t => Prod.ext rfl (funext fun a => funext fun x => h.2.2.1 t a x)

namespace IsRotation

variable [ConnectedSpace M] (h : IsRotation e e') {d : OrientationData P π}
  {d' : OrientationData (h.rotatedFamily P) (h.rotatedElement π)} (ha : IsAdmissible P π)
  (hS : HasSwitchTheory P π)
  (hS' : HasSwitchTheory (h.rotatedFamily P) (h.rotatedElement π)) {α β : Form M}
  {A : ℝ → Form M}
include h ha hS hS'

/-- **A rotation changes the sign of a trajectory by the sign of its ends.** -/
theorem isTrajectorySign_turn_iff (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β) (hf : IsFlowLine P π α β A)
    (hone : HasIndexOne P π A) (σ : ℤ) :
    IsTrajectorySign (h.rotatedFamily P) (h.rotatedElement π)
        (pointFraming d' (matForm (e.transition e') α))
        (pointFraming d' (matForm (e.transition e') β))
        (fun t => matForm (e.transition e') (A t)) (((h.pairSign d d' α β : ℤˣ) : ℤ) * σ) ↔
      IsTrajectorySign P π (pointFraming d α) (pointFraming d β) A σ := by
  have hA := isEndPath_of_isFlowLine hf
  have hfα := isEndFraming_pointFraming d hα.1 hα.2
  have hfβ := isEndFraming_pointFraming d hβ.1 hβ.2
  have hf' := h.isFlowLine_rotated π hα.1.1 hβ.1.1 hf
  have hreg := ha.2.2 α hα.1 β hβ.1 A hf
  have ha' := h.isAdmissible_rotated π ha
  have hgα := h.isEndFraming_turn (d' := d') hα
  have hgβ := h.isEndFraming_turn (d' := d') hβ
  obtain ⟨σ₁, hσ₁⟩ := hS.exists_isTrajectorySign hfα hfβ (ha.2.1 α hα.1) (ha.2.1 β hβ.1) hf
    hreg hone
  obtain ⟨σ₂, hσ₂⟩ := hS'.exists_isTrajectorySign hgα hgβ (ha'.2.1 _ hgα.1) (ha'.2.1 _ hgβ.1)
    hf' (h.isRegular_rotated π hf.1 hreg) ((h.hasIndexOne_rotated_iff π hf.1).2 hone)
  -- the two signs along one auxiliary framing
  have key : σ₂ = ((h.pairSign d d' α β : ℤˣ) : ℤ) * σ₁ := by
    obtain ⟨bA, c, hp, -⟩ := hσ₁.2.1
    obtain ⟨hb, -⟩ := isPathFraming_of_isAuxiliaryPair hp
    obtain ⟨h₁, h₂⟩ := h.isSwitchable_both (d := d) (d' := d') hα hβ hS hS' hA
    have hb' := h.isPathFraming_turn hA.1 hb
    obtain ⟨s, hsu, hs⟩ := h₁.exists_isPathSign hb
    obtain ⟨s', hsu', hs'⟩ := h₂.exists_isPathSign hb'
    have hpos : IsPositiveOn (h.turnBorderEquiv.push bA)
        (velocity fun t => matForm (e.transition e') (A t)) := fun i => by
      have hv : (velocity fun t => matForm (e.transition e') (A t)) =
          h.turnBorderEquiv.unknown (velocity A) := by
        rw [velocity_eq_of_isFlowLine hf', velocity_eq_of_isFlowLine hf,
          (h.turnBorderEquiv_apply _).1]
        funext t
        rw [h.vectorField_rotated π (hf.1 t)]
        rfl
      show 0 < bA.Q (h.turnBorderEquiv.unknown.symm _) i
      rw [hv, LinearEquiv.symm_apply_apply]
      exact hp.2.2.2.1 i
    have e₁ := h₁.eq_of_isTrajectorySign hσ₁ hp.1 hp.2.1 hb hp.2.2.2.1 hs
    have e₂ := h₂.eq_of_isTrajectorySign (bA := h.turnBorderEquiv.push bA) hσ₂ hp.1 hp.2.1
      hb' hpos hs'
    rw [← h.eq_pairSign hα hβ hS hS' hA (s := (hsu.mul hsu').unit)
      ⟨bA, s, s', hb, hs, hs', rfl⟩, IsUnit.unit_spec, ← e₁, ← e₂]
    linear_combination (-s') * Int.isUnit_mul_self hsu
  have huniq : ∀ {τ}, IsTrajectorySign P π (pointFraming d α) (pointFraming d β) A τ → τ = σ₁ :=
    fun {τ} hτ => by
      obtain ⟨bA, c, hp, hg⟩ := hτ.2.1
      exact hσ₁.2.2 bA c hp τ hτ.1 hg
  refine ⟨fun hσ => ?_, fun hσ => ?_⟩
  · obtain ⟨bA, c, hp, hg⟩ := hσ.2.1
    have h2 := hσ₂.2.2 bA c hp _ hσ.1 hg
    rw [key] at h2
    rwa [mul_left_cancel₀ (Units.ne_zero _) h2]
  · rw [huniq hσ, ← key]
    exact hσ₂

/-- **The signs of an orbit in the two frames.** -/
theorem isOrbitSign_turn_iff (hrep : h.IsRotatedData π d d') (a b : IrreducibleCriticalClass P π)
    {u : ℤˣ} (hu : ∀ p ∈ indexOneTrajectories d a b,
      h.pairSign d d' (d.rep a) (gaugeTransform e p.2 (d.rep b)) = u)
    {O : Set (ℝ → Form M)} (σ : ℤ) :
    IsOrbitSign d' (h.classEquiv π a) (h.classEquiv π b)
        ((fun A t => matForm (e.transition e') (A t)) '' O) ((u : ℤ) * σ) ↔
      IsOrbitSign d a b O σ := by
  have hinj : Function.Injective fun (O : Set (ℝ → Form M)) =>
      (fun A t => matForm (e.transition e') (A t)) '' O :=
    Function.Injective.image_injective fun _ _ hAB =>
      funext fun t => h.matForm_injective (congrFun hAB t)
  have key : ∀ A g, (A, g) ∈ indexOneTrajectories d a b →
      (IsTrajectorySign (h.rotatedFamily P) (h.rotatedElement π)
          (d'.framing (h.classEquiv π a))
          ((d'.framing (h.classEquiv π b)).transport (gaugeConj g) (gaugeConj g⁻¹))
          (fun t => matForm (e.transition e') (A t)) ((u : ℤ) * σ) ↔
        IsTrajectorySign P π (d.framing a) ((d.framing b).transport (gaugeConj g) (gaugeConj g⁻¹))
          A σ) := fun A g hp => by
    obtain ⟨hg, hf, hone⟩ := hp
    rw [← pointFraming_rep d' (h.classEquiv π a), ← pointFraming_rep_gauge d' _ hg, hrep a,
      hrep b, gaugeTransform_matForm e e', ← pointFraming_rep d a,
      ← pointFraming_rep_gauge d b hg, ← hu (A, g) ⟨hg, hf, hone⟩]
    exact h.isTrajectorySign_turn_iff ha hS hS' ⟨mem_criticalSet_rep d a, isIrreducible_rep d a⟩
      ⟨gaugeTransform_mem_criticalSet P π hg (mem_criticalSet_rep d b),
        isIrreducible_gaugeTransform (isIrreducible_rep d b) hg⟩ hf hone σ
  have horb : ∀ A : ℝ → Form M, translationOrbit (fun t => matForm (e.transition e') (A t)) =
      (fun A t => matForm (e.transition e') (A t)) '' O ↔ translationOrbit A = O := fun A => by
    rw [translationOrbit_matForm]
    exact hinj.eq_iff
  have hmem := h.mem_indexOneTrajectories_rotated_iff π hrep a b
  refine and_congr ⟨?_, ?_⟩ ⟨fun H p hp hO => ?_, ?_⟩
  · rintro ⟨⟨A, g⟩, hp, hO⟩
    obtain ⟨A, rfl⟩ : ∃ A' : ℝ → Form M, (fun t => matForm (e.transition e') (A' t)) = A :=
      ⟨_, funext fun t => h.symm.matForm_symm (A t)⟩
    exact ⟨(A, g), (hmem A g).1 hp, (horb A).1 hO⟩
  · rintro ⟨⟨A, g⟩, hp, hO⟩
    exact ⟨(_, g), (hmem A g).2 hp, (horb A).2 hO⟩
  · exact (key p.1 p.2 hp).1 (H (_, p.2) ((hmem p.1 p.2).2 hp) ((horb p.1).2 hO))
  · rintro H ⟨A, g⟩ hp hO
    obtain ⟨A, rfl⟩ : ∃ A' : ℝ → Form M, (fun t => matForm (e.transition e') (A' t)) = A :=
      ⟨_, funext fun t => h.symm.matForm_symm (A t)⟩
    exact (key A g ((hmem A g).1 hp)).2 (H (A, g) ((hmem A g).1 hp) ((horb A).1 hO))

variable (d) in
/-- **Admissible data and their rotation have the same homology in every degree.** -/
theorem exists_gradedHomology_equiv :
    ∃ d' : OrientationData (h.rotatedFamily P) (h.rotatedElement π),
      ∀ j, Nonempty (gradedHomology d' j ≃+ gradedHomology d j) := by
  obtain ⟨d₀⟩ := nonempty_orientationData_of_nondegenerate
    (P := h.rotatedFamily P) (π := h.rotatedElement π)
    fun B hB _ => (h.isAdmissible_rotated π ha).2.1 B hB
  obtain ⟨d', hrep⟩ := h.exists_rotatedData π d fun a => ⟨_, by
    rw [← coe_orientationSubmodule]
    exact (h.isEndFraming_turn (d' := d₀) ⟨mem_criticalSet_rep d a, isIrreducible_rep d a⟩).2.2⟩
  refine ⟨d', ?_⟩
  have := finite_irreducibleCriticalClass_of_isGeneric P π ha.2
  obtain ⟨δ, hδ⟩ := exists_isShift P π fun A hA _ => ha.2.1 A hA
  rcases isEmpty_or_nonempty (IrreducibleCriticalClass P π) with hE | ⟨⟨a₀⟩⟩
  · exact h.nonempty_gradedHomology_equiv_of_orbitSigns π hrep (fun _ => 1) (fun _ => 1)
      fun _ a => hE.elim a
  have hε := h.isSignCocycle_pairSign (d := d) (d' := d') hS hS'
  have hα := mem_criticalSet_rep d a₀
  have hαi := isIrreducible_rep d a₀
  obtain ⟨μ, hμ⟩ := exists_eq_zpow_gaugeDegree e
    (χ := fun g => h.pairSign d d' (d.rep a₀) (gaugeTransform e g (d.rep a₀)))
    fun g hg k hk => hε.character_mul hα hαi hg hk
  obtain ⟨η, θ, hθ⟩ := hε.exists_degreeSigns hα hαi hδ
    (fun g hg L hL => exists_isSpectralFlow_eq_gaugeDegree e P π δ hg hL) d
    (fun a b p hp B hB => isSpectralFlow_neg_one_of_hasIndexOne P π
      ⟨mem_criticalSet_rep d a, isIrreducible_rep d a⟩
      ⟨gaugeTransform_mem_criticalSet P π hp.1 (mem_criticalSet_rep d b),
        isIrreducible_gaugeTransform (isIrreducible_rep d b) hp.1⟩ hp.2.1 hp.2.2 hδ hB) hμ
  exact h.nonempty_gradedHomology_equiv_of_orbitSigns π hrep η θ fun j a hj b O _ σ =>
    h.isOrbitSign_turn_iff ha hS hS' hrep a b (fun p hp => (hθ j a hj b p hp).symm) σ

end IsRotation

/-- **Admissible data go to every rotated frame with the same homology**, where admissible data
have switch theories. -/
theorem exists_rotated_of [ConnectedSpace M]
    (hswitch : ∀ (e : OrientedFrame o) (P : PerturbationFamily e) (π : P.Element),
      IsAdmissible P π → HasSwitchTheory P π)
    (e₁ e₂ : OrientedFrame o) (h : IsRotation e₁ e₂) (P₁ : PerturbationSpace e₁)
    (π₁ : P₁.Element) (d₁ : OrientationData P₁.toPerturbationFamily π₁)
    (ha : IsAdmissible P₁.toPerturbationFamily π₁) :
    ∃ (P₂ : PerturbationSpace e₂) (π₂ : P₂.Element)
      (d₂ : OrientationData P₂.toPerturbationFamily π₂),
      IsAdmissible P₂.toPerturbationFamily π₂ ∧
        ∀ j : ZMod 8, Nonempty (gradedHomology d₂ j ≃+ gradedHomology d₁ j) := by
  have ha' := h.isAdmissible_rotated π₁ ha
  obtain ⟨d₂, hd₂⟩ := h.exists_gradedHomology_equiv d₁ ha (hswitch _ _ _ ha) (hswitch _ _ _ ha')
  exact ⟨h.rotatedSpace P₁, h.rotatedElement π₁, d₂, ha', hd₂⟩

end FarTopology.InstantonClosed

end
