/-
The pieces of the switch squares of interpolating data glue.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.AuxiliaryPair
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFramingSigns
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFramings
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingCurveTerms
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingLocallyFramed
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSwitchModel
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSwitchTheory

/-!
# Glued pieces of interpolating data

Along a path with ends between non-degenerate irreducible critical points the squares of
interpolating data are locally framed and have models in every small weight.  So framings of the
pieces glue and glued keep their relative signs.

## Main results

* `FarTopology.InstantonClosed.isLocallyFramed_of_isEndFraming`: the squares are locally framed.
* `FarTopology.InstantonClosed.exists_isGluedFraming_homotopy`: the pieces glue.
* `FarTopology.InstantonClosed.eventually_relSign_early_homotopy`,
  `FarTopology.InstantonClosed.eventually_relSign_late_homotopy`: the relative signs.
* `FarTopology.InstantonClosed.hasMovingSwitchTheory_of_uniform`: the switch theory from
  uniformity along curves.
-/

open Set Filter Topology InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')
  (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A)
  (hnd' : ∀ A ∈ criticalSet P' π', IsIrreducible e' A → IsNondegenerate P' π' A)
  {α β : Form M} {A : ℝ → Form M} {fα fβ : Border (PairPath M) (PairPath M)}

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- A framing of an end of the second data frames on the sections of the first frame. -/
theorem IsEndFraming.isFraming_base [CompactSpace M] (hβ : IsEndFraming P' π' β fβ) :
    fβ.IsFraming (endOperator P' π' β) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M) := by
  rw [orientationSubmodule_frame_eq e e']
  exact hβ.2.2

include hnd hnd' in
/-- The squares between non-degenerate irreducible ends have models in every small weight. -/
theorem hasSwitchModels_homotopy (hα : IsEndFraming P π α fα) (hβ : IsEndFraming P' π' β fβ)
    (hA : IsEndPath e α β A) :
    HasSwitchModels e (fun t => H.operatorAt t (A t)) (endOperator P π α)
      (endOperator P' π' β) := by
  obtain ⟨g, hg, h⟩ := exists_isSwitchModel_homotopy H hα.1.1 hβ.1.1
    (injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2.1 (hnd α hα.1 hα.2.1))
    (injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2.1 (hnd' β hβ.1 hβ.2.1))
  intro n hn
  filter_upwards [Ioc_mem_nhdsGT hg] with d hd
  obtain ⟨B, Xm, Xp, hm⟩ := h d hd n hn A hA
  exact ⟨_, _, B, Xm, Xp, hm⟩

include hnd' in
/-- The squares between such ends are locally framed. -/
theorem isLocallyFramed_of_isEndFraming (hα : IsEndFraming P π α fα)
    (hβ : IsEndFraming P' π' β fβ) (hA : IsEndPath e α β A) :
    IsLocallyFramed e fun t => H.operatorAt t (A t) :=
  isLocallyFramed_operatorAt H hA hα.1.1 hβ.1.1
    (injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2.1 (hnd' β hβ.1 hβ.2.1))

include hnd hnd' in
/-- **The pieces glue.** -/
theorem exists_isGluedFraming_homotopy (hα : IsEndFraming P π α fα)
    (hβ : IsEndFraming P' π' β fβ) (hA : IsEndPath e α β A) (b c : Border (PairPath M) (PairPath M))
    (hb : IsPathFraming e (fun t => H.operatorAt t (A t)) b)
    (hc : IsPathComplexFraming e (fun t => H.operatorAt t (A t)) c) :
    ∃ R, IsGluedFraming e (fun t => H.operatorAt t (A t)) b fα (switchEarly R) ∧
      IsGluedFraming e (fun t => H.operatorAt t (A t)) c fβ (switchLate R) :=
  exists_isGluedFraming_of_models (isLocallyFramed_of_isEndFraming H hnd' hα hβ hA)
    (hasSwitchModels_homotopy H hnd hnd' hα hβ hA) hα.2.2 hβ.isFraming_base hb hc

include hnd hnd' in
/-- **Glued early, framings keep their relative signs.** -/
theorem eventually_relSign_early_homotopy (hα : IsEndFraming P π α fα)
    (hβ : IsEndFraming P' π' β fβ) (hA : IsEndPath e α β A)
    (b b' : Border (PairPath M) (PairPath M))
    (hb : IsPathFraming e (fun t => H.operatorAt t (A t)) b)
    (hb' : IsPathFraming e (fun t => H.operatorAt t (A t)) b') :
    ∀ᶠ T : ℝ in atTop,
      relSign (switchOperator (fun t => H.operatorAt t (A t)) (T, -T))
          (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
          (gluedBorder b' fα (T, -T)) (gluedBorder b fα (T, -T)) =
        relSign (pathOperator (fun t => H.operatorAt t (A t)) fun _ => 0)
          (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
          b' b :=
  eventually_relSign_early_of_models (isLocallyFramed_of_isEndFraming H hnd' hα hβ hA)
    (hasSwitchModels_homotopy H hnd hnd' hα hβ hA) hα.2.2 hb hb'

include hnd hnd' in
/-- **Glued late, complex framings have relative sign one.** -/
theorem eventually_relSign_late_homotopy (hα : IsEndFraming P π α fα)
    (hβ : IsEndFraming P' π' β fβ) (hA : IsEndPath e α β A)
    (c c' : Border (PairPath M) (PairPath M))
    (hc : IsPathComplexFraming e (fun t => H.operatorAt t (A t)) c)
    (hc' : IsPathComplexFraming e (fun t => H.operatorAt t (A t)) c') :
    ∀ᶠ T : ℝ in atTop, relSign (switchOperator (fun t => H.operatorAt t (A t)) (-T, T))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
      (gluedBorder c fβ (-T, T)) (gluedBorder c' fβ (-T, T)) = 1 :=
  eventually_relSign_late_of_models (isLocallyFramed_of_isEndFraming H hnd' hα hβ hA)
    (hasSwitchModels_homotopy H hnd hnd' hα hβ hA) hβ.isFraming_base hc hc'

include hnd hnd' in
/-- **The switch theory of interpolating data** holds where the glued pieces are uniform along
curves of paths. -/
theorem hasMovingSwitchTheory_of_uniform
    (huniform : ∀ α β B fα fβ, IsEndFraming P π α fα → IsEndFraming P' π' β fβ →
      IsEndCurve e α β B → ∀ σ ∈ Icc (0 : ℝ) 1, ∀ b c,
      IsPathFraming e (fun t => H.operatorAt t (B σ t)) b →
      IsPathComplexFraming e (fun t => H.operatorAt t (B σ t)) c →
      ∃ R, ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ,
        IsPathFraming e (fun t => H.operatorAt t (B τ t)) b ∧
          IsPathComplexFraming e (fun t => H.operatorAt t (B τ t)) c ∧
          IsGluedFraming e (fun t => H.operatorAt t (B τ t)) b fα (switchEarly R) ∧
          IsGluedFraming e (fun t => H.operatorAt t (B τ t)) c fβ (switchLate R)) :
    HasMovingSwitchTheory P π P' π' fun _ : Unit => H.operatorAt :=
  hasMovingSwitchTheory_of_glued H hnd hnd'
    (fun _ _ _ _ _ hα hβ hA => isLocallyFramed_of_isEndFraming H hnd' hα hβ hA)
    (fun _ _ _ _ _ hα hβ hA => exists_isGluedFraming_homotopy H hnd hnd' hα hβ hA)
    (fun _ _ _ _ _ hα hβ hA => eventually_relSign_early_homotopy H hnd hnd' hα hβ hA)
    (fun _ _ _ _ _ hα hβ hA => eventually_relSign_late_homotopy H hnd hnd' hα hβ hA)
    (fun _ β _ _ _ hα hβ hB _ hσ p _ hg => exists_isContinuousFraming_curve H hB hα.1.1 hβ.1.1
      (injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2.1 (hnd' β hβ.1 hβ.2.1)) hσ p hg)
    huniform

end FarTopology.InstantonClosed

end
