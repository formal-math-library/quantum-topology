/-
The spliced switch theories of composites, and good coefficients along families of frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.FixedFrameSwitch
import Canon.InstantonFloer.Closed.Proofs.Gluing.PathSplicedTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidFinite
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedCompositeModels
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedSigns
import Canon.InstantonFloer.Closed.Proofs.Grading.FrameOpen

/-!
# The splices of the composite and the good coefficients

Spliced models glue, so long composites of data and reversed data are spliced from the two, and a
trajectory can be spliced after them.  With that the rigid solutions of good coefficients are
finite in number, and good coefficients stay good with the same count along families of frames.

## Main results

* `FarTopology.InstantonClosed.glued_of_splicedModels`: spliced models glue.
* `FarTopology.InstantonClosed.hasSplicedSwitchTheory_composite`: the composite of the two data.
* `FarTopology.InstantonClosed.finite_rigidSolutions_of_isAdmissible`: finiteness.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- **Spliced models glue**: the two pieces are glued pieces and the glued borders are framings. -/
theorem glued_of_splicedModels (a₁ a₂ : ℝ → ℝ) (L₁ L₂ : ℝ → Pair M → Pair M)
    (L : ℝ → ℝ → Pair M → Pair M) (Dm Dp Dq : PairPath M → PairPath M)
    (fα fβ fγ x₁ x₂ c₁ c₂ : Border (PairPath M) (PairPath M))
    (hL : ∀ᶠ T in atTop, IsLocallyFramed e (L T))
    (hmx : ∀ᶠ T in atTop, HasSwitchModels e (L T) Dm Dq)
    (hm : HasSplicedModels e atTop a₁ a₂ L₁ L₂ L Dm Dp Dq)
    (hα : fα.IsFraming Dm (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hβ : fβ.IsFraming Dp (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hγ : fγ.IsFraming Dq (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hx₁ : IsPathFraming e L₁ x₁) (hx₂ : IsPathFraming e L₂ x₂)
    (hc₁ : IsPathComplexFraming e L₁ c₁) (hc₂ : IsPathComplexFraming e L₂ c₂) :
    IsGluedPiece e atTop L₁ L a₁ (fun T => x₂.transport (shift (a₂ T)) (shift (-(a₂ T)))) ∧
      IsGluedPiece e atTop L₂ L a₂ (fun T => c₁.transport (shift (a₁ T)) (shift (-(a₁ T)))) ∧
      ∃ R, ∀ᶠ T in atTop,
        IsPathFraming e (L T) (gluedBorder x₂ x₁ (a₂ T, a₁ T)) ∧
          IsPathComplexFraming e (L T) (gluedBorder c₁ c₂ (a₁ T, a₂ T)) ∧
          IsGluedFraming e (L T) (gluedBorder x₂ x₁ (a₂ T, a₁ T)) fα (switchEarly (R - a₁ T)) ∧
          IsGluedFraming e (L T) (gluedBorder x₂ c₁ (a₂ T, a₁ T)) fβ
            (switchLate (a₁ T + R) ∩ switchEarly (R - a₂ T)) ∧
          IsGluedFraming e (L T) (gluedBorder c₁ c₂ (a₁ T, a₂ T)) fγ (switchLate (R + a₂ T)) :=
  ⟨isGluedPiece_of_models_left hmx hm hx₂, isGluedPiece_of_models_right hmx hm hc₁,
    exists_spliced_of_models hL hmx hm hα hβ hγ hx₁ hx₂ hc₁ hc₂⟩

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element}

/-- **The composite of data and reversed data is spliced from the two.** -/
theorem hasSplicedSwitchTheory_composite (H : Homotopy P π P' π') (K : Homotopy P' π' P π)
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A)
    (hnd' : ∀ A ∈ criticalSet P' π', IsIrreducible e' A → IsNondegenerate P' π' A) :
    HasSplicedSwitchTheory P π P' π' P π H.operatorAt K.operatorAt
      (fun T => pathOperatorAt e (compositeFrame H K T) (concatGradient H K T)) 0 := by
  refine hasSplicedSwitchTheory_of_glued (fun α γ fα fγ hα hγ =>
    (eventually_hasMovingSwitchTheory_composite H K hnd).mono
      fun T hT A hA => hT.switchable () α γ A fα fγ hα hγ hA) ?_
  intro α β γ A B fα fβ fγ hα hβ hγ hA hB x₁ x₂ c₁ c₂ hx₁ hx₂ hc₁ hc₂
  have hinjα := injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2.1 (hnd α hα.1 hα.2.1)
  have hinjβ := injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2.1 (hnd' β hβ.1 hβ.2.1)
  have hinjγ := injective_hessianEnd_of_isNondegenerate hγ.1.1 hγ.2.1 (hnd γ hγ.1 hγ.2.1)
  have hend : ∀ T, IsEndPath e α γ fun t => preglue β A B T (t + 0 * T) := fun T =>
    (isEndPath_preglue hα.1.1 hγ.1.1 hβ.1.1 hA.1 hA.2.1 hB.1 hB.2.1 hA.2.2.1 hB.2.2.2
      T).comp_add_time hα.1.1 hγ.1.1 (0 * T)
  have hfβ := hβ.2.2
  rw [orientationSubmodule_frame_eq e' e] at hfβ
  refine glued_of_splicedModels _ _ _ _ _ _ _ _ fα fβ fγ x₁ x₂ c₁ c₂ ?_ ?_
    (exists_splicedModels_composite H K hA hB hα.1.1 hβ.1.1 hγ.1.1 hinjα hinjβ hinjγ)
    hα.2.2 hfβ hγ.2.2 hx₁ hx₂ hc₁ hc₂
  · exact (eventually_hasMovingSwitchTheory_composite H K hnd).mono
      fun T hT => (hT.switchable () α γ _ fα fγ hα hγ (hend T)).framed
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT n hn
    obtain ⟨g, hg, hmod⟩ := exists_isSwitchModel_composite H K hα.1.1 hγ.1.1 hinjα hinjγ
    exact eventually_small_weight hg fun d hd =>
      ⟨compositeFrame H K T, T + 2, hmod d hd n hn T hT _ (hend T)⟩

/-- **A trajectory after a long composite.** -/
theorem eventually_hasSplicedSwitchTheory_composite_tail (H : Homotopy P π P' π')
    (K : Homotopy P' π' P π)
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A) :
    ∀ᶠ T in atTop, HasSplicedSwitchTheory P π P π P π
      (pathOperatorAt e (compositeFrame H K T) (concatGradient H K T)) (fun _ => hessian P π)
      (fun _ => pathOperatorAt e (compositeFrame H K T) (concatGradient H K T)) (-1) :=
  eventually_hasSplicedSwitchTheory_composite hnd glued_of_splicedModels H K
    (eventually_hasMovingSwitchTheory_composite H K hnd)

variable {f : Form M → ℝ} {δ : ℝ}

/-- **The rigid solutions of good coefficients are finite in number**, for admissible data. -/
theorem finite_rigidSolutions_of_isAdmissible
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
    (hδ : IsShift P π δ)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    {R : ℝ} (hR : 0 ≤ R) {F : ℝ → OrientedFrame o} (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, R ≤ |t| → F t = e) {ρ : ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
    (hρ0 : ∀ t, R ≤ |t| → ρ t = 0) {d : OrientationData P π}
    (hgood : IsGoodPath P π f F fun t => P.gradient (π + ρ t))
    (a b : IrreducibleCriticalClass P π) :
    (rigidSolutions F (fun t => P.gradient (π + ρ t)) d a b).Finite :=
  finite_rigidSolutions hF hR hFe hρ hρ0 hM hπ hδ hinv hadd
    (one_le_value_of_isAdmissible hπ hδ hadd) hgood

end FarTopology.InstantonClosed

end
