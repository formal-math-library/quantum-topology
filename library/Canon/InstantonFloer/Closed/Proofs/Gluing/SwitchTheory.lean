/-
The switch theory of admissible data from its gluing.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.AuxiliaryPair
import Canon.InstantonFloer.Closed.Proofs.Gluing.SwitchPieces
import Canon.InstantonFloer.Closed.Proofs.Gluing.SwitchStable
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SwitchTheory

/-!
# The switch theory of admissible data

Between non-degenerate irreducible points every path with ends has a framed switch square and
framings of its pieces, and framings stay framings along segments.  So the switch theory holds
where the pieces glue, keep their relative signs, glue uniformly along segments and glue along
spliced paths.

## Main results

* `FarTopology.InstantonClosed.hasSwitchTheory_of_glued`: the switch theory.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (P : PerturbationFamily e) (π : P.Element)

/-- **The switch theory from gluing**, for non-degenerate irreducible critical points. -/
theorem hasSwitchTheory_of_glued
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A)
    (hglue : ∀ α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ →
      IsEndPath e α β A → ∀ b c, IsPathFraming e (fun t => hessian P π (A t)) b →
      IsPathComplexFraming e (fun t => hessian P π (A t)) c →
      ∃ R, IsGluedFraming e (fun t => hessian P π (A t)) b fα (switchEarly R) ∧
        IsGluedFraming e (fun t => hessian P π (A t)) c fβ (switchLate R))
    (hearly : ∀ α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ →
      IsEndPath e α β A → ∀ b b', IsPathFraming e (fun t => hessian P π (A t)) b →
      IsPathFraming e (fun t => hessian P π (A t)) b' → ∀ᶠ T : ℝ in atTop,
        relSign (switchOperator (fun t => hessian P π (A t)) (T, -T))
            (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
            (gluedBorder b' fα (T, -T)) (gluedBorder b fα (T, -T)) =
          relSign (pathOperator (fun t => hessian P π (A t)) fun _ => 0)
            (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
            b' b)
    (hlate : ∀ α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ →
      IsEndPath e α β A → ∀ c c', IsPathComplexFraming e (fun t => hessian P π (A t)) c →
      IsPathComplexFraming e (fun t => hessian P π (A t)) c' → ∀ᶠ T : ℝ in atTop,
        relSign (switchOperator (fun t => hessian P π (A t)) (-T, T))
          (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
          (gluedBorder c fβ (-T, T)) (gluedBorder c' fβ (-T, T)) = 1)
    (huniform : ∀ α β A B fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ →
      IsEndPath e α β A → IsEndPath e α β B → ∀ σ ∈ Icc (0 : ℝ) 1, ∀ b c,
      IsPathFraming e (fun t => hessian P π ((1 - σ) • A t + σ • B t)) b →
      IsPathComplexFraming e (fun t => hessian P π ((1 - σ) • A t + σ • B t)) c →
      ∃ R, ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ,
        IsPathFraming e (fun t => hessian P π ((1 - τ) • A t + τ • B t)) b ∧
          IsPathComplexFraming e (fun t => hessian P π ((1 - τ) • A t + τ • B t)) c ∧
          IsGluedFraming e (fun t => hessian P π ((1 - τ) • A t + τ • B t)) b fα (switchEarly R) ∧
          IsGluedFraming e (fun t => hessian P π ((1 - τ) • A t + τ • B t)) c fβ (switchLate R))
    (hspliced : ∀ α β γ A B fα fβ fγ, IsEndFraming P π α fα → IsEndFraming P π β fβ →
      IsEndFraming P π γ fγ → IsEndPath e α β A → IsEndPath e β γ B → ∀ x₁ x₂ c₁ c₂,
      IsPathFraming e (fun t => hessian P π (A t)) x₁ →
      IsPathFraming e (fun t => hessian P π (B t)) x₂ →
      IsPathComplexFraming e (fun t => hessian P π (A t)) c₁ →
      IsPathComplexFraming e (fun t => hessian P π (B t)) c₂ →
      IsGluedPiece e atTop (fun t => hessian P π (A t))
          (fun T t => hessian P π (preglue β A B T t)) (fun T : ℝ => -T)
          (fun T => x₂.transport (shift T) (shift (-T))) ∧
        IsGluedPiece e atTop (fun t => hessian P π (B t))
          (fun T t => hessian P π (preglue β A B T t)) id
          (fun T : ℝ => c₁.transport (shift (-T)) (shift (- -T))) ∧
        ∃ R, ∀ᶠ T in (atTop : Filter ℝ),
          IsPathFraming e (fun t => hessian P π (preglue β A B T t)) (gluedBorder x₂ x₁ (T, -T)) ∧
          IsPathComplexFraming e (fun t => hessian P π (preglue β A B T t))
            (gluedBorder c₁ c₂ (-T, T)) ∧
          IsGluedFraming e (fun t => hessian P π (preglue β A B T t))
            (gluedBorder x₂ x₁ (T, -T)) fα (switchEarly (R - -T)) ∧
          IsGluedFraming e (fun t => hessian P π (preglue β A B T t))
            (gluedBorder x₂ c₁ (T, -T)) fβ (switchLate (-T + R) ∩ switchEarly (R - T)) ∧
          IsGluedFraming e (fun t => hessian P π (preglue β A B T t))
            (gluedBorder c₁ c₂ (-T, T)) fγ (switchLate (R + T))) :
    HasSwitchTheory P π := by
  have hsw : ∀ α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ →
      IsEndPath e α β A → IsSwitchable e (fun t => hessian P π (A t)) fα fβ :=
    fun α β A fα fβ hα hβ hA =>
      have hinjα := injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2.1 (hnd α hα.1 hα.2.1)
      have hinjβ := injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2.1 (hnd β hβ.1 hβ.2.1)
      { linear := isLinearMap_pathOperator hA.1 _ orientationSubmodule_le_smoothPaths
        framed := isLocallyFramed_of_isEndPath hA hα.1.1 hβ.1.1 hinjβ
        exists_framing := exists_isPathFraming hA hinjα hinjβ
        exists_complex := exists_isPathComplexFraming hA hα.1.1 hβ.1.1
        exists_glued := hglue α β A fα fβ hα hβ hA
        relSign_early := hearly α β A fα fβ hα hβ hA
        relSign_late := hlate α β A fα fβ hα hβ hA }
  refine ⟨hsw, fun α β A B fα fβ hα hβ hA hB => ?_, fun α β γ A B fα fβ fγ hα hβ hγ hA hB => ?_⟩
  · refine ⟨fun σ _ => hsw α β _ fα fβ hα hβ (hA.segment hB hα.1.1 hβ.1.1 σ),
      fun σ _ p g hg => ?_, huniform α β A B fα fβ hα hβ hA hB⟩
    exact exists_isContinuousFraming_segment hA hB hα.1.1 hβ.1.1
      (injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2.1 (hnd β hβ.1 hβ.2.1)) σ p hg
  · exact ⟨tendsto_id.atTop_add_atTop tendsto_id |>.congr fun T => by simp,
      Eventually.of_forall fun T => hsw α γ _ fα fγ hα hγ
        (isEndPath_preglue hα.1.1 hγ.1.1 hβ.1.1 hA.1 hA.2.1 hB.1 hB.2.1 hA.2.2.1 hB.2.2.2 T),
      hspliced α β γ A B fα fβ fγ hα hβ hγ hA hB⟩

end FarTopology.InstantonClosed

end
