/-
The switch theory of a path of frames and gradients, with a parameter, from its gluing.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.GradientTermPath
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SolutionPair
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingPieces
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MovingSwitchTheory

/-!
# The switch theory of contractions

Let the frames of each parameter rest at the first outside an interval and let the gradients be
those of two perturbations, there `π` and zero, as along a contraction.  Along every path with
ends the operators then have the pieces of a switch square, so they have a switch theory where
the squares are framed and the pieces glue, uniformly along curves of parameters and paths.

## Main results

* `FarTopology.InstantonClosed.exists_movingTerm_pathOperatorAt`: the moving equation of a path.
* `FarTopology.InstantonClosed.hasMovingSwitchTheory_path_of_glued`: the switch theory.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module UniformSpace InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)
open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}

/-- **The operators of a path of frames and gradients along a path with ends are a moving
equation** with a term that tends exponentially to those of the ends. -/
theorem exists_movingTerm_pathOperatorAt {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}
    {η : ℝ → P.Element} {η' : ℝ → P'.Element}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {a : ℝ} (ha : 0 ≤ a)
    (hFe : ∀ t, a ≤ |t| → F t = e) (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η')
    (hπ : ∀ t, a < |t| → η t = π) (hπ' : ∀ t, a < |t| → η' t = 0)
    (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
      (P'.gradient (η' t) (matForm (e.transition e') B)))
    {α β : Form M} {A : ℝ → Form M} (h : IsEndPath e α β A) (hα : IsConnection α)
    (hβ : IsConnection β) :
    ∃ (K : ℝ → End ℝ (PairFields e))
      (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) (C κ : ℝ), 0 < κ ∧
      IsMovingOperator e F K (pathOperator (fun t => pathOperatorAt e F G t (A t)) fun _ => 0) ∧
      IsZeroOrderPath isConnection_trivial K B ∧
      (∀ t, t ≤ 0 → ‖B t - movedTerm e e isConnection_trivial (endTerm P π hα)‖ ≤
        C * Real.exp (κ * t)) ∧
      ∀ t, 0 ≤ t → ‖B t - movedTerm e e isConnection_trivial (endTerm P π hβ)‖ ≤
        C * Real.exp (-κ * t) := by
  obtain ⟨B, C, κ, hκ, hB, hm, hp, -, -⟩ := exists_movingPath_of_ends P P' F hF η η' ha hFe hη
    hη' hπ hπ' hα hβ h.1 h.2.1 h.2.2.1 h.2.2.2
  refine ⟨_, B, C, κ, hκ, ?_, hB, ?_, ?_⟩
  · rw [pathOperator_pathOperatorAt_zero]
    exact isMovingOperator_pathLinearization P P' F hF η η' hG h.1
  · rwa [movedTerm_self (endTerm_coe hα)]
  · rwa [movedTerm_self (endTerm_coe hβ)]

/-- **The switch theory of frames and gradients with a parameter, from gluing**, between
non-degenerate irreducible critical points of the data at rest. -/
theorem hasMovingSwitchTheory_path_of_glued {F : ℝ → ℝ → OrientedFrame o}
    {G : ℝ → ℝ → Form M → Form M} {η : ℝ → ℝ → P.Element} {η' : ℝ → ℝ → P'.Element} {a : ℝ}
    (ha : 0 ≤ a) (hF : ∀ r a b, IsSmoothFamily fun t x => e.transition (F r t) x a b)
    (hFe : ∀ r t, a ≤ |t| → F r t = e) (hη : ∀ r j, IsBddSmooth j (η r))
    (hη' : ∀ r j, IsBddSmooth j (η' r)) (hπ : ∀ r t, a < |t| → η r t = π)
    (hπ' : ∀ r t, a < |t| → η' r t = 0)
    (hG : ∀ r t B, IsConnection B → G r t B = P.gradient (η r t) B +
      matForm (cofactorField e' e) (P'.gradient (η' r t) (matForm (e.transition e') B)))
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A)
    (hframed : ∀ r α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ →
      IsEndPath e α β A → IsLocallyFramed e fun t => pathOperatorAt e (F r) (G r) t (A t))
    (hglue : ∀ r α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ →
      IsEndPath e α β A → ∀ b c,
      IsPathFraming e (fun t => pathOperatorAt e (F r) (G r) t (A t)) b →
      IsPathComplexFraming e (fun t => pathOperatorAt e (F r) (G r) t (A t)) c →
      ∃ R, IsGluedFraming e (fun t => pathOperatorAt e (F r) (G r) t (A t)) b fα (switchEarly R) ∧
        IsGluedFraming e (fun t => pathOperatorAt e (F r) (G r) t (A t)) c fβ (switchLate R))
    (hearly : ∀ r α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ →
      IsEndPath e α β A → ∀ b b',
      IsPathFraming e (fun t => pathOperatorAt e (F r) (G r) t (A t)) b →
      IsPathFraming e (fun t => pathOperatorAt e (F r) (G r) t (A t)) b' → ∀ᶠ T : ℝ in atTop,
        relSign (switchOperator (fun t => pathOperatorAt e (F r) (G r) t (A t)) (T, -T))
            (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
            (gluedBorder b' fα (T, -T)) (gluedBorder b fα (T, -T)) =
          relSign (pathOperator (fun t => pathOperatorAt e (F r) (G r) t (A t)) fun _ => 0)
            (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
            b' b)
    (hlate : ∀ r α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ →
      IsEndPath e α β A → ∀ c c',
      IsPathComplexFraming e (fun t => pathOperatorAt e (F r) (G r) t (A t)) c →
      IsPathComplexFraming e (fun t => pathOperatorAt e (F r) (G r) t (A t)) c' →
      ∀ᶠ T : ℝ in atTop,
        relSign (switchOperator (fun t => pathOperatorAt e (F r) (G r) t (A t)) (-T, T))
          (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
          (gluedBorder c fβ (-T, T)) (gluedBorder c' fβ (-T, T)) = 1)
    (hstable : ∀ r α β B fα fβ, ContinuousOn r (Icc (0 : ℝ) 1) → IsEndFraming P π α fα →
      IsEndFraming P π β fβ → IsEndCurve e α β B → ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p g,
      g.IsFraming (switchOperator (fun t => pathOperatorAt e (F (r σ)) (G (r σ)) t (B σ t)) p)
        (orientationSubmodule e) (orientationSubmodule e) (evalForms M) →
      ∃ V ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (σ, p), IsContinuousFraming
        (fun z : ℝ × ℝ × ℝ => switchOperator
          (fun t => pathOperatorAt e (F (r z.1)) (G (r z.1)) t (B z.1 t)) z.2)
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g)
    (huniform : ∀ r α β B fα fβ, ContinuousOn r (Icc (0 : ℝ) 1) → IsEndFraming P π α fα →
      IsEndFraming P π β fβ → IsEndCurve e α β B → ∀ σ ∈ Icc (0 : ℝ) 1, ∀ b c,
      IsPathFraming e (fun t => pathOperatorAt e (F (r σ)) (G (r σ)) t (B σ t)) b →
      IsPathComplexFraming e (fun t => pathOperatorAt e (F (r σ)) (G (r σ)) t (B σ t)) c →
      ∃ R, ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ,
        IsPathFraming e (fun t => pathOperatorAt e (F (r τ)) (G (r τ)) t (B τ t)) b ∧
          IsPathComplexFraming e (fun t => pathOperatorAt e (F (r τ)) (G (r τ)) t (B τ t)) c ∧
          IsGluedFraming e (fun t => pathOperatorAt e (F (r τ)) (G (r τ)) t (B τ t)) b fα
            (switchEarly R) ∧
          IsGluedFraming e (fun t => pathOperatorAt e (F (r τ)) (G (r τ)) t (B τ t)) c fβ
            (switchLate R)) :
    HasMovingSwitchTheory P π P π fun r : ℝ => pathOperatorAt e (F r) (G r) := by
  have hsw : ∀ r α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ →
      IsEndPath e α β A →
      IsSwitchable e (fun t => pathOperatorAt e (F r) (G r) t (A t)) fα fβ := by
    intro r α β A fα fβ hα hβ hA
    obtain ⟨K, B, C, κ, hκ, h₀, hK, hm, hp⟩ := exists_movingTerm_pathOperatorAt (hF r) ha (hFe r)
      (hη r) (hη' r) (hπ r) (hπ' r) (hG r) hA hα.1.1 hβ.1.1
    have hl : ∀ t, t ≤ -a → F r t = e := fun t ht => hFe r t (by
      rw [abs_of_nonpos (ht.trans (neg_nonpos.2 ha))]; linarith)
    have hr : ∀ t, a ≤ t → F r t = e := fun t ht => hFe r t (ht.trans (le_abs_self t))
    exact
      { linear := h₀.isLinearMap orientationSubmodule_le_smoothPaths
        framed := hframed r α β A fα fβ hα hβ hA
        exists_framing := exists_isPathFraming_of_moving (hF r) hl hr hα.1.1 hβ.1.1 h₀ hK hκ hm hp
          (injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2.1 (hnd α hα.1 hα.2.1))
          (injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2.1 (hnd β hβ.1 hβ.2.1))
        exists_complex := exists_isPathComplexFraming_of_moving (hF r) hl hr hα.1.1 hβ.1.1 h₀ hK
          hκ hm hp
        exists_glued := hglue r α β A fα fβ hα hβ hA
        relSign_early := hearly r α β A fα fβ hα hβ hA
        relSign_late := hlate r α β A fα fβ hα hβ hA }
  exact ⟨hsw, fun r α β B fα fβ hc hα hβ hB =>
    ⟨fun σ hσ => hsw (r σ) α β _ fα fβ hα hβ (hB.1 σ hσ), hstable r α β B fα fβ hc hα hβ hB,
      huniform r α β B fα fβ hc hα hβ hB⟩⟩

end FarTopology.InstantonClosed

end
