/-
The switch theory of moving data from its gluing.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTerm
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SolutionPair
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedPaths
import Canon.InstantonFloer.Closed.Proofs.Gluing.SwitchPieces
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MovingSwitchTheory

/-!
# The switch theory of moving data

Along every path with ends of interpolating data between non-degenerate irreducible critical
points the linearised operator has a framing of even level and the complex linear operator a
complex framing.  So the switch theory of the data holds where the squares are framed, the
pieces glue and keep their relative signs, and both hold uniformly along curves of paths.  Spliced
paths are glued where the pieces glue along them.

## Main results

* `FarTopology.InstantonClosed.exists_isPathFraming_homotopy`,
  `FarTopology.InstantonClosed.exists_isPathComplexFraming_homotopy`: the pieces.
* `FarTopology.InstantonClosed.hasMovingSwitchTheory_of_glued`: the switch theory.
* `FarTopology.InstantonClosed.hasSplicedSwitchTheory_of_glued`: spliced paths.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module UniformSpace InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' e'' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') {α β : Form M} {A : ℝ → Form M}

/-- **Paths with ends have framings of even level** of the linearised operator of interpolating
data, where the Hessians at the ends are injective. -/
theorem exists_isPathFraming_homotopy (h : IsEndPath e α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P' π' hβ)) :
    ∃ b, IsPathFraming e (fun t => H.operatorAt t (A t)) b := by
  obtain ⟨B, C, κ, hκ, hB, hm, hp, -, -⟩ :=
    exists_homotopyPath_of_ends H α β h.1 h.2.1 h.2.2.1 h.2.2.2 hα hβ
  have hl : ∀ t, t ≤ -(1 : ℝ) → H.frame t = H.frame (-1) := fun t ht => by
    rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)]
  have hr : ∀ t, (1 : ℝ) ≤ t → H.frame t = H.frame 1 := fun t ht => by
    rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  obtain ⟨μp, hμp, hgp⟩ := exists_isEndGap_hessian isConnection_trivial hβ hinjβ
    (endTerm_coe hβ)
  obtain ⟨μm, hμm, hgm⟩ := exists_isEndGap_hessian isConnection_trivial hα hinjα
    (endTerm_coe hα)
  have hgm' := isEndGap_movingHessian e e isConnection_trivial
    (H.frame_left (-1) (by norm_num)) hgm
  rw [movedTerm_self (endTerm_coe hα)] at hgm'
  have hgp' := isEndGap_movingHessian e e' isConnection_trivial (H.frame_right 1 le_rfl) hgp
  obtain ⟨hmaps, hker, hcok⟩ :=
    (isMovingOperator_linearizedOperator H h.1).exists_finite_orientation H.smooth_frame hl hr hB
      hκ hp hm (hgp'.beside (half_pos hμp) (by linarith))
      (hgm'.beside (half_pos hμm) (by linarith))
  obtain ⟨b, he, hb⟩ := exists_even_isFraming (U0 := orientationSubmodule e)
    (T0 := orientationSubmodule e) (Q0 := evalForms M)
    (⟨(0, Classical.arbitrary M), 0, funext fun u => by simp⟩)
    (Cylinder.exists_isFraming
      (isLinearMap_homotopyOperator H h.1 orientationSubmodule_le_smoothPaths) hmaps hker hcok
      (fun q hq => isLinearMap_evalForms _ hq) fun u _ hq => eq_zero_of_evalForms hq)
  exact ⟨b, he, by rw [pathOperator_operatorAt_zero]; exact hb⟩

/-- **Paths with ends have complex framings** of the complex linear operator of interpolating
data. -/
theorem exists_isPathComplexFraming_homotopy (h : IsEndPath e α β A) (hα : IsConnection α)
    (hβ : IsConnection β) : ∃ c, IsPathComplexFraming e (fun t => H.operatorAt t (A t)) c := by
  obtain ⟨B, C, κ, hκ, hB, hm, hp, -, -⟩ :=
    exists_homotopyPath_of_ends H α β h.1 h.2.1 h.2.2.1 h.2.2.2 hα hβ
  obtain ⟨c, hc⟩ := exists_isComplexFraming_homotopy H h.1 hα hβ hB (endTerm_coe hα)
    (endTerm_coe hβ) hκ hm hp
  exact ⟨c, by rw [IsPathComplexFraming, coe_orientationSubmodule]; exact hc⟩

/-- **The switch theory of interpolating data from gluing**, between non-degenerate irreducible
critical points. -/
theorem hasMovingSwitchTheory_of_glued
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A)
    (hnd' : ∀ A ∈ criticalSet P' π', IsIrreducible e' A → IsNondegenerate P' π' A)
    (hframed : ∀ α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P' π' β fβ →
      IsEndPath e α β A → IsLocallyFramed e fun t => H.operatorAt t (A t))
    (hglue : ∀ α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P' π' β fβ →
      IsEndPath e α β A → ∀ b c, IsPathFraming e (fun t => H.operatorAt t (A t)) b →
      IsPathComplexFraming e (fun t => H.operatorAt t (A t)) c →
      ∃ R, IsGluedFraming e (fun t => H.operatorAt t (A t)) b fα (switchEarly R) ∧
        IsGluedFraming e (fun t => H.operatorAt t (A t)) c fβ (switchLate R))
    (hearly : ∀ α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P' π' β fβ →
      IsEndPath e α β A → ∀ b b', IsPathFraming e (fun t => H.operatorAt t (A t)) b →
      IsPathFraming e (fun t => H.operatorAt t (A t)) b' → ∀ᶠ T : ℝ in atTop,
        relSign (switchOperator (fun t => H.operatorAt t (A t)) (T, -T))
            (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
            (gluedBorder b' fα (T, -T)) (gluedBorder b fα (T, -T)) =
          relSign (pathOperator (fun t => H.operatorAt t (A t)) fun _ => 0)
            (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
            b' b)
    (hlate : ∀ α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P' π' β fβ →
      IsEndPath e α β A → ∀ c c', IsPathComplexFraming e (fun t => H.operatorAt t (A t)) c →
      IsPathComplexFraming e (fun t => H.operatorAt t (A t)) c' → ∀ᶠ T : ℝ in atTop,
        relSign (switchOperator (fun t => H.operatorAt t (A t)) (-T, T))
          (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
          (gluedBorder c fβ (-T, T)) (gluedBorder c' fβ (-T, T)) = 1)
    (hstable : ∀ α β B fα fβ, IsEndFraming P π α fα → IsEndFraming P' π' β fβ →
      IsEndCurve e α β B → ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p g,
      g.IsFraming (switchOperator (fun t => H.operatorAt t (B σ t)) p) (orientationSubmodule e)
        (orientationSubmodule e) (evalForms M) →
      ∃ V ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (σ, p), IsContinuousFraming
        (fun z : ℝ × ℝ × ℝ => switchOperator (fun t => H.operatorAt t (B z.1 t)) z.2)
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g)
    (huniform : ∀ α β B fα fβ, IsEndFraming P π α fα → IsEndFraming P' π' β fβ →
      IsEndCurve e α β B → ∀ σ ∈ Icc (0 : ℝ) 1, ∀ b c,
      IsPathFraming e (fun t => H.operatorAt t (B σ t)) b →
      IsPathComplexFraming e (fun t => H.operatorAt t (B σ t)) c →
      ∃ R, ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ,
        IsPathFraming e (fun t => H.operatorAt t (B τ t)) b ∧
          IsPathComplexFraming e (fun t => H.operatorAt t (B τ t)) c ∧
          IsGluedFraming e (fun t => H.operatorAt t (B τ t)) b fα (switchEarly R) ∧
          IsGluedFraming e (fun t => H.operatorAt t (B τ t)) c fβ (switchLate R)) :
    HasMovingSwitchTheory P π P' π' fun _ : Unit => H.operatorAt := by
  have hsw : ∀ α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P' π' β fβ →
      IsEndPath e α β A → IsSwitchable e (fun t => H.operatorAt t (A t)) fα fβ :=
    fun α β A fα fβ hα hβ hA =>
      { linear := by
          simpa only [pathOperator_operatorAt_zero] using
            isLinearMap_homotopyOperator H hA.1 orientationSubmodule_le_smoothPaths
        framed := hframed α β A fα fβ hα hβ hA
        exists_framing := exists_isPathFraming_homotopy H hA hα.1.1 hβ.1.1
          (injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2.1 (hnd α hα.1 hα.2.1))
          (injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2.1 (hnd' β hβ.1 hβ.2.1))
        exists_complex := exists_isPathComplexFraming_homotopy H hA hα.1.1 hβ.1.1
        exists_glued := hglue α β A fα fβ hα hβ hA
        relSign_early := hearly α β A fα fβ hα hβ hA
        relSign_late := hlate α β A fα fβ hα hβ hA }
  exact ⟨fun _ => hsw, fun _ α β B fα fβ _ hα hβ hB =>
    ⟨fun σ hσ => hsw α β _ fα fβ hα hβ (hB.1 σ hσ), hstable α β B fα fβ hα hβ hB,
      huniform α β B fα fβ hα hβ hB⟩⟩

omit [T2Space M] [ConnectedSpace M] in
/-- **Spliced paths are glued** where their squares are switchable and the pieces glue along
them. -/
theorem hasSplicedSwitchTheory_of_glued {P'' : PerturbationFamily e''} {π'' : P''.Element}
    {Φ₁ Φ₂ : ℝ → Form M → Pair M → Pair M} {Φ : ℝ → ℝ → Form M → Pair M → Pair M} {c : ℝ}
    (hsw : ∀ α γ fα fγ, IsEndFraming P π α fα → IsEndFraming P'' π'' γ fγ →
      ∀ᶠ T in atTop, ∀ A, IsEndPath e α γ A → IsSwitchable e (fun t => Φ T t (A t)) fα fγ)
    (hpieces : ∀ α β γ A B fα fβ fγ, IsEndFraming P π α fα → IsEndFraming P' π' β fβ →
      IsEndFraming P'' π'' γ fγ → IsEndPath e α β A → IsEndPath e β γ B → ∀ x₁ x₂ c₁ c₂,
      IsPathFraming e (fun t => Φ₁ t (A t)) x₁ → IsPathFraming e (fun t => Φ₂ t (B t)) x₂ →
      IsPathComplexFraming e (fun t => Φ₁ t (A t)) c₁ →
      IsPathComplexFraming e (fun t => Φ₂ t (B t)) c₂ →
      IsGluedPiece e atTop (fun t => Φ₁ t (A t))
          (fun T t => Φ T t (preglue β A B T (t + c * T))) (fun T => -T - c * T)
          (fun T => x₂.transport (shift (T - c * T)) (shift (-(T - c * T)))) ∧
        IsGluedPiece e atTop (fun t => Φ₂ t (B t))
          (fun T t => Φ T t (preglue β A B T (t + c * T))) (fun T => T - c * T)
          (fun T => c₁.transport (shift (-T - c * T)) (shift (-(-T - c * T)))) ∧
        ∃ R, ∀ᶠ T in atTop,
          IsPathFraming e (fun t => Φ T t (preglue β A B T (t + c * T)))
              (gluedBorder x₂ x₁ (T - c * T, -T - c * T)) ∧
            IsPathComplexFraming e (fun t => Φ T t (preglue β A B T (t + c * T)))
              (gluedBorder c₁ c₂ (-T - c * T, T - c * T)) ∧
            IsGluedFraming e (fun t => Φ T t (preglue β A B T (t + c * T)))
              (gluedBorder x₂ x₁ (T - c * T, -T - c * T)) fα (switchEarly (R - (-T - c * T))) ∧
            IsGluedFraming e (fun t => Φ T t (preglue β A B T (t + c * T)))
              (gluedBorder x₂ c₁ (T - c * T, -T - c * T)) fβ
              (switchLate (-T - c * T + R) ∩ switchEarly (R - (T - c * T))) ∧
            IsGluedFraming e (fun t => Φ T t (preglue β A B T (t + c * T)))
              (gluedBorder c₁ c₂ (-T - c * T, T - c * T)) fγ (switchLate (R + (T - c * T)))) :
    HasSplicedSwitchTheory P π P' π' P'' π'' Φ₁ Φ₂ Φ c :=
  fun α β γ A B fα fβ fγ hα hβ hγ hA hB =>
    ⟨(tendsto_id.atTop_add_atTop tendsto_id).congr fun T => by simp only [id_eq]; ring,
      ((hsw α γ fα fγ hα hγ).mono fun T hT => hT _
          ((isEndPath_preglue hα.1.1 hγ.1.1 hβ.1.1 hA.1 hA.2.1 hB.1 hB.2.1 hA.2.2.1 hB.2.2.2
            T).comp_add_time hα.1.1 hγ.1.1 (c * T))),
      hpieces α β γ A B fα fβ fγ hα hβ hγ hA hB⟩

end FarTopology.InstantonClosed

end
