/-
A disc turned by a half turn is regular for the reversed path.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualDifferential
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TurnedSections
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TR.DiscChart

/-!
# Regularity of turned discs

A chart family along a disc, turned by the half turn of the strip, is a chart family along the
turned disc for the tori in the other order and the ends exchanged.  For the reversed path its
coefficient of `∂ξ/∂t` is the turned one and its term of order zero the turned one with the
opposite sign.  So the turned disc is regular for the reversed path when the disc is regular.

## Main results

* `FloerAnalysis.StripTurn.isDiscChart_turn`: the turned chart family.
* `FloerAnalysis.StripTurn.isRegularDisc_halfTurn`: regularity is kept.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.StripTurn

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A chart family turned by the half turn. -/
def turnFamily {Y F : Type*} (Φ : (ℝ × ℝ) × Y → F) : (ℝ × ℝ) × Y → F :=
  fun q => Φ (turn q.1, q.2)

/-- The derivative of the turned family. -/
theorem flatDeriv_turnFamily (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (q : (ℝ × ℝ) × (Fin d → ℂ)) :
    GLUB.flatDeriv (E := Fin d → ℂ) (turnFamily Φ) q =
      (GLUB.flatDeriv (E := Fin d → ℂ) Φ (turn q.1, q.2)).comp
      ((-ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap (ContinuousLinearMap.id ℝ (Fin d → ℂ))) := by
  set g : (ℝ × ℝ) × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) := fun q => (turn q.1, q.2) with hg
  have hd : ∀ q, HasFDerivAt g
      ((-ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap (ContinuousLinearMap.id ℝ (Fin d → ℂ))) q :=
    fun q => ((hasFDerivAt_turn q.1).comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd
  by_cases h : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (g q)
  · have hc := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
      (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (I'' := 𝓘(ℝ, Fin d → ℂ)) q h
      (hd q).differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, (hd q).fderiv] at hc
    exact hc
  · have h' : ¬MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ)
        (turnFamily Φ) q := fun h' => h <| by
      have hgg : g (g q) = q := Prod.ext (turn_turn q.1) rfl
      have hΦ : Φ = turnFamily Φ ∘ g :=
        funext fun x => congrArg Φ (Prod.ext (turn_turn x.1).symm rfl)
      rw [hΦ]
      exact (hgg.symm ▸ h').comp (g q) (hd (g q)).differentiableAt.mdifferentiableAt
    show mfderiv 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) (turnFamily Φ) q =
      (mfderiv 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (g q)).comp _
    rw [mfderiv_zero_of_not_mdifferentiableAt h', mfderiv_zero_of_not_mdifferentiableAt h]
    exact (ContinuousLinearMap.zero_comp _).symm

/-- The derivative of the turned family along the fibre. -/
theorem fibreDeriv_turnFamily (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (q : (ℝ × ℝ) × (Fin d → ℂ)) :
    GLUB.fibreDeriv (turnFamily Φ) q = GLUB.fibreDeriv Φ (turn q.1, q.2) :=
  ContinuousLinearMap.ext fun v => by
    simp [GLUB.fibreDeriv, flatDeriv_turnFamily]

/-- The derivative of the turned family along the strip. -/
theorem baseDeriv_turnFamily (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (q : (ℝ × ℝ) × (Fin d → ℂ))
    (w : ℝ × ℝ) :
    GLUB.baseDeriv (turnFamily Φ) q w = -GLUB.baseDeriv Φ (turn q.1, q.2) w := by
  simp only [GLUB.baseDeriv, flatDeriv_turnFamily, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ← map_neg]
  simp

variable (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)

/-- The turned family has the turned coefficient of `∂ξ/∂t` for the reversed path. -/
theorem chartA_turnFamily (q : (ℝ × ℝ) × (Fin d → ℂ)) :
    GLUB.chartA (turnFamily Φ) (Duality.reversePath 𝓘(ℝ, Fin d → ℂ) J) q =
      GLUB.chartA Φ J (turn q.1, q.2) := by
  have hs : (turn q.1).1 = 1 - q.1.1 := by rw [turn_apply]
  simp only [GLUB.chartA, fibreDeriv_turnFamily]
  rw [hs]
  rfl

/-- The turned family has the turned term of order zero, with the opposite sign. -/
theorem chartB_turnFamily (q : (ℝ × ℝ) × (Fin d → ℂ)) :
    GLUB.chartB (turnFamily Φ) (Duality.reversePath 𝓘(ℝ, Fin d → ℂ) J) q =
      -GLUB.chartB Φ J (turn q.1, q.2) := by
  have hJ : GLUB.flatPath (Duality.reversePath 𝓘(ℝ, Fin d → ℂ) J) q.1.1 (turnFamily Φ q) =
      GLUB.flatPath J (turn q.1).1 (Φ (turn q.1, q.2)) := by
    rw [show (turn q.1).1 = 1 - q.1.1 by rw [turn_apply]]
    rfl
  simp only [GLUB.chartB, fibreDeriv_turnFamily, baseDeriv_turnFamily, hJ, map_neg, ← neg_add]

variable {Φ J} {Tα Tβ : Set X} {x y : X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- The turned chart family, for the tori in the other order. -/
theorem isDiscChart_turn (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) :
    TR.IsDiscChart Tβ Tα y x (turnFamily Φ) (turnFamily Ψ)
      ((fun q => (turn q.1, q.2)) ⁻¹' V) ((fun q => (turn q.1, q.2)) ⁻¹' W) ρ R where
  radius_pos := h.radius_pos
  time_nonneg := h.time_nonneg
  isOpen_source := h.isOpen_source.preimage
    ((contDiff_turn.continuous (n := 0)).comp continuous_fst |>.prodMk continuous_snd)
  isOpen_target := h.isOpen_target.preimage
    ((contDiff_turn.continuous (n := 0)).comp continuous_fst |>.prodMk continuous_snd)
  subset_source q hq := h.subset_source ⟨turn_mem_strip_iff.2 hq.1, hq.2⟩
  contMDiffOn := h.contMDiffOn.comp
    ((contDiff_turn.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn fun _ hq => hq
  isInvertible q hq := by
    rw [fibreDeriv_turnFamily]
    exact h.isInvertible _ hq
  contMDiffOn_inverse := h.contMDiffOn_inverse.comp
    ((contDiff_turn.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun _ hq => hq
  left_inv q hq := h.left_inv _ hq
  right_inv q hq := h.right_inv _ hq
  static_pos q t hq hR ht := by
    have := h.static_neg (turn q.1, q.2) (-t) hq
      (by rw [turn_apply]; show -q.1.2 < -R; linarith) (neg_lt_neg ht)
    simpa only [turnFamily, mem_preimage, turn_apply] using this
  static_neg q t hq hR ht := by
    have := h.static_pos (turn q.1, q.2) (-t) hq
      (by rw [turn_apply]; show R < -q.1.2; linarith) (by linarith)
    simpa only [turnFamily, mem_preimage, turn_apply] using this
  zero_pos q hq hR := h.zero_neg (turn q) hq (by rw [turn_apply]; exact neg_lt_neg hR)
  zero_neg q hq hR := h.zero_pos (turn q) hq (by rw [turn_apply]; show R < -q.2; linarith)
  edge_zero t v hv := by
    simp only [turnFamily, turn_apply, sub_zero]
    exact h.edge_one (-t) v hv
  edge_one t v hv := by
    simp only [turnFamily, turn_apply, sub_self]
    exact h.edge_zero (-t) v hv

omit [ChartedSpace (Fin d → ℂ) X] in
/-- The strip form of a turned map is the turned strip form. -/
theorem stripForm_halfTurn (u : C(closedBall (0 : ℂ) 1, X)) {q : ℝ × ℝ} (hq : q ∈ strip) :
    stripForm (Duality.halfTurn u) q = stripForm u (turn q) := by
  have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero
    (w := (q.1 : ℂ) + q.2 * Complex.I) (by simpa using hq.1.1) (by simpa using hq.1.2)
  have he : ((turn q).1 : ℂ) + (turn q).2 * Complex.I = 1 - ((q.1 : ℂ) + q.2 * Complex.I) := by
    rw [turn_apply]
    push_cast
    ring
  rw [stripForm, Duality.diskExtension_halfTurn, stripForm, he, StripDisc.stripMap_one_sub hE]

/-- **A turned disc is regular for the reversed path.** -/
theorem isRegularDisc_halfTurn {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : C(closedBall (0 : ℂ) 1, X)} (h : TR.IsRegularDisc p J Tα Tβ x y u) :
    TR.IsRegularDisc p (Duality.reversePath 𝓘(ℝ, Fin d → ℂ) J) Tβ Tα y x (Duality.halfTurn u) := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, ⟨⟨r, hr, hle⟩, hξ⟩, hreg⟩ := h
  refine ⟨_, _, _, _, ρ, R, isDiscChart_turn hc, turnSection d p ξ, ⟨⟨r, hr, fun q => ?_⟩,
    fun q hq => ?_⟩, isRegularZero_turn (fun x z => ?_) (fun x z => ?_) hreg⟩
  · rw [rep_turnSection]
    exact hle _
  · rw [stripForm_halfTurn u hq, hξ _ (turn_mem_strip_iff.2 hq), rep_turnSection]
    rfl
  · exact chartA_turnFamily Φ J (x, z.2)
  · exact chartB_turnFamily Φ J (x, z.2)

end FloerAnalysis.StripTurn
