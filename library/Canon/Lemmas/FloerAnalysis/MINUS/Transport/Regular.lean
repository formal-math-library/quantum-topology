/-
Regular discs under a diffeomorphism that carries one path of structures to another.
-/
import Canon.Lemmas.FloerAnalysis.TR.DiscChart
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Canon.Lemmas.HeegaardFloer.MaslovTransport

/-!
# Regular discs under a diffeomorphism

A diffeomorphism `Ψ` that carries the path `J` to the path `J'` carries a chart family along a
disc to a chart family along the image of the disc.  The equation read in the two families has
the same coefficients, so the image of a regular disc is regular.

## Main results

* `FloerAnalysis.TR.chartA_comp_diffeomorph`, `FloerAnalysis.TR.chartB_comp_diffeomorph`.
* `FloerAnalysis.TR.IsRegularDisc.comp_diffeomorph`.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer HeegaardFloer.ModuliTransport

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  {Ψ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}

/-- The derivative of a diffeomorphism at a point, as an automorphism of the model space. -/
def modelDeriv (Ψ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X') (z : X) :
    (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ) :=
  Ψ.mfderivToContinuousLinearEquiv (by simp) z

/-- The derivative of the image of a map, also where the map is not differentiable. -/
theorem flatDeriv_comp_diffeomorph {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : G → X) (x : G) :
    GLUB.flatDeriv (E := Fin d → ℂ) (Ψ ∘ f) x =
      (modelDeriv Ψ (f x) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (GLUB.flatDeriv f x) := by
  by_cases hf : MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, Fin d → ℂ) f x
  · exact mfderiv_comp x (Ψ.mdifferentiable (by simp) _) hf
  · have h' : ¬MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, Fin d → ℂ) (Ψ ∘ f) x := fun h => hf (by
      have h2 := (Ψ.symm.mdifferentiable (by simp) _).comp x h
      have e : Ψ.symm ∘ (Ψ ∘ f) = f := funext fun y => Ψ.symm_apply_apply _
      rwa [e] at h2)
    have e1 : GLUB.flatDeriv (E := Fin d → ℂ) (Ψ ∘ f) x = 0 :=
      mfderiv_zero_of_not_mdifferentiableAt h'
    have e2 : GLUB.flatDeriv (E := Fin d → ℂ) f x = 0 := mfderiv_zero_of_not_mdifferentiableAt hf
    rw [e1, e2, ContinuousLinearMap.comp_zero]

/-- The coefficient of `∂ξ/∂t` does not change. -/
theorem chartA_comp_diffeomorph (hJ : Intertwines Ψ J J')
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (q : (ℝ × ℝ) × (Fin d → ℂ)) :
    GLUB.chartA (Ψ ∘ Φ) J' q = GLUB.chartA Φ J q := by
  set L := modelDeriv Ψ (Φ q) with hL
  have hf : GLUB.fibreDeriv (Ψ ∘ Φ) q =
      (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (GLUB.fibreDeriv Φ q) := by
    rw [GLUB.fibreDeriv, flatDeriv_comp_diffeomorph, ContinuousLinearMap.comp_assoc]
    rfl
  have hJL : ∀ v, GLUB.flatPath J' q.1.1 (Ψ (Φ q)) (L v) =
      L (GLUB.flatPath J q.1.1 (Φ q) v) := fun v => (hJ q.1.1 (Φ q) v).symm
  ext v : 1
  simp [GLUB.chartA, hf, ContinuousLinearMap.inverse_equiv_comp, hJL]

/-- The term of order zero does not change. -/
theorem chartB_comp_diffeomorph (hJ : Intertwines Ψ J J')
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (q : (ℝ × ℝ) × (Fin d → ℂ)) :
    GLUB.chartB (Ψ ∘ Φ) J' q = GLUB.chartB Φ J q := by
  set L := modelDeriv Ψ (Φ q) with hL
  have hf : GLUB.fibreDeriv (Ψ ∘ Φ) q =
      (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (GLUB.fibreDeriv Φ q) := by
    rw [GLUB.fibreDeriv, flatDeriv_comp_diffeomorph, ContinuousLinearMap.comp_assoc]
    rfl
  have hb : GLUB.baseDeriv (Ψ ∘ Φ) q =
      (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (GLUB.baseDeriv Φ q) := by
    rw [GLUB.baseDeriv, flatDeriv_comp_diffeomorph, ContinuousLinearMap.comp_assoc]
    rfl
  have hJL : ∀ v, GLUB.flatPath J' q.1.1 (Ψ (Φ q)) (L v) =
      L (GLUB.flatPath J q.1.1 (Φ q) v) := fun v => (hJ q.1.1 (Φ q) v).symm
  simp [GLUB.chartB, hf, hb, ContinuousLinearMap.inverse_equiv_comp, hJL]

variable {Tα Tβ : Set X} {Tα' Tβ' : Set X'} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Φi : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- The image of a chart family along a disc is one along the image of the disc. -/
theorem IsDiscChart.comp_diffeomorph (h : IsDiscChart Tα Tβ x y Φ Φi V W ρ R)
    (hα : ∀ z, Ψ z ∈ Tα' ↔ z ∈ Tα) (hβ : ∀ z, Ψ z ∈ Tβ' ↔ z ∈ Tβ) :
    IsDiscChart Tα' Tβ' (Ψ x) (Ψ y) (Ψ ∘ Φ) (fun q => Φi (q.1, Ψ.symm q.2)) V
      ((fun q : (ℝ × ℝ) × X' => (q.1, Ψ.symm q.2)) ⁻¹' W) ρ R where
  radius_pos := h.radius_pos
  time_nonneg := h.time_nonneg
  isOpen_source := h.isOpen_source
  isOpen_target := h.isOpen_target.preimage
    (continuous_fst.prodMk (Ψ.symm.continuous.comp continuous_snd))
  subset_source := h.subset_source
  contMDiffOn := Ψ.contMDiff.comp_contMDiffOn h.contMDiffOn
  isInvertible q hq := by
    rw [GLUB.fibreDeriv, flatDeriv_comp_diffeomorph, ContinuousLinearMap.comp_assoc]
    exact (ContinuousLinearMap.isInvertible_equiv).comp (h.isInvertible q hq)
  contMDiffOn_inverse := h.contMDiffOn_inverse.comp
    (contMDiff_fst.prodMk (Ψ.symm.contMDiff.comp contMDiff_snd)).contMDiffOn fun _ hq => hq
  left_inv q hq := by
    simpa using h.left_inv q hq
  right_inv q hq := by
    obtain ⟨h1, h2⟩ := h.right_inv _ hq
    exact ⟨h1, (congrArg Ψ h2).trans (Ψ.apply_symm_apply _)⟩
  static_pos q t hq h1 h2 :=
    ⟨(h.static_pos q t hq h1 h2).1, congrArg Ψ (h.static_pos q t hq h1 h2).2⟩
  static_neg q t hq h1 h2 :=
    ⟨(h.static_neg q t hq h1 h2).1, congrArg Ψ (h.static_neg q t hq h1 h2).2⟩
  zero_pos q hq hR := congrArg Ψ (h.zero_pos q hq hR)
  zero_neg q hq hR := congrArg Ψ (h.zero_neg q hq hR)
  edge_zero t v hv := (hβ _).trans (h.edge_zero t v hv)
  edge_one t v hv := (hα _).trans (h.edge_one t v hv)

/-- **The image of a regular disc is regular.** -/
theorem IsRegularDisc.comp_diffeomorph {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : C(closedBall (0 : ℂ) 1, X)} (h : IsRegularDisc p J Tα Tβ x y u)
    (hJ : Intertwines Ψ J J') (hα : ∀ z, Ψ z ∈ Tα' ↔ z ∈ Tα) (hβ : ∀ z, Ψ z ∈ Tβ' ↔ z ∈ Tβ) :
    IsRegularDisc p J' Tα' Tβ' (Ψ x) (Ψ y) ((Ψ.toHomeomorph : C(X, X')).comp u) := by
  obtain ⟨Φ, Φi, V, W, ρ, R, hΦ, ξ, ⟨hr, hu⟩, hreg⟩ := h
  refine ⟨_, _, _, _, ρ, R, hΦ.comp_diffeomorph hα hβ, ξ, ⟨hr, fun q hq => ?_⟩, ?_⟩
  · exact (MaslovTransport.diskExtension_comp _ u _).trans (congrArg Ψ (hu q hq))
  · have ha : (chartLead (Ψ ∘ Φ) fun _ : EuclideanSpace ℝ (Fin 0) => J') =
        chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J :=
      funext fun _ => funext fun _ => chartA_comp_diffeomorph hJ Φ _
    have hb : (chartZero (Ψ ∘ Φ) fun _ : EuclideanSpace ℝ (Fin 0) => J') =
        chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J :=
      funext fun _ => funext fun _ => chartB_comp_diffeomorph hJ Φ _
    rw [ha, hb]
    exact hreg

end FloerAnalysis.TR
