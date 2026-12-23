/-
The velocity of a family of maps of a manifold along a disc, in a chart family.
-/
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.NearbySections

/-!
# Families of maps along a disc

Let a smooth family of maps of a manifold start at the identity.  In a chart family along a disc its
velocity at the start is a field that is smooth up to the edges.

## Main results

* `FloerAnalysis.GenericCurves.contDiffOn_velocity`: the field is smooth.
* `FloerAnalysis.GenericCurves.hasDerivAt_velocity_add`: the velocity when the disc moves as well.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis.TR
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p} {θ : ℝ → X → X} {δ : ℝ}

/-- A family of maps that starts at the identity and moves a disc and its sections, in a chart
family. -/
theorem hasDerivAt_velocity_add (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hδ : 0 < δ)
    (hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : ℝ × X => θ a.1 a.2) (Ioo (-δ) δ ×ˢ univ))
    (hθ0 : ∀ z, θ 0 z = z) {q : ℝ × ℝ} (hq : q ∈ strip) (v : Fin d → ℂ) :
    HasDerivAt (fun r : ℝ => Ψ (q, θ r (Φ (q, CR.rep ξ q + r • v))))
      (deriv (fun r : ℝ => Ψ (q, θ r (stripForm u q))) 0 + v) 0 := by
  have hqV : (q, CR.rep ξ q) ∈ V := h.subset_source ⟨hq, hξ.mem_ball q⟩
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have hΦ : ContMDiffAt 𝓘(ℝ, ℝ × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : ℝ × (Fin d → ℂ) => Φ (q, a.2)) (0, CR.rep ξ q) :=
    ContMDiffAt.comp (g := Φ) ((0 : ℝ), CR.rep ξ q)
      (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hqV))
      (contDiffAt_const.prodMk contDiffAt_snd).contMDiffAt
  have hθΦ : ContMDiffAt 𝓘(ℝ, ℝ × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : ℝ × (Fin d → ℂ) => θ a.1 (Φ (q, a.2))) (0, CR.rep ξ q) :=
    ContMDiffAt.comp (g := fun a : ℝ × X => θ a.1 a.2) ((0 : ℝ), CR.rep ξ q)
      (hθ.contMDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds h0) univ_mem))
      (contDiffAt_fst.contMDiffAt.prodMk hΦ)
  have hW : (q, θ 0 (Φ (q, CR.rep ξ q))) ∈ W := by
    rw [hθ0]
    exact (h.left_inv _ hqV).1
  have hF : DifferentiableAt ℝ (fun a : ℝ × (Fin d → ℂ) => Ψ (q, θ a.1 (Φ (q, a.2))))
      (0, CR.rep ξ q) :=
    (ContMDiffAt.comp (g := Ψ) ((0 : ℝ), CR.rep ξ q) (h.contMDiffOn_inverse.contMDiffAt
      (h.isOpen_target.mem_nhds hW)) (contMDiffAt_const.prodMk hθΦ)).contDiffAt.differentiableAt
      (by simp)
  set L := fderiv ℝ (fun a : ℝ × (Fin d → ℂ) => Ψ (q, θ a.1 (Φ (q, a.2)))) (0, CR.rep ξ q)
  have h1 : HasDerivAt (fun r : ℝ => Ψ (q, θ r (stripForm u q))) (L (1, 0)) 0 := by
    rw [hξ.2 q hq]
    exact hF.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (CR.rep ξ q))) rfl
  have h2 : L (0, v) = v := by
    have h3 := hF.hasFDerivAt.comp (CR.rep ξ q) (hasFDerivAt_prodMk_right (0 : ℝ) (CR.rep ξ q))
    have h4 : (fun w => Ψ (q, θ 0 (Φ (q, w)))) =ᶠ[𝓝 (CR.rep ξ q)] fun w => w := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
        (h.isOpen_source.mem_nhds hqV)] with w hw
      rw [hθ0]
      exact (h.left_inv _ hw).2
    exact DFunLike.congr_fun (h3.unique ((hasFDerivAt_id (CR.rep ξ q)).congr_of_eventuallyEq h4)) v
  have h5 : HasDerivAt (fun r : ℝ => CR.rep ξ q + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (CR.rep ξ q)
  have h6 := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℝ)).prodMk h5) (by simp)
  refine h6.congr_deriv ?_
  have h7 : L (1, v) = L (1, 0) + L (0, v) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [h1.deriv, ← h2, ← h7, h2]

/-- The velocity of a family of maps that starts at the identity, along a disc in a chart family. -/
theorem hasDerivAt_velocity (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hδ : 0 < δ)
    (hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : ℝ × X => θ a.1 a.2) (Ioo (-δ) δ ×ˢ univ))
    (hθ0 : ∀ z, θ 0 z = z) {q : ℝ × ℝ} (hq : q ∈ strip) :
    HasDerivAt (fun r : ℝ => Ψ (q, θ r (stripForm u q)))
      (deriv (fun r : ℝ => Ψ (q, θ r (stripForm u q))) 0) 0 := by
  have h1 := hasDerivAt_velocity_add h hξ hδ hθ hθ0 hq 0
  simp only [smul_zero, add_zero, ← hξ.2 q hq] at h1
  exact h1

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The velocity of a family of maps that starts at the identity is smooth up to the edges along a
smooth disc. -/
theorem contDiffOn_velocity (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u) (hδ : 0 < δ)
    (hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : ℝ × X => θ a.1 a.2) (Ioo (-δ) δ ×ˢ univ))
    (hθ0 : ∀ z, θ 0 z = z) :
    ContDiffOn ℝ ∞ (fun q => deriv (fun r : ℝ => Ψ (q, θ r (stripForm u q))) 0) strip := by
  intro q hq
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have hu : ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : (ℝ × ℝ) × ℝ => stripForm u a.1) (strip ×ˢ univ) (q, 0) :=
    ContMDiffWithinAt.comp (g := stripForm u) (q, (0 : ℝ))
      (contMDiffOn_stripForm_of_smooth hsm q hq)
      contDiff_fst.contDiffAt.contMDiffAt.contMDiffWithinAt fun a ha => ha.1
  have hθu : ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : (ℝ × ℝ) × ℝ => θ a.2 (stripForm u a.1)) (strip ×ˢ univ) (q, 0) :=
    ContMDiffAt.comp_contMDiffWithinAt (g := fun a : ℝ × X => θ a.1 a.2) (q, (0 : ℝ))
      (hθ.contMDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds h0) univ_mem))
      (contDiff_snd.contDiffAt.contMDiffAt.contMDiffWithinAt.prodMk hu)
  have hW : (q, θ 0 (stripForm u q)) ∈ W := by
    rw [hθ0]
    exact (hξ.eq_inverse h hq).1
  have hF : ContDiffWithinAt ℝ ∞ (fun a : (ℝ × ℝ) × ℝ => Ψ (a.1, θ a.2 (stripForm u a.1)))
      (strip ×ˢ univ) (q, 0) :=
    ((h.contMDiffOn_inverse.contMDiffAt (h.isOpen_target.mem_nhds hW)).comp_contMDiffWithinAt
      (q, (0 : ℝ)) (contDiff_fst.contDiffAt.contMDiffAt.contMDiffWithinAt.prodMk
        hθu)).contDiffWithinAt
  have h1 := ContDiffWithinAt.fderivWithin (f := fun q r => Ψ (q, θ r (stripForm u q)))
    (g := fun _ => (0 : ℝ)) (m := ∞) hF contDiffWithinAt_const uniqueDiffOn_univ le_rfl hq
    (fun _ _ => mem_univ _)
  simp only [fderivWithin_univ] at h1
  exact h1.clm_apply contDiffWithinAt_const

end FloerAnalysis.GenericCurves
