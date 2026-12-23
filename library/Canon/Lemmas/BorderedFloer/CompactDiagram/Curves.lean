/-
The curves of a bordered diagram outside a disc about the puncture.
-/
import Canon.Lemmas.BorderedFloer.CompactDiagram.DiscComplement
import Canon.Lemmas.Checks.SurfaceCurves.EmbeddedCircle
import Canon.Lemmas.Links2.Heegaard.Velocity

/-!
# The curves outside the disc

## Main results

* `BorderedFloer.IsDiscComplement.exists_circle`: the circles of a bordered diagram.
-/

open Function Metric Module Set Topology
open HeegaardFloer
open scoped ComplexConjugate Manifold ContDiff Real

noncomputable section

namespace BorderedFloer

/-- Two vectors that span a positive area in coordinates span the plane. -/
theorem sup_eq_top_of_im_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (A : V ≃ₗ[ℝ] ℂ)
    {P Q : Submodule ℝ V} {v w : V} (hv : v ∈ P) (hw : w ∈ Q) (h : (conj (A v) * A w).im ≠ 0) :
    P ⊔ Q = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  -- Cramer's rule
  have h1 : (conj (A v) * A w).im • x =
      (conj (A x) * A w).im • v + (conj (A v) * A x).im • w := A.injective <| by
    rw [map_add, map_smul, map_smul, map_smul]
    apply Complex.ext <;> simp <;> ring
  have h2 := (P ⊔ Q).smul_mem (conj (A v) * A w).im⁻¹ (h1 ▸ add_mem
    (Submodule.mem_sup_left (P.smul_mem _ hv)) (Submodule.mem_sup_right (Q.smul_mem _ hw)))
  rwa [smul_smul, inv_mul_cancel₀ h, one_smul] at h2

/-- The velocity of a circle that is smooth at a point, as a differential. -/
theorem mfderiv_circle_eq_velocity {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {c : Circle → X} {s : Circle} (hc : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s) :
    MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => c (s * Circle.exp θ)) 0 ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => c (s * Circle.exp θ)) 0 (1 : ℝ) = velocity c s := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun θ : ℝ => s * Circle.exp θ) :=
    contMDiff_const.mul contMDiff_circleExp
  have h2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => c (s * Circle.exp θ)) 0 :=
    (ContMDiffAt.comp (g := c) (0 : ℝ) (by simpa using hc) (h1 0)).mdifferentiableAt (by simp)
  refine ⟨h2, ?_⟩
  rw [h2.mfderiv]
  simp [velocity, writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
  rfl

namespace IsDiscComplement

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {r : ℝ}
  {Φ : S → H.Surface}

/-- **The circles.** Circles off the chart at the puncture lie in the interior of what is left. -/
theorem exists_circle (h : IsDiscComplement H r Φ) (hr : r ∈ Ioo (0 : ℝ) 1) {c : Circle → H.Surface}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hd : Disjoint (range c) H.endChart.source) :
    ∃ c' : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡∂ 2) ∞ c' ∧
      range c' ⊆ (𝓡∂ 2).interior S ∧ ∀ u, Φ (c' u) = c u := by
  have hs : ∀ u, c u ∉ H.endChart.source := fun u hu => hd.le_bot ⟨mem_range_self u, hu⟩
  have hmem : ∀ u, c u ∈ range Φ := fun u => by
    rw [h.range_eq, mem_compl_iff, mem_image_endChart_symm_iff (ball_subset_ball hr.2.le)]
    exact fun h => hs u h.1
  choose c' hc' using hmem
  have hcc : Φ ∘ c' = c := funext hc'
  have hsm : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ c' := fun u => h.lift (hcc ▸ hc.contMDiff u)
  have hint : ∀ u, (𝓡∂ 2).IsInteriorPoint (c' u) := fun u => by
    rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint, h.isBoundaryPoint_iff, hc',
      mem_image_endChart_symm_iff (sphere_subset_closedBall.trans (closedBall_subset_ball hr.2))]
    exact fun h => hs u h.1
  have hinj : ∀ u, Injective (mfderiv (𝓡 1) (𝓡∂ 2) c' u) := fun u => by
    have h1 := (hc.isImmersion.isImmersionAt u).mfderiv_injective (by simp)
    rw [← hcc, mfderiv_comp u (h.contMDiff.mdifferentiable (by simp) _)
      (hsm.mdifferentiable (by simp) u)] at h1
    exact Injective.of_comp h1
  have : T2Space S := h.isEmbedding.t2Space
  refine ⟨c', ⟨?_, (hsm.continuous.isClosedEmbedding fun u v huv =>
    hc.isEmbedding.injective (by rw [← hc', ← hc', huv])).isEmbedding⟩,
    range_subset_iff.2 hint, hc'⟩
  suffices h1 : Manifold.IsImmersionOfComplement (EuclideanSpace ℝ (Fin 1)) (𝓡 1) (𝓡∂ 2) ∞ c' from
    h1.isImmersion
  exact fun u => Checks.isImmersionAtOfComplement_of_isInteriorPoint (by simp) (by simp) hsm
    (hint u) (hinj u)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Vectors that span a positive area in the diagram span the plane. -/
theorem sup_eq_top (h : IsDiscComplement H r Φ) {x : S}
    {P Q : Submodule ℝ (TangentSpace (𝓡∂ 2) x)} {v w : TangentSpace (𝓡∂ 2) x} (hv : v ∈ P)
    (hw : w ∈ Q) {v' w' : ℂ} (hv' : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ x v = v')
    (hw' : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ x w = w') (hvw : (conj v' * w').im ≠ 0) : P ⊔ Q = ⊤ :=
  sup_eq_top_of_im_ne_zero (LinearEquiv.ofBijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ x).toLinearMap
    (h.bijective_mfderiv x)) hv hw (by subst hv' hw'; exact hvw)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The velocity of a circle in the diagram. -/
theorem exists_mem_range_mfderiv (h : IsDiscComplement H r Φ) {c : Circle → S}
    (hc : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ c) {c' : Circle → H.Surface} (hcc : ∀ u, Φ (c u) = c' u)
    (s : Circle) : ∃ v ∈ LinearMap.range (mfderiv (𝓡 1) (𝓡∂ 2) c s).toLinearMap,
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ (c s) v = velocity c' s := by
  obtain rfl : Φ ∘ c = c' := funext hcc
  refine ⟨_, ⟨_root_.Surface.circleTangent s, rfl⟩, ?_⟩
  rw [← Published2.Heegaard.mfderiv_circleTangent (h.contMDiff.comp hc),
    mfderiv_comp s (h.contMDiff.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) s)]
  rfl

end IsDiscComplement

end BorderedFloer
