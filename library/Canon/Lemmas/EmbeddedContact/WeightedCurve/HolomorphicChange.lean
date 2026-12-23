/-
Changes of coordinates in a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PiecesInBoxes
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Changes of coordinates

Two coordinates of a symplectisation differ by a smooth map that relates the almost complex
structures. So coordinates in which the structure is multiplication by `i` are determined up to
holomorphic maps.

## Main results

* `EmbeddedContact.differentiableAt_of_map_I_smul`: real derivatives that commute with `i`.
* `EmbeddedContact.IsBox.exists_change`: changes of coordinates.
* `EmbeddedContact.IsBox.exists_analyticAt`: changes of holomorphic coordinates.
-/

open Complex Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- A map whose real derivative commutes with `i` is complex differentiable. -/
theorem differentiableAt_of_map_I_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {D : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f D x) (hD : ∀ u, D (I • u) = I • D u) : DifferentiableAt ℂ f x := by
  let L : E →L[ℂ] F :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c u => by
        have h1 : c • u = c.re • u + c.im • I • u := by
          rw [← coe_smul, ← coe_smul, smul_smul, ← add_smul, re_add_im]
        change D (c • u) = c • D u
        rw [h1, map_add, map_smul, map_smul, hD, ← coe_smul, ← coe_smul, smul_smul, ← add_smul,
          re_add_im]
      cont := D.continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := L) h rfl).differentiableAt

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X : M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
  {Φ Φ' : ℂ × ℂ → ℝ × M} {W W' : Set (ℂ × ℂ)} {J J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {p p' : ℂ × ℂ}

/-- **Changes of coordinates** are smooth and relate the almost complex structures. -/
theorem IsBox.exists_change (h : IsBox X W Φ J) (hW : IsOpen W) (h' : IsBox X W' Φ' J')
    (hW' : IsOpen W') (hp : p ∈ W) (hp' : p' ∈ W') (heq : Φ p = Φ' p') :
    ∃ Θ : ℂ × ℂ → ℂ × ℂ, Θ p = p' ∧ ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ Θ q ∧ Θ q ∈ W' ∧ Φ' (Θ q) = Φ q ∧
      boxDeriv Φ q = boxDeriv Φ' (Θ q) ∘L fderiv ℝ Θ q ∧ Injective (fderiv ℝ Θ q) ∧
        ∀ u, fderiv ℝ Θ q (J q u) = J' (Θ q) (fderiv ℝ Θ q u) := by
  let Θ (q : ℂ × ℂ) : ℂ × ℂ := invFunOn Φ' W' (Φ q)
  have h1 : ∀ᶠ q in 𝓝 p, q ∈ W ∧ Φ q ∈ Φ' '' W' :=
    (hW.eventually_mem hp).and ((h.contMDiffOn.contMDiffAt
      (hW.mem_nhds hp)).continuousAt.eventually_mem
        ((h'.isOpen_image hW' hW' subset_rfl).mem_nhds (heq ▸ mem_image_of_mem Φ' hp')))
  refine ⟨Θ, (congrArg (invFunOn Φ' W') heq).trans (h'.injOn.leftInvOn_invFunOn hp'), ?_⟩
  filter_upwards [h1, h1.eventually_nhds] with q hq hq'
  have hs : ContDiffAt ℝ ∞ Θ q := ((h'.contMDiffAt_invFunOn hW' hq.2).comp q
    (h.contMDiffOn.contMDiffAt (hW.mem_nhds hq.1))).contDiffAt
  have he : Φ' (Θ q) = Φ q := invFunOn_eq hq.2
  have hm : Θ q ∈ W' := invFunOn_mem hq.2
  have hd : boxDeriv Φ q = boxDeriv Φ' (Θ q) ∘L fderiv ℝ Θ q := by
    have h2 : Φ =ᶠ[𝓝 q] fun q => Φ' (Θ q) := by
      filter_upwards [hq'] with x hx using (invFunOn_eq hx.2).symm
    rw [← boxDeriv_comp ((h'.contMDiffOn.contMDiffAt (hW'.mem_nhds hm)).of_le (by simp))
      (hs.differentiableAt (by simp))]
    exact congrArg₂ ContinuousLinearMap.prod (h2.fun_comp Prod.fst).fderiv_eq
      (h2.fun_comp Prod.snd).mfderiv_eq
  have hu (u : ℂ × ℂ) : boxDeriv Φ q u = boxDeriv Φ' (Θ q) (fderiv ℝ Θ q u) :=
    DFunLike.congr_fun hd u
  refine ⟨hs, hm, he, hd, fun u v huv => h.injective_boxDeriv q hq.1 (by rw [hu, huv, hu]),
    fun u => h'.injective_boxDeriv _ hm ?_⟩
  rw [← hu, h.boxDeriv_apply _ hq.1, h'.boxDeriv_apply _ hm, he, hu]

/-- **Changes of holomorphic coordinates** are holomorphic. -/
theorem IsBox.exists_analyticAt (h : IsBox X W Φ fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ))
    (hW : IsOpen W) (h' : IsBox X W' Φ' fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ))
    (hW' : IsOpen W') (hp : p ∈ W) (hp' : p' ∈ W') (heq : Φ p = Φ' p') :
    ∃ Θ : ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ Θ p ∧ Θ p = p' ∧
      ∀ᶠ q in 𝓝 p, Θ q ∈ W' ∧ Φ' (Θ q) = Φ q ∧ Injective (fderiv ℂ Θ q) := by
  obtain ⟨Θ, h1, h2⟩ := h.exists_change hW h' hW' hp hp' heq
  have hc : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ Θ q := h2.mono fun q hq =>
    differentiableAt_of_map_I_smul (hq.1.differentiableAt (by simp)).hasFDerivAt hq.2.2.2.2.2
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hc
  refine ⟨Θ, StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn hUo
    (fun q hq => (hU q hq).differentiableWithinAt) p hpU, h1, ?_⟩
  filter_upwards [h2, hc] with q hq hq'
  refine ⟨hq.2.1, hq.2.2.1, ?_⟩
  have h3 := hq.2.2.2.2.1
  rw [hq'.fderiv_restrictScalars ℝ] at h3
  exact h3

end EmbeddedContact
