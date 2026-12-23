/-
Coorientations in a fibre that are given by the derivative of a function.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.DetForm
import Mathlib.Analysis.Calculus.Implicit

/-!
# Coorientations in a fibre given by functions

The tangent space of a regular level set is the kernel of the derivative. The determinant of the
derivative is a coorientation of a set in a vector space on which the function vanishes. Such
coorientations of a descending and an ascending manifold in a fibre give normal frames on the
trajectories in which both meet.
-/

open Set Filter Bundle
open scoped Topology

noncomputable section

namespace ComplementaryLemmas.ZPath

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k i : ℕ} {S : Set V} {z : V}

/-- The tangent space of a regular level set. -/
theorem span_tangentConeAt_eq_ker [CompleteSpace V] {G : V → Fin k → ℝ} {L : V →L[ℝ] Fin k → ℝ}
    (hG : HasStrictFDerivAt G L z) {e : Fin k → V} (he : detForm L e ≠ 0)
    (hS : ∀ᶠ y in 𝓝 z, y ∈ S ↔ G y = G z) : Submodule.span ℝ (tangentConeAt ℝ S z) = L.ker := by
  have hr : L.range = ⊤ := top_unique <| by
    rw [← (linearIndependent_of_detForm he).span_eq_top_of_card_eq_finrank' (by simp),
      Submodule.span_le]
    exact range_subset_iff.2 fun j ↦ ⟨e j, rfl⟩
  refine le_antisymm (Submodule.span_le.2 fun v hv ↦ ?_) fun v hv ↦ Submodule.subset_span ?_ <;>
    rw [tangentConeAt_congr (t := G ⁻¹' {G z})
      (nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 hS))] at *
  · exact apply_eq_zero_of_mem_tangentCone (g := fun y ↦ G y - G z)
      (hG.hasFDerivAt.hasFDerivWithinAt.sub_const (G z)) (fun y hy ↦ sub_eq_zero.2 hy)
      (sub_self _) hv
  · have h1 := ((Continuous.prodMk_right (G z)).tendsto (0 : L.ker)).eventually
      (hG.map_implicitFunction_eq hr)
    have h2 : (⟨v, hv⟩ : L.ker) ∈ tangentConeAt ℝ _ 0 :=
      (tangentConeAt_of_mem_nhds (𝕜 := ℝ) h1).symm ▸ mem_univ _
    have h3 := (hG.to_implicitFunction hr).hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone h2
    rw [hG.implicitFunction_apply_image hr] at h3
    exact tangentConeAt_mono (image_subset_iff.2 fun y hy ↦ hy) h3

/-- The determinant of the derivative of a function that vanishes on `S` is a coorientation. -/
theorem isCoorientationAlong_detForm {G : V → Fin k → ℝ} {G' : V → V →L[ℝ] Fin k → ℝ}
    (hG : ∀ z, HasFDerivAt G (G' z) z) (hG' : Continuous G')
    (hS : ∀ z ∈ S, G z = 0 ∧ detForm (G' z) ≠ 0) :
    IsCoorientationAlong S fun z ↦ detForm (G' z) := by
  refine fun z hz ↦ ⟨⟨(hS z hz).2, fun v ⟨j, hj⟩ ↦ detForm_eq_zero (j := j) ?_⟩, fun v hv ↦ ?_⟩
  · have hle : Submodule.span ℝ (tangentConeAt ℝ S z) ≤ (G' z).ker :=
      Submodule.span_le.2 fun w hw ↦ apply_eq_zero_of_mem_tangentCone (hG z).hasFDerivWithinAt
        (fun y hy ↦ (hS y hy).1) (hS z hz).1 hw
    exact hle hj
  · have hc : Continuous fun z' ↦ detForm (G' z') v :=
      Continuous.matrix_det (continuous_matrix fun j l ↦
        (continuous_apply l).comp (hG'.clm_apply continuous_const))
    exact mem_nhdsWithin_of_mem_nhds
      ((continuous_const.mul hc).continuousAt.eventually (lt_mem_nhds (mul_self_pos.2 hv)))

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- Normal frames on a trajectory from equations for the tangent spaces of both manifolds. -/
def trajectoryCoorientation {ξ : TotalSpace F E → F} {a : B} {b : TotalSpace F E}
    {p q : Set (TotalSpace F E)} {L : F →L[ℝ] Fin k → ℝ} {M : F →L[ℝ] Fin i → ℝ} (u : Fin k → F)
    (v : Fin i → F) (hb : b ∈ descendingManifold ξ p ∩ ascendingManifold ξ q)
    (hL : Submodule.span ℝ (tangentConeAt ℝ {w | fiberPoint a w ∈ descendingManifold ξ p}
      (trivializationCoord b)) = L.ker)
    (hM : Submodule.span ℝ (tangentConeAt ℝ {w | fiberPoint a w ∈ ascendingManifold ξ q}
      (trivializationCoord b)) = M.ker)
    (hu : 0 < detForm L u) (hv : 0 < detForm M v) (hu' : ∀ j, M (u j) = 0) (hv' : ∀ j, L (v j) = 0)
    (hki : k + i + 1 = Module.finrank ℝ F) (hξ : -ξ b ≠ 0) (hLξ : L (-ξ b) = 0)
    (hMξ : M (-ξ b) = 0) : TrajectoryCoorientation ξ a b p q (detForm L) (detForm M) where
  normalD := u
  normalA := v
  mem := hb
  complD := hL ▸ isCompl_of_detForm hu.ne'
  complA := hM ▸ isCompl_of_detForm hv.ne'
  adaptedD := hM ▸ hu'
  adaptedA := hL ▸ hv'
  posD := hu
  posA := hv
  finrank_eq := hki
  linearIndependent := linearIndependent_append hu.ne' hv.ne' hu' hv' hξ hLξ hMξ

end ComplementaryLemmas.ZPath
