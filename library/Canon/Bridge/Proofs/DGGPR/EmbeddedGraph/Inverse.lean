/-
The inverse of a reading of a 3-manifold in space.
-/
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.Reading
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.RibbonGraph.InManifold

/-!
# The inverse of a reading in space

A map that reads a neighbourhood of a ribbon graph in space has a smooth inverse at the interior
points of the 3-manifold.

## Main results

* `Canon.EmbeddedRibbonGraph.IsReading.exists_inverse`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff
open RibbonGraphB (spaceOrientation)

noncomputable section

namespace Canon.EmbeddedRibbonGraph

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}
  {G : EmbeddedRibbonGraph κ Coupon (𝓡∂ (2 + 1)) X} {f : X → ℝ × ℝ × ℝ} {O : Set X}

/-- A reading is undone, on the interior points, by a smooth map that preserves the orientation. -/
theorem IsReading.exists_inverse (hr : G.IsReading f O)
    (ho : ∀ x ∈ O,
      o.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) f x) :
    ∃ (N : Set (ℝ × ℝ × ℝ)) (inv : N.Nonempty → ℝ × ℝ × ℝ → X), IsOpen N ∧
      (∀ p ∈ N, ∃ x ∈ O, (𝓡∂ (2 + 1)).IsInteriorPoint x ∧ f x = p) ∧
      ∀ x ∈ O, (𝓡∂ (2 + 1)).IsInteriorPoint x → f x ∈ N ∧ ∀ h, inv h (f x) = x ∧
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (inv h) (f x) ∧
        (∀ v : EuclideanSpace ℝ (Fin (2 + 1)), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (inv h) (f x)
          (readVec f (𝓡∂ (2 + 1)) x v) = v) ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o (inv h)
          (f x) := by
  set D : Set X := O ∩ (𝓡∂ (2 + 1)).interior X with hD
  have hDo : IsOpen D :=
    hr.isOpen.inter ((𝓡∂ (2 + 1)).isOpen_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0))
  have hf : ∀ x ∈ O, ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f x := fun x hx =>
    hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hx)
  have hloc : ∀ x ∈ D, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f x := fun x hx => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx.2
      (eventually_of_mem (hr.isOpen.mem_nhds hx.1) hf) ?_
    let L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ × ℝ × ℝ :=
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) f x
    have h1 : Injective L := hr.injective_mfderiv x hx.1
    exact (show Bijective L from ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 h1⟩)
  let inv : (f '' D).Nonempty → ℝ × ℝ × ℝ → X := fun h =>
    @invFunOn _ _ ⟨h.choose_spec.choose⟩ f D
  have hinv : ∀ h, ∀ x ∈ D, inv h (f x) = x := fun h x hx =>
    haveI : Nonempty X := ⟨x⟩
    (hr.injOn.mono inter_subset_left).leftInvOn_invFunOn hx
  have hsm : ∀ h, ∀ x ∈ D, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (inv h) (f x) :=
    fun h x hx => by
      have hf := hloc x hx
      have hc : ContinuousAt hf.localInverse (f x) := hf.localInverse_contMDiffAt.continuousAt
      have hx' : hf.localInverse (f x) = x := hf.localInverse_left_inv hf.localInverse_mem_target
      refine hf.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source,
        hc.preimage_mem_nhds (by rw [hx']; exact hDo.mem_nhds hx)] with y hy1 hy2
      have h2 : f (hf.localInverse y) = y := hf.localInverse_right_inv hy1
      exact (congrArg (inv h) h2.symm).trans (hinv h _ hy2)
  refine ⟨f '' D, inv, Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt hDo hloc, ?_,
    fun x hx hint => ⟨⟨x, ⟨hx, hint⟩, rfl⟩, fun h => ⟨hinv h x ⟨hx, hint⟩, hsm h x ⟨hx, hint⟩,
      fun v => ?_, ?_⟩⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx.1, hx.2, rfl⟩
  · have he : inv h ∘ f =ᶠ[𝓝 x] id :=
      eventually_of_mem (hDo.mem_nhds ⟨hx, hint⟩) fun y hy => hinv h y hy
    have h1 := mfderiv_comp x ((hsm h x ⟨hx, hint⟩).mdifferentiableAt (by simp))
      ((hf x hx).mdifferentiableAt (by simp))
    rw [he.mfderiv_eq, mfderiv_id] at h1
    exact (DFunLike.congr_fun h1 v).symm
  · exact Manifold.Orientation.PreservesAt.of_comp_right (ho x hx)
      (Manifold.Orientation.preservesAt_of_eventuallyEq_id _
        (eventually_of_mem (hDo.mem_nhds ⟨hx, hint⟩) fun y hy => hinv h y hy))
      ((hsm h x ⟨hx, hint⟩).mdifferentiableAt (by simp))
      ((hf x hx).mdifferentiableAt (by simp))

end Canon.EmbeddedRibbonGraph

end
