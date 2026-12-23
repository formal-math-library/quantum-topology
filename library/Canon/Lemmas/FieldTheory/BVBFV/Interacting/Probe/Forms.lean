/-
Test forms which separate the composite fields on a part of the boundary.
-/
import Canon.FieldTheory.BVBFV.CompositeFields
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.Manifold.BoundaryFormExtension
import Canon.Lemmas.Manifold.BoundaryKernel.Correction
import Canon.Lemmas.Manifold.Integral.WedgeNondegenerate
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge

/-!
# Test forms for a part of the boundary

A form on an open and closed part of the boundary is determined by its integrals against the
restrictions of the smooth forms of the manifold which vanish tangentially off the part, also when
these are multiplied by any number of smooth functions vanishing there.

## Main results

* `BVBFV.PolarisedManifold.exists_partExtension`: extension from a part of the boundary.
* `BVBFV.PolarisedManifold.exists_partFunction`: the function of a part.
* `BVBFV.PolarisedManifold.eq_zero_of_forall_partProbe`: the separation.
* `BVBFV.PolarisedManifold.eq_zero_of_forall_partProbe_prod`: with functions as further factors.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.PolarisedManifold

variable {n : ℕ} (P : PolarisedManifold n) {s : Set P.N} {p q : ℕ}

/-- A smooth form on an open and closed part of the boundary, continued by zero on the rest, is
the restriction of a smooth form. -/
theorem exists_partExtension (hs : IsClopen s)
    {γ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
    (hγ : Manifold.IsSmoothForm (𝓡 n) γ) :
    ∃ β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) β ∧
      (∀ y ∈ s, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β y = γ y) ∧
      ∀ y ∉ s, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β y = 0 := by
  obtain ⟨γ', hγ', heq, hzero⟩ := Manifold.BoundaryKernel.exists_isSmoothForm_eq_outside
    (η := γ) hs.compl.1 hs.compl.2 Subset.rfl fun x _ => hγ.contDiffWithinAt x
  obtain ⟨he, hb, hd⟩ := P.incl_spec
  obtain ⟨β, hβ, hβγ⟩ := Manifold.exists_isSmoothForm_boundary_pullback_eq P.smooth_incl
    he.injective (fun y => hb.subset (mem_range_self y)) hd hγ'
  refine ⟨β, hβ, fun y hy => ?_, fun y hy => ?_⟩
  · rw [hβγ]
    exact (heq y fun h => h hy).1
  · rw [hβγ]
    exact (hzero y).resolve_right fun h => h.1 hy

/-- A smooth function on the manifold which is one on a part of the boundary and zero on the
rest of it. -/
theorem exists_partFunction (hs : IsClopen s) :
    ∃ g : P.M → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ y ∈ s, g (P.incl y) = 1) ∧ ∀ y ∉ s, g (P.incl y) = 0 := by
  have hclosed : ∀ t : Set P.N, IsClosed t → IsClosed (P.incl '' t) := fun t ht =>
    (ht.isCompact.image P.smooth_incl.continuous).isClosed
  obtain ⟨g, hg0, hg1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    (𝓡∂ (n + 1)) (hclosed _ hs.compl.1) (hclosed _ hs.1)
    (disjoint_image_of_injective P.incl_spec.1.injective disjoint_compl_left)
  exact ⟨g, g.contMDiff,
    fun y hy => (eventually_nhdsSet_iff_forall.1 hg1 _ (mem_image_of_mem _ hy)).self_of_nhds,
    fun y hy => (eventually_nhdsSet_iff_forall.1 hg0 _ (mem_image_of_mem _ hy)).self_of_nhds⟩

/-- **Separation by test forms**: a form on a part of the boundary whose wedge products with the
restrictions of the smooth forms vanishing tangentially off the part have integral zero is
zero. -/
theorem eq_zero_of_forall_partProbe (hs : IsClopen s) (hqp : q + p = n)
    {κ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hκ : κ ∈ sideForms n P.N s q)
    (h : ∀ β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) β →
      (∀ y ∉ s, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β y = 0) →
      Manifold.integral (𝓡 n) P.boundaryOrientation
        (Manifold.wedgeForms κ (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β)) = 0) :
    κ = 0 := by
  refine Manifold.eq_zero_of_forall_integral_wedge_eq_zero P.boundaryOrientation
    (by omega : p + q = n) hκ.1 fun γ hγ => ?_
  obtain ⟨β, hβ, hon, hoff⟩ := P.exists_partExtension hs hγ
  have hw : Manifold.wedgeForms κ (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β) =
      Manifold.wedgeForms κ γ := funext fun y => by
    by_cases hy : y ∈ s
    · simp only [Manifold.wedgeForms, hon y hy]
      rfl
    · rw [Manifold.BoundaryKernel.wedgeForms_eq_zero_left (hκ.2 y hy),
        Manifold.BoundaryKernel.wedgeForms_eq_zero_left (hκ.2 y hy)]
  have h0 := h β hβ hoff
  rw [hw, Manifold.LocalCohomology.wedgeForms_comm,
    Manifold.LocalCohomology.integral_smul_form _ _ _ (by rw [finrank_euclideanSpace_fin]; omega),
    Manifold.LocalCohomology.integral_castForm] at h0
  exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by norm_num))

/-- **Separation with functions as further factors**, each vanishing off the part. -/
theorem eq_zero_of_forall_partProbe_prod (hs : IsClopen s) (hqp : q + p = n) (r : ℕ)
    {κ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hκ : κ ∈ sideForms n P.N s q)
    (h : ∀ g : Fin r → P.M → ℝ,
      (∀ i, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (g i) ∧ ∀ y ∉ s, g i (P.incl y) = 0) →
      ∀ β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) β →
      (∀ y ∉ s, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β y = 0) →
      Manifold.integral (𝓡 n) P.boundaryOrientation (Manifold.wedgeForms κ fun y =>
        (∏ i, g i (P.incl y)) • Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β y) = 0) :
    κ = 0 := by
  obtain ⟨g, hg, hg1, hg0⟩ := P.exists_partFunction hs
  refine P.eq_zero_of_forall_partProbe hs hqp hκ fun β hβ hoff => ?_
  refine (congrArg (fun θ => Manifold.integral (𝓡 n) P.boundaryOrientation
    (Manifold.wedgeForms κ θ)) (funext fun y => ?_)).trans
    (h (fun _ => g) (fun _ => ⟨hg, hg0⟩) β hβ hoff)
  by_cases hy : y ∈ s
  · simp [hg1 y hy]
  · simp [hoff y hy]

end BVBFV.PolarisedManifold
