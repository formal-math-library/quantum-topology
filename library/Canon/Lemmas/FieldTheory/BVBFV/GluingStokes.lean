/-
Restriction and integration for glued polarised manifolds.
-/
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.Manifold.CutAlongIntegral
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.Integral.BoundaryParts
import Canon.Lemmas.Manifold.Integral.SumBoundary
import Canon.Lemmas.Manifold.LocalCohomology.RelativePullback

/-!
# Restriction and integration for a gluing

For a polarised manifold glued from two pieces, the closed forms of either kind restrict to the
pieces, an integral over the manifold is the sum of those over the pieces, and a product of forms
which vanishes on the outer boundary satisfies Stokes' theorem with the seam as boundary, once
with each sign.

## Main results

* `BVBFV.BoundaryGluing.exists_restrictionA`, `exists_restrictionB`.
* `BVBFV.BoundaryGluing.wedgeIntegral_eq_add`.
* `BVBFV.BoundaryGluing.stokes_seam₁`, `stokes_seam₂`.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- The folding map is smooth. -/
theorem contMDiff_fold : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ G.fold :=
  G.isCutAlong.2.2.2.2.2.1.1

/-- The folding map on the first piece is smooth. -/
theorem contMDiff_fold_inl :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (G.fold ∘ Sum.inl) :=
  G.contMDiff_fold.comp ContMDiff.inl

/-- The folding map on the second piece is smooth. -/
theorem contMDiff_fold_inr :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (G.fold ∘ Sum.inr) :=
  G.contMDiff_fold.comp ContMDiff.inr

/-- The seam of the first piece lies over the seam. -/
theorem fold_comp_seam₁ : (G.fold ∘ Sum.inl) ∘ P₁.incl ∘ G.seam₁ = G.seam :=
  G.isCutAlong.2.2.2.2.2.2.1.1

/-- The seam of the second piece lies over the seam. -/
theorem fold_comp_seam₂ : (G.fold ∘ Sum.inr) ∘ P₂.incl ∘ G.seam₂ = G.seam :=
  G.isCutAlong.2.2.2.2.2.2.1.2.1

/-- The seam is smooth in the first piece. -/
theorem contMDiff_incl_seam₁ : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (P₁.incl ∘ G.seam₁) :=
  P₁.smooth_incl.comp G.seam₁_spec.1

/-- The seam is smooth in the second piece. -/
theorem contMDiff_incl_seam₂ : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (P₂.incl ∘ G.seam₂) :=
  P₂.smooth_incl.comp G.seam₂_spec.1

/-- The boundary of the first piece off the seam, in the glued manifold. -/
theorem exists_outer_eq_inl {z : P₁.N} (hz : z ∉ range G.seam₁) :
    ∃ w, G.outer w = Sum.inl z ∧ P.incl w = (G.fold ∘ Sum.inl) (P₁.incl z) := by
  obtain ⟨-, -, hrange, hincl, -⟩ := G.outer_spec
  obtain ⟨w, hw⟩ := hrange.symm.subset (Or.inl (mem_image_of_mem Sum.inl hz))
  refine ⟨w, hw, ?_⟩
  rw [hincl, hw]
  rfl

/-- The boundary of the second piece off the seam, in the glued manifold. -/
theorem exists_outer_eq_inr {z : P₂.N} (hz : z ∉ range G.seam₂) :
    ∃ w, G.outer w = Sum.inr z ∧ P.incl w = (G.fold ∘ Sum.inr) (P₂.incl z) := by
  obtain ⟨-, -, hrange, hincl, -⟩ := G.outer_spec
  obtain ⟨w, hw⟩ := hrange.symm.subset (Or.inr (mem_image_of_mem Sum.inr hz))
  refine ⟨w, hw, ?_⟩
  rw [hincl, hw]
  rfl

/-- The part `∂₁M₁` lies over `∂₁M`. -/
theorem fold_inl_mem_aPart : ∀ z ∈ P₁.aPart, (G.fold ∘ Sum.inl) (P₁.incl z) ∈ P.incl '' P.aPart := by
  intro z hz
  obtain ⟨w, hw, hwi⟩ := G.exists_outer_eq_inl fun h => G.seam₁_spec.2.2.2.2 h hz
  refine ⟨w, ?_, hwi⟩
  rw [G.outer_spec.2.2.2.2, mem_preimage, hw]
  exact Or.inl (mem_image_of_mem _ hz)

/-- The part `∂₂M₁` off the seam lies over `∂₂M`. -/
theorem fold_inl_mem_bPart : ∀ z ∈ P₁.bPart \ range G.seam₁,
    (G.fold ∘ Sum.inl) (P₁.incl z) ∈ P.incl '' P.bPart := by
  rintro z ⟨hz, hzs⟩
  obtain ⟨w, hw, hwi⟩ := G.exists_outer_eq_inl hzs
  refine ⟨w, fun hwa => ?_, hwi⟩
  rw [G.outer_spec.2.2.2.2, mem_preimage, hw] at hwa
  rcases hwa with ⟨z', hz', he⟩ | ⟨z', -, he⟩
  · exact hz (Sum.inl_injective he ▸ hz')
  · exact absurd he (by simp)

/-- The part `∂₁M₂` off the seam lies over `∂₁M`. -/
theorem fold_inr_mem_aPart : ∀ z ∈ P₂.aPart \ range G.seam₂,
    (G.fold ∘ Sum.inr) (P₂.incl z) ∈ P.incl '' P.aPart := by
  rintro z ⟨hz, hzs⟩
  obtain ⟨w, hw, hwi⟩ := G.exists_outer_eq_inr hzs
  refine ⟨w, ?_, hwi⟩
  rw [G.outer_spec.2.2.2.2, mem_preimage, hw]
  exact Or.inr (mem_image_of_mem _ hz)

/-- The part `∂₂M₂` lies over `∂₂M`. -/
theorem fold_inr_mem_bPart : ∀ z ∈ P₂.bPart, (G.fold ∘ Sum.inr) (P₂.incl z) ∈ P.incl '' P.bPart := by
  intro z hz
  obtain ⟨w, hw, hwi⟩ := G.exists_outer_eq_inr fun h => hz (G.seam₂_spec.2.2.2.2 h)
  refine ⟨w, fun hwa => ?_, hwi⟩
  rw [G.outer_spec.2.2.2.2, mem_preimage, hw] at hwa
  rcases hwa with ⟨z', -, he⟩ | ⟨z', hz', he⟩
  · exact absurd he (by simp)
  · exact hz (Sum.inr_injective he ▸ hz')

/-- **Restriction to the first piece** of closed forms relative to `∂₁M` and of their classes. -/
theorem exists_restrictionA (p : ℕ) :
    ∃ (res : P.closedA p →ₗ[ℝ] P₁.closedA p) (r : P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p),
      (∀ α, (res α).1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1) ∧
        ∀ α, r (P.classA p α) = P₁.classA p (res α) :=
  exists_relativePullback P₁.smooth_incl P₁.incl_spec.2.1 P₁.incl_spec.2.2
    P₁.incl_spec.1.injective P₁.isClopen_aPart.isOpen P.smooth_incl P.incl_spec.2.1.subset
    P.incl_spec.2.2 G.contMDiff_fold_inl G.fold_inl_mem_aPart P.isClopen_aPart.isOpen p

/-- **Restriction to the second piece** of closed forms relative to `∂₂M` and of their classes. -/
theorem exists_restrictionB (q : ℕ) :
    ∃ (res : P.closedB q →ₗ[ℝ] P₂.closedB q) (r : P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q),
      (∀ β, (res β).1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1) ∧
        ∀ β, r (P.classB q β) = P₂.classB q (res β) :=
  exists_relativePullback P₂.smooth_incl P₂.incl_spec.2.1 P₂.incl_spec.2.2
    P₂.incl_spec.1.injective P₂.isClopen_aPart.compl.isOpen P.smooth_incl P.incl_spec.2.1.subset
    P.incl_spec.2.2 G.contMDiff_fold_inr G.fold_inr_mem_bPart P.isClopen_aPart.compl.isOpen q

variable {p q : ℕ}

/-- A form relative to `∂₁M` restricts to the second piece with vanishing pull-back to the outer
part of `∂₁M₂`. -/
theorem pullback_inr_aPart_eq_zero
    {α : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hα : α ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p) {z : P₂.N}
    (hz : z ∈ P₂.aPart) (hzs : z ∉ range G.seam₂) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl
      (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α) z = 0 :=
  (pullback_mem_relativeForms P₂.smooth_incl P₂.incl_spec.2.1 P₂.incl_spec.2.2
    P₂.incl_spec.1.injective (P₂.isClopen_aPart.diff G.seam₂_spec.2.2.2.1).isOpen P.smooth_incl
    P.incl_spec.2.1.subset P.incl_spec.2.2 G.contMDiff_fold_inr G.fold_inr_mem_aPart hα).2 z
    ⟨hz, hzs⟩

/-- A form relative to `∂₂M` restricts to the first piece with vanishing pull-back to the outer
part of `∂₂M₁`. -/
theorem pullback_inl_bPart_eq_zero
    {β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hβ : β ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q) {z : P₁.N}
    (hz : z ∈ P₁.bPart) (hzs : z ∉ range G.seam₁) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl
      (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β) z = 0 :=
  (pullback_mem_relativeForms P₁.smooth_incl P₁.incl_spec.2.1 P₁.incl_spec.2.2
    P₁.incl_spec.1.injective (P₁.isClopen_aPart.compl.diff G.seam₁_spec.2.2.2.1).isOpen
    P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 G.contMDiff_fold_inl G.fold_inl_mem_bPart
    hβ).2 z ⟨hz, hzs⟩

/-- On the seam the restriction to the first piece is the restriction to the seam. -/
theorem pullback_seam₁ (α : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁)
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α) =
      pullback (𝓡 n) (𝓡∂ (n + 1)) G.seam α := by
  rw [← pullback_comp (G.contMDiff_fold_inl.mdifferentiable (by simp))
    (G.contMDiff_incl_seam₁.mdifferentiable (by simp)), G.fold_comp_seam₁]

/-- On the seam the restriction to the second piece is the restriction to the seam. -/
theorem pullback_seam₂ (α : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂)
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α) =
      pullback (𝓡 n) (𝓡∂ (n + 1)) G.seam α := by
  rw [← pullback_comp (G.contMDiff_fold_inr.mdifferentiable (by simp))
    (G.contMDiff_incl_seam₂.mdifferentiable (by simp)), G.fold_comp_seam₂]

/-- **An integral over the glued manifold** is the sum of those over the pieces. -/
theorem wedgeIntegral_eq_add {β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {α : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡∂ (n + 1)) β) (hα : IsSmoothForm (𝓡∂ (n + 1)) α) :
    P.wedgeIntegral β α =
      P₁.wedgeIntegral (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β)
          (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α) +
        P₂.wedgeIntegral (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β)
          (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α) := by
  have hs := WedgeAlgebra.isSmoothForm_wedgeForms hβ hα
  have hfd : MDifferentiable (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) G.fold :=
    G.contMDiff_fold.mdifferentiable (by simp)
  rw [PolarisedManifold.wedgeIntegral, ← G.isCutAlong.integral_pullback
    (o' := P₁.orientation.sum P₂.orientation) (fun x _ => G.preserves_fold x) hs,
    integral_sum_pullback _ _ (hs.pullback G.contMDiff_fold).continuousInCharts,
    ← pullback_comp hfd (ContMDiff.inl.mdifferentiable (n := ∞) (by simp)),
    ← pullback_comp hfd (ContMDiff.inr.mdifferentiable (n := ∞) (by simp)),
    WedgeAlgebra.pullback_wedgeForms, WedgeAlgebra.pullback_wedgeForms]
  rfl

/-- **Stokes' theorem on the first piece** for a product vanishing on the outer boundary. -/
theorem stokes_seam₁ (hpq : q + p = n)
    {a : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {b : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (hb : IsSmoothForm (𝓡∂ (n + 1)) b)
    (h0 : ∀ z ∉ range G.seam₁, pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl a z = 0 ∨
      pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl b z = 0) :
    integral (𝓡 n) G.seamOrientation
        (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) a)
          (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) b)) =
      P₁.wedgeIntegral (Manifold.extDeriv (𝓡∂ (n + 1)) a) b +
        (-1 : ℝ) ^ q * P₁.wedgeIntegral a (Manifold.extDeriv (𝓡∂ (n + 1)) b) := by
  have hd := P₁.smooth_incl.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hsd := G.seam₁_spec.1.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [PolarisedManifold.wedgeIntegral, PolarisedManifold.wedgeIntegral,
    ← P₁.isBoundary.integral_wedge_pullback P₁.smooth_incl hpq ha hb,
    integral_eq_of_preserves_range G.seam₁_spec.1 G.seam₁_spec.2.1.injective G.seam₁_spec.2.2.1
      (WedgeAlgebra.isSmoothForm_wedgeForms (ha.pullback P₁.smooth_incl)
        (hb.pullback P₁.smooth_incl))
      (fun z hz => (h0 z hz).elim BoundaryKernel.wedgeForms_eq_zero_left
        BoundaryKernel.wedgeForms_eq_zero_right),
    WedgeAlgebra.pullback_wedgeForms, ← pullback_comp hd hsd, ← pullback_comp hd hsd]

/-- **Stokes' theorem on the second piece** for a product vanishing on the outer boundary. -/
theorem stokes_seam₂ (hpq : q + p = n)
    {a : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {b : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (hb : IsSmoothForm (𝓡∂ (n + 1)) b)
    (h0 : ∀ z ∉ range G.seam₂, pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl a z = 0 ∨
      pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl b z = 0) :
    integral (𝓡 n) G.seamOrientation
        (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) a)
          (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) b)) =
      -(P₂.wedgeIntegral (Manifold.extDeriv (𝓡∂ (n + 1)) a) b +
        (-1 : ℝ) ^ q * P₂.wedgeIntegral a (Manifold.extDeriv (𝓡∂ (n + 1)) b)) := by
  have hd := P₂.smooth_incl.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hsd := G.seam₂_spec.1.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [PolarisedManifold.wedgeIntegral, PolarisedManifold.wedgeIntegral,
    ← P₂.isBoundary.integral_wedge_pullback P₂.smooth_incl hpq ha hb,
    integral_eq_neg_of_reverses_range G.seam₂_spec.1 G.seam₂_spec.2.1.injective G.seam₂_spec.2.2.1
      (WedgeAlgebra.isSmoothForm_wedgeForms (ha.pullback P₂.smooth_incl)
        (hb.pullback P₂.smooth_incl))
      (fun z hz => (h0 z hz).elim BoundaryKernel.wedgeForms_eq_zero_left
        BoundaryKernel.wedgeForms_eq_zero_right),
    WedgeAlgebra.pullback_wedgeForms, ← pullback_comp hd hsd, ← pullback_comp hd hsd, neg_neg]

end BVBFV.BoundaryGluing
