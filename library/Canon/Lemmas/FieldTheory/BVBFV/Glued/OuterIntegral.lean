/-
Integrals over the boundary of a glued manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Restriction
import Canon.Lemmas.Manifold.Integral.SumBoundary
import Canon.Lemmas.Manifold.OutwardMap

/-!
# Integrals over the boundary of a glued manifold

The boundary of the glued manifold lies in those of the pieces preserving orientation, so an
integral over it against the restriction of a form on the manifold is the sum of the integrals
over the boundaries of the pieces, and closed fields have closed restrictions.

## Main results

* `BVBFV.BoundaryGluing.preserves_outer`: the orientation.
* `BVBFV.BoundaryGluing.boundaryWedgeIntegral_eq_add`: the integral.
* `BVBFV.BoundaryGluing.extDeriv_restrict_eq_zero`: restrictions of closed fields are closed.
-/

open scoped Manifold ContDiff
open Manifold Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- A boundary point of a piece off the seam gives the boundary orientation of the glued
manifold: the case of one piece. -/
theorem preservesAt_outer_of_eq {Q : PolarisedManifold n} {ι : Q.N → P₁.N ⊕ P₂.N}
    {f : Q.M → P.M} (hι : ∀ z v, mfderiv (𝓡 n) (𝓡 n) ι z v = v)
    (hιd : MDifferentiable (𝓡 n) (𝓡 n) ι)
    (ho : ∀ z, (P₁.boundaryOrientation.sum P₂.boundaryOrientation).toFun (ι z) =
      Q.boundaryOrientation.toFun z)
    (hcomp : (G.fold ∘ Sum.map P₁.incl P₂.incl) ∘ ι = f ∘ Q.incl)
    (hf : MDifferentiable (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f)
    (hfo : Q.orientation.Preserves P.orientation f) {w : P.N} {z : Q.N} (hw : G.outer w = ι z) :
    P.boundaryOrientation.PreservesAt (P₁.boundaryOrientation.sum P₂.boundaryOrientation)
      G.outer w := by
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) G.outer w
  let A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofBijective D.toLinearMap (G.bijective_mfderiv_outer w)
  have houter := G.outer_spec.1.mdifferentiable (by simp) w
  have hmap : MDifferentiable (𝓡 n) (𝓡∂ (n + 1)) (G.fold ∘ Sum.map P₁.incl P₂.incl) :=
    (G.contMDiff_fold.comp (P₁.smooth_incl.sumMap P₂.smooth_incl)).mdifferentiable (by simp)
  have hQ := Q.smooth_incl.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hxy : f (Q.incl z) = P.incl w := by
    rw [G.outer_spec.2.2.2.1, hw]
    exact (congrFun hcomp z).symm
  have hL : ∀ v, @id (EuclideanSpace ℝ (Fin (n + 1)))
      (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (Q.incl z)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Q.incl z v)) =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl w (A.symm v) := by
    intro v
    have e1 : mfderiv (𝓡 n) (𝓡∂ (n + 1)) (f ∘ Q.incl) z v =
        mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (Q.incl z)
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Q.incl z v) :=
      DFunLike.congr_fun (mfderiv_comp z (hf _) (hQ z)) v
    have e2 : mfderiv (𝓡 n) (𝓡∂ (n + 1)) (f ∘ Q.incl) z v =
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) (G.fold ∘ Sum.map P₁.incl P₂.incl) (ι z) v := by
      rw [← hcomp, mfderiv_comp z (hmap _) (hιd z)]
      exact congrArg _ (hι z v)
    have e3 : mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl w (A.symm v) =
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) (G.fold ∘ Sum.map P₁.incl P₂.incl) (ι z) v := by
      rw [show P.incl = (G.fold ∘ Sum.map P₁.incl P₂.incl) ∘ G.outer from
        funext G.outer_spec.2.2.2.1, mfderiv_comp w (hmap _) houter, ← hw]
      exact congrArg _ (A.apply_symm_apply v)
    exact (e1.symm.trans e2).trans e3.symm
  have h := Q.isBoundary.map_toFun_of_mfderiv_eq P.isBoundary hxy (hf _) (hfo _) A.symm hL
  refine ⟨A, fun _ => rfl, ?_⟩
  have key : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
      (P.boundaryOrientation.toFun w) = Q.boundaryOrientation.toFun z := by
    exact (congrArg (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A)
      h.symm).trans ((_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))
        A).apply_symm_apply _)
  rw [hw, ho, ← key]
  exact (congrArg (fun e => _root_.Orientation.reindex ℝ _ e _)
    (Equiv.ext fun i => Fin.ext rfl : finCongr A.finrank_eq = Equiv.refl _)).trans
    (DFunLike.congr_fun (_root_.Orientation.reindex_refl (R := ℝ) (M := _)) _)

/-- **The boundary of the glued manifold lies in those of the pieces preserving orientation.** -/
theorem preserves_outer : P.boundaryOrientation.Preserves
    (P₁.boundaryOrientation.sum P₂.boundaryOrientation) G.outer := fun w => by
  rcases h : G.outer w with z | z
  · refine G.preservesAt_outer_of_eq (ι := Sum.inl) (f := G.fold ∘ Sum.inl) (fun z v => ?_)
      (ContMDiff.inl.mdifferentiable (n := ∞) (by simp)) (fun _ => rfl) rfl
      (G.contMDiff_fold_inl.mdifferentiable (by simp)) ?_ h
    · exact DFunLike.congr_fun (mfderiv_sumInl (I := 𝓡 n) (M := P₁.N) (M' := P₂.N)
        (p := Sum.inl z)) v
    · exact fun x => (Orientation.preservesAt_comp_inl_iff _ _ _ _ x).2 (G.preserves_fold (Sum.inl x))
  · refine G.preservesAt_outer_of_eq (ι := Sum.inr) (f := G.fold ∘ Sum.inr) (fun z v => ?_)
      (ContMDiff.inr.mdifferentiable (n := ∞) (by simp)) (fun _ => rfl) rfl
      (G.contMDiff_fold_inr.mdifferentiable (by simp)) ?_ h
    · exact DFunLike.congr_fun (mfderiv_sumInr (I := 𝓡 n) (M := P₁.N) (M' := P₂.N)
        (q' := z)) v
    · exact fun x => (Orientation.preservesAt_comp_inr_iff _ _ _ _ x).2 (G.preserves_fold (Sum.inr x))

/-- **An integral over the boundary of the glued manifold** against the restriction of a form on
it is the sum of those over the boundaries of the pieces. -/
theorem boundaryWedgeIntegral_eq_add {s : Set P.N} {s₁ : Set P₁.N} {s₂ : Set P₂.N}
    (h₁ : ∀ w y, G.outer w = Sum.inl y → w ∈ s → y ∈ s₁)
    (h₂ : ∀ w y, G.outer w = Sum.inr y → w ∈ s → y ∈ s₂) {p q : ℕ} (ψ : formsOn P s p)
    {Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hΦ : IsSmoothForm (𝓡∂ (n + 1)) Φ) :
    boundaryWedgeIntegral ψ.1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ) =
      boundaryWedgeIntegral (G.restrictLeft h₁ p ψ).1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl
          (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) Φ)) +
        boundaryWedgeIntegral (G.restrictRight h₂ p ψ).1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl
          (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) Φ)) := by
  have hsum : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (G.fold ∘ Sum.map P₁.incl P₂.incl) :=
    G.contMDiff_fold.comp (P₁.smooth_incl.sumMap P₂.smooth_incl)
  have hd := hsum.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  set ψ' := G.outerExtension s p ψ
  set χ := pullback (𝓡 n) (𝓡∂ (n + 1)) (G.fold ∘ Sum.map P₁.incl P₂.incl) Φ
  have hs := WedgeAlgebra.isSmoothForm_wedgeForms (G.outerExtension_spec ψ).1 (hΦ.pullback hsum)
  have hl : pullback (𝓡 n) (𝓡 n) G.outer (wedgeForms ψ' χ) =
      wedgeForms ψ.1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ) := by
    rw [WedgeAlgebra.pullback_wedgeForms, (G.outerExtension_spec ψ).2.2,
      ← pullback_comp hd (G.outer_spec.1.mdifferentiable (by simp)),
      show P.incl = (G.fold ∘ Sum.map P₁.incl P₂.incl) ∘ G.outer from
        funext G.outer_spec.2.2.2.1]
  rw [boundaryWedgeIntegral, ← hl, ← integral_eq_of_preserves_range G.outer_spec.1
      G.outer_spec.2.1 G.preserves_outer hs
      (fun y hy => BoundaryKernel.wedgeForms_eq_zero_left ((G.outerExtension_spec ψ).2.1 y hy)),
    integral_sum_pullback _ _ hs.continuousInCharts, WedgeAlgebra.pullback_wedgeForms,
    WedgeAlgebra.pullback_wedgeForms,
    ← pullback_comp hd (ContMDiff.inl.mdifferentiable (n := ∞) (by simp)),
    ← pullback_comp hd (ContMDiff.inr.mdifferentiable (n := ∞) (by simp)),
    ← pullback_comp (G.contMDiff_fold_inl.mdifferentiable (by simp))
      (P₁.smooth_incl.mdifferentiable (by simp)),
    ← pullback_comp (G.contMDiff_fold_inr.mdifferentiable (by simp))
      (P₂.smooth_incl.mdifferentiable (by simp))]
  rfl

/-- The extension of a closed field to the boundaries of the pieces is closed. -/
theorem extDeriv_outerExtension_eq_zero {s : Set P.N} {p : ℕ} (ψ : formsOn P s p)
    (hψ : Manifold.extDeriv (𝓡 n) ψ.1 = 0) :
    Manifold.extDeriv (𝓡 n) (G.outerExtension s p ψ) = 0 := by
  refine eq_of_pullback_eq_of_eq_zero (fun z => (G.bijective_mfderiv_outer z).2) (fun y hy => ?_)
    (fun _ _ => rfl) ?_
  · rw [extDeriv_congr_of_eqOn (η' := 0) G.isClosed_range_outer.isOpen_compl
      (fun z hz => (G.outerExtension_spec ψ).2.1 z hz) hy]
    exact congrFun ((extDerivLinear (𝓡 n) (P₁.N ⊕ P₂.N) p).map_zero) _
  · rw [← extDeriv_pullback (G.outerExtension_spec ψ).1 G.outer_spec.1,
      (G.outerExtension_spec ψ).2.2, hψ, pullback_zero]

/-- **Restrictions of closed fields are closed.** -/
theorem extDeriv_restrict_eq_zero {s : Set P.N} {s₁ : Set P₁.N} {s₂ : Set P₂.N}
    (h₁ : ∀ w y, G.outer w = Sum.inl y → w ∈ s → y ∈ s₁)
    (h₂ : ∀ w y, G.outer w = Sum.inr y → w ∈ s → y ∈ s₂) {p : ℕ} (ψ : formsOn P s p)
    (hψ : Manifold.extDeriv (𝓡 n) ψ.1 = 0) :
    Manifold.extDeriv (𝓡 n) (G.restrictLeft h₁ p ψ).1 = 0 ∧
      Manifold.extDeriv (𝓡 n) (G.restrictRight h₂ p ψ).1 = 0 := by
  have hd := G.extDeriv_outerExtension_eq_zero ψ hψ
  refine ⟨(extDeriv_pullback (G.outerExtension_spec ψ).1 ContMDiff.inl).trans ?_,
    (extDeriv_pullback (G.outerExtension_spec ψ).1 ContMDiff.inr).trans ?_⟩ <;>
  rw [hd, pullback_zero]

end BVBFV.BoundaryGluing
