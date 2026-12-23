/-
The propagators of the two pieces joined along the seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.OuterBoundary
import Canon.Lemmas.FieldTheory.BVBFV.Glued.SeamResidual
import Canon.Lemmas.Manifold.Integral.ProdSwap
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.ProductForm.KernelComposition

/-!
# Kernels joined along the seam

The boundary kernel of a propagator against one field is the integral of the other with a form.
When the field of the second piece on the seam is the one which represents the kernel of the first
piece against `α`, the kernel of the second piece pairs `β` and `α` through the composite of the
two kernels over the seam.

## Main results

* `BVBFV.exists_kernelForm_first`: the first field fixed.
* `BVBFV.BoundaryGluing.exists_seamKernel`: the composite along the seam.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P) {p q : ℕ}

/-- The restricted propagator vanishes off pairs of a point of `∂₂M` and a point of `∂₁M`. -/
theorem boundaryPart_eq_zero {k : ℕ} (χ : P.PairForm k) {z : P.N × P.N}
    (hz : z.1 ∈ P.aPart ∨ z.2 ∉ P.aPart) : boundaryPart χ z = 0 :=
  if_neg fun h => hz.elim (fun ha => h.1 ha) fun ha => ha h.2

/-- **The kernel with its first field fixed** is the integral against a form. -/
theorem exists_kernelForm_first (hpq : p + q = n) (β : formsOn P P.bPart p) :
    ∃ Γ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) Γ ∧
      (∀ y ∉ P.aPart, Γ y = 0) ∧ ∀ α : formsOn P P.aPart q,
        boundaryKernelIntegral G.propagator β.1 α.1 = boundaryWedgeIntegral Γ α.1 := by
  set W := wedgeForms (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.fst : P.N × P.N → P.N) β.1)
    (boundaryPart G.propagator)
  have hW : IsSmoothForm ((𝓡 n).prod (𝓡 n)) W :=
    WedgeAlgebra.isSmoothForm_wedgeForms (β.2.1.pullback contMDiff_fst)
      G.isPropagator.isSmoothForm_boundaryPart
  have hs : ContMDiff ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (Prod.swap : P.N × P.N → P.N × P.N) := contMDiff_snd.prodMk contMDiff_fst
  have h : p + finrank ℝ (EuclideanSpace ℝ (Fin n)) = p + n := by
    rw [finrank_euclideanSpace_fin]
  have hΓ := isSmoothForm_fibreIntegral (hW.pullback hs) P.boundaryOrientation h
  refine ⟨(-1 : ℝ) ^ (n * (1 + q)) • fibreIntegral P.boundaryOrientation
      (pullback ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) Prod.swap W) h,
    hΓ.const_smul _, fun y hy => ?_, fun α => ?_⟩
  · rw [Pi.smul_apply, fibreIntegral_eq_zero _ h fun y' => BoundaryKernel.pullback_eq_zero_apply
      (BoundaryKernel.wedgeForms_eq_zero_right (boundaryPart_eq_zero _ (Or.inr hy))), smul_zero]
  have hα : IsSmoothForm ((𝓡 n).prod (𝓡 n))
      (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : P.N × P.N → P.N) α.1) :=
    α.2.1.pullback contMDiff_snd
  rw [boundaryKernelIntegral_eq_boundaryPart _ (formsOn_bPart_apply β) α.2.2,
    ← integral_wedgeForms_assoc, boundaryWedgeIntegral, integral_wedgeForms_smul_left,
    wedgeForms_comm W, integral_smul_form _ _ _ (by simp; omega), integral_castForm,
    wedgeForms_comm (fibreIntegral _ _ h) α.1, integral_smul_form _ _ _ (by simp; omega),
    integral_castForm,
    ← integral_fst_wedge_eq_fibreIntegral P.boundaryOrientation P.boundaryOrientation
      (by rw [finrank_euclideanSpace_fin]; omega) h (hW.pullback hs) α.2.1,
    show pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.fst : P.N × P.N → P.N) α.1 =
      pullback ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) Prod.swap
        (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : P.N × P.N → P.N) α.1) from
      pullback_comp mdifferentiable_snd (hs.mdifferentiable (by simp)) α.1,
    ← WedgeAlgebra.pullback_wedgeForms,
    integral_pullback_prod_swap P.boundaryOrientation P.boundaryOrientation
      (by simp) (by simp) (WedgeAlgebra.isSmoothForm_wedgeForms hα hW),
    finrank_euclideanSpace_fin, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  refine congrArg (· * _) (neg_one_pow_congr ?_)
  simp only [Nat.even_add, Nat.even_mul]
  tauto

namespace BoundaryGluing

variable {P₁ P₂ : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)

/-- **The kernels of the two pieces composed along the seam.** -/
theorem exists_seamKernel :
    ∃ K : (z : P₂.N × P₁.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ,
      IsSmoothForm ((𝓡 n).prod (𝓡 n)) K ∧
      (∀ x y, x ∈ P₂.aPart ∨ y ∉ P₁.aPart → K (x, y) = 0) ∧
      ∀ p q, p + q = n → ∀ (β : formsOn P₂ P₂.bPart p) (α : formsOn P₁ P₁.aPart q),
        ∃ J : formsOn P₂ (range G.seam₂) q,
          (∀ ψ : formsOn P₁ (range G.seam₁) p,
            boundaryKernelIntegral G₁.propagator ψ.1 α.1 =
              (-1 : ℝ) ^ (1 + n * (1 + q)) * seamIntegral G ψ J) ∧
          boundaryKernelIntegral G₂.propagator β.1 J.1 =
            integral ((𝓡 n).prod (𝓡 n)) (P₂.boundaryOrientation.prod P₁.boundaryOrientation)
              (wedgeForms (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst β.1)
                (wedgeForms K (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd α.1))) := by
  set A := pullback ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n))
    (Prod.map id G.seam₂ : P₂.N × G.S → P₂.N × P₂.N) (boundaryPart G₂.propagator)
  set B := pullback ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n))
    (Prod.map G.seam₁ id : G.S × P₁.N → P₁.N × P₁.N) (boundaryPart G₁.propagator)
  have hA : IsSmoothForm ((𝓡 n).prod (𝓡 n)) A :=
    G₂.isPropagator.isSmoothForm_boundaryPart.pullback (contMDiff_id.prodMap G.seam₂_spec.1)
  have hB : IsSmoothForm ((𝓡 n).prod (𝓡 n)) B :=
    G₁.isPropagator.isSmoothForm_boundaryPart.pullback (G.seam₁_spec.1.prodMap contMDiff_id)
  have hk : n + finrank ℝ (EuclideanSpace ℝ (Fin n)) = n + n := by
    rw [finrank_euclideanSpace_fin]
  refine ⟨composeKernels G.seamOrientation A B hk,
    isSmoothForm_composeKernels _ hA hB hk, fun x y hxy => composeKernels_eq_zero _ hk fun s =>
      hxy.imp (fun hx => BoundaryKernel.pullback_eq_zero_apply
          (boundaryPart_eq_zero _ (Or.inl hx)))
        fun hy => BoundaryKernel.pullback_eq_zero_apply (boundaryPart_eq_zero _ (Or.inr hy)),
    fun p q hpq β α => ?_⟩
  have hr : q + finrank ℝ (EuclideanSpace ℝ (Fin n)) = n + q := by
    rw [finrank_euclideanSpace_fin]; omega
  have hΦ : IsSmoothForm ((𝓡 n).prod (𝓡 n)) (wedgeForms (boundaryPart G₁.propagator)
      (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : P₁.N × P₁.N → P₁.N) α.1)) :=
    WedgeAlgebra.isSmoothForm_wedgeForms G₁.isPropagator.isSmoothForm_boundaryPart
      (α.2.1.pullback contMDiff_snd)
  set θ := fibreIntegral P₁.boundaryOrientation (wedgeForms (boundaryPart G₁.propagator)
    (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : P₁.N × P₁.N → P₁.N) α.1)) hr with hθdef
  have hθ : IsSmoothForm (𝓡 n) θ := isSmoothForm_fibreIntegral hΦ _ hr
  obtain ⟨J, hJ⟩ := G.exists_formsOn_seam₂
    ((hθ.pullback G.seam₁_spec.1).const_smul ((-1 : ℝ) ^ (1 + n * (1 + q))))
  refine ⟨J, fun ψ => ?_, ?_⟩
  · rw [boundaryKernelIntegral_eq_boundaryPart _
        (fun y hy => ψ.2.2 y fun h => G.seam₁_spec.2.2.2.2 h hy) α.2.2,
      integral_fst_wedge_eq_fibreIntegral P₁.boundaryOrientation P₁.boundaryOrientation
        (by rw [finrank_euclideanSpace_fin]; omega) hr hΦ ψ.2.1,
      ← hθdef, seamIntegral, hJ, integral_wedgeForms_smul_right, ← mul_assoc, ← pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, one_mul]
    exact G.boundaryWedgeIntegral_seam₁ ψ hθ
  have hs₂ : (-G.seamOrientation).Preserves P₂.boundaryOrientation G.seam₂ :=
    Orientation.neg_preserves_iff.2 G.seam₂_spec.2.2.1
  have hseam : pullback (𝓡 n) (𝓡 n) G.seam₁ θ = fibreIntegral P₁.boundaryOrientation
      (wedgeForms B (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : G.S × P₁.N → P₁.N) α.1))
      hr := by
    rw [hθdef, ← fibreIntegral_pullback_prodMap G.seam₁_spec.1 hΦ,
      WedgeAlgebra.pullback_wedgeForms, ← pullback_comp mdifferentiable_snd
        ((G.seam₁_spec.1.prodMap contMDiff_id).mdifferentiable (by simp))]
    rfl
  rw [boundaryKernelIntegral_eq_boundaryPart _ (formsOn_bPart_apply β)
      (fun y hy => J.2.2 y fun h => hy (G.seam₂_spec.2.2.2.2 h)),
    integral_wedge_prodMap contMDiff_id G.seam₂_spec.1 injective_id G.seam₂_spec.2.1.injective
      (Orientation.Preserves.id _) hs₂ β.2.1 G₂.isPropagator.isSmoothForm_boundaryPart J.2.1
      fun z hz => Or.inr (Or.inr (J.2.2 _ fun h => hz ?_)),
    pullback_id, hJ, hseam, Orientation.prod_neg, integral_orientation_neg, pullback_smul,
    wedgeForms_smul_right, integral_wedgeForms_smul_right,
    integral_composeKernels P₂.boundaryOrientation P₁.boundaryOrientation G.seamOrientation hA hB
      hk hr (by rw [finrank_euclideanSpace_fin]; omega) β.2.1 α.2.1,
    finrank_euclideanSpace_fin, ← mul_assoc, ← pow_add, ← neg_mul, neg_eq_neg_one_mul, ← pow_succ',
    Even.neg_one_pow ?_, one_mul]
  · simp only [Nat.even_add, Nat.even_mul, Nat.even_add_one]
    tauto
  · obtain ⟨s, hs⟩ := h
    exact ⟨(z.1, s), Prod.ext rfl hs⟩

end BoundaryGluing

end BVBFV
