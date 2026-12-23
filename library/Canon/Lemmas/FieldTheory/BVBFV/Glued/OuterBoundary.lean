/-
Forms on the boundaries of the pieces as forms on the boundary of the glued manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.KernelTerm
import Canon.Lemmas.FieldTheory.BVBFV.Glued.OuterIntegral
import Canon.Lemmas.Manifold.Integral.ProductTransfer
import Canon.Lemmas.Manifold.SumForm

/-!
# The outer boundary of a gluing

The boundary of the glued manifold lies in those of the pieces preserving orientation, so linear
and quadratic terms given by forms on those are terms given by forms on it.

## Main results

* `BVBFV.BoundaryGluing.exists_outerForm`: forms on the two pieces.
* `BVBFV.BoundaryGluing.exists_outerKernel`: forms on pairs of points of the pieces.
-/

open scoped Manifold ContDiff
open Manifold Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- **Linear terms of the pieces are linear terms of the glued boundary.** -/
theorem exists_outerForm {e : ℕ} {θ₁ : (x : P₁.N) → TangentSpace (𝓡 n) x [⋀^Fin e]→L[ℝ] ℝ}
    {θ₂ : (x : P₂.N) → TangentSpace (𝓡 n) x [⋀^Fin e]→L[ℝ] ℝ} (hθ₁ : IsSmoothForm (𝓡 n) θ₁)
    (hθ₂ : IsSmoothForm (𝓡 n) θ₂) :
    ∃ γ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin e]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) γ ∧
      (∀ w, (∀ y, G.outer w = Sum.inl y → θ₁ y = 0) → (∀ y, G.outer w = Sum.inr y → θ₂ y = 0) →
        γ w = 0) ∧
      ∀ (s : Set P.N) (p : ℕ) (β : formsOn P s p),
        boundaryWedgeIntegral β.1 γ =
            boundaryWedgeIntegral (pullback (𝓡 n) (𝓡 n) Sum.inl (G.outerExtension s p β)) θ₁ +
              boundaryWedgeIntegral (pullback (𝓡 n) (𝓡 n) Sum.inr (G.outerExtension s p β)) θ₂ ∧
          boundaryWedgeIntegral γ β.1 =
            boundaryWedgeIntegral θ₁ (pullback (𝓡 n) (𝓡 n) Sum.inl (G.outerExtension s p β)) +
              boundaryWedgeIntegral θ₂ (pullback (𝓡 n) (𝓡 n) Sum.inr (G.outerExtension s p β)) := by
  obtain ⟨Θ, hΘ, hl, hr⟩ := exists_sum_form hθ₁ hθ₂
  refine ⟨pullback (𝓡 n) (𝓡 n) G.outer Θ, hΘ.pullback G.outer_spec.1, fun w h₁ h₂ => ?_,
    fun s p β => ?_⟩
  · refine BoundaryKernel.pullback_eq_zero_apply ?_
    ext v
    rcases hy : G.outer w with y | y
    · rw [← pullback_inl_apply Θ y v, hl, h₁ y hy]
      rfl
    · rw [← pullback_inr_apply Θ y v, hr, h₂ y hy]
      rfl
  obtain ⟨hη, hη0, hpb⟩ := G.outerExtension_spec β
  constructor
  · rw [boundaryWedgeIntegral, ← hpb, ← WedgeAlgebra.pullback_wedgeForms,
      ← integral_eq_pullback_of_injective G.outer_spec.1 G.outer_spec.2.1 G.preserves_outer
        (WedgeAlgebra.isSmoothForm_wedgeForms hη hΘ)
        (fun y hy => BoundaryKernel.wedgeForms_eq_zero_left (hη0 y hy)),
      integral_sum_pullback _ _
        ((WedgeAlgebra.isSmoothForm_wedgeForms hη hΘ).continuousInCharts _),
      WedgeAlgebra.pullback_wedgeForms, WedgeAlgebra.pullback_wedgeForms, hl, hr]
    rfl
  · rw [boundaryWedgeIntegral, ← hpb, ← WedgeAlgebra.pullback_wedgeForms,
      ← integral_eq_pullback_of_injective G.outer_spec.1 G.outer_spec.2.1 G.preserves_outer
        (WedgeAlgebra.isSmoothForm_wedgeForms hΘ hη)
        (fun y hy => BoundaryKernel.wedgeForms_eq_zero_right (hη0 y hy)),
      integral_sum_pullback _ _
        ((WedgeAlgebra.isSmoothForm_wedgeForms hΘ hη).continuousInCharts _),
      WedgeAlgebra.pullback_wedgeForms, WedgeAlgebra.pullback_wedgeForms, hl, hr]
    rfl

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X] [T2Space X] [CompactSpace X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- **Quadratic terms of parts of the boundaries of the pieces are quadratic terms of the glued
boundary.** -/
theorem exists_outerKernel {oX : Manifold.Orientation (𝓡 n) X}
    {oY : Manifold.Orientation (𝓡 n) Y} {ι : X → P₁.N ⊕ P₂.N} {κ : Y → P₁.N ⊕ P₂.N}
    (hι : ContMDiff (𝓡 n) (𝓡 n) ∞ ι) (hκ : ContMDiff (𝓡 n) (𝓡 n) ∞ κ) (hιi : Injective ι)
    (hκi : Injective κ) (hιo : oX.Preserves (P₁.boundaryOrientation.sum P₂.boundaryOrientation) ι)
    (hκo : oY.Preserves (P₁.boundaryOrientation.sum P₂.boundaryOrientation) κ) {e : ℕ}
    {K : (z : X × Y) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ}
    (hK : IsSmoothForm ((𝓡 n).prod (𝓡 n)) K)
    (hK0 : ∀ w₁ w₂ x y, G.outer w₁ = ι x → G.outer w₂ = κ y → w₁ ∈ P.aPart ∨ w₂ ∈ P.bPart →
      K (x, y) = 0) :
    ∃ k : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ,
      IsSmoothForm ((𝓡 n).prod (𝓡 n)) k ∧
      (∀ z : P.N × P.N, z.1 ∈ P.aPart ∨ z.2 ∈ P.bPart → k z = 0) ∧
      ∀ (s t : Set P.N) (p q : ℕ) (β : formsOn P s p) (α : formsOn P t q),
        pairIntegral k β.1 α.1 = integral ((𝓡 n).prod (𝓡 n)) (oX.prod oY)
          (wedgeForms (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst
              (pullback (𝓡 n) (𝓡 n) ι (G.outerExtension s p β)))
            (wedgeForms K (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd
              (pullback (𝓡 n) (𝓡 n) κ (G.outerExtension t q α))))) := by
  have hpres := Orientation.Preserves.prodMap hιo hκo (hι.mdifferentiable (by simp))
    (hκ.mdifferentiable (by simp))
  obtain ⟨K', hK', hK'0, hK'K⟩ := exists_isSmoothForm_pullback_eq_of_injective
    (hι.prodMap hκ) (hιi.prodMap hκi) (fun z => by
      obtain ⟨A, hA, -⟩ := hpres z
      rw [show ⇑(mfderiv ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) (Prod.map ι κ) z) = ⇑A from
        funext fun v => (hA v).symm]
      exact A.bijective)
    (isCompact_range (hι.prodMap hκ).continuous).isClosed hK
  refine ⟨pullback ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) (Prod.map G.outer G.outer) K',
    hK'.pullback (G.outer_spec.1.prodMap G.outer_spec.1), fun z hz => ?_,
    fun s t p q β α => ?_⟩
  · refine BoundaryKernel.pullback_eq_zero_apply ?_
    by_cases hr : Prod.map G.outer G.outer z ∈ range (Prod.map ι κ)
    · obtain ⟨⟨x, y⟩, hxy⟩ := hr
      rw [← hxy]
      refine eq_zero_of_preservesAt_of_pullback (hpres (x, y)) ?_
      rw [hK'K]
      exact hK0 z.1 z.2 x y (congrArg Prod.fst hxy).symm (congrArg Prod.snd hxy).symm hz
    · exact hK'0 _ hr
  obtain ⟨hβ, hβ0, hβe⟩ := G.outerExtension_spec β
  obtain ⟨hα, hα0, hαe⟩ := G.outerExtension_spec α
  calc pairIntegral _ β.1 α.1 = integral ((𝓡 n).prod (𝓡 n))
        ((P₁.boundaryOrientation.sum P₂.boundaryOrientation).prod
          (P₁.boundaryOrientation.sum P₂.boundaryOrientation))
        (wedgeForms (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst (G.outerExtension s p β))
          (wedgeForms K' (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd (G.outerExtension t q α)))) := by
        rw [integral_wedge_prodMap G.outer_spec.1 G.outer_spec.1 G.outer_spec.2.1 G.outer_spec.2.1
          G.preserves_outer G.preserves_outer hβ hK' hα fun z hz => ?_, hβe, hαe]
        · rfl
        · by_cases h : z.1 ∈ range G.outer
          · refine Or.inr (Or.inr (hα0 _ fun h' => hz ?_))
            obtain ⟨w₁, h₁⟩ := h
            obtain ⟨w₂, h₂⟩ := h'
            exact ⟨(w₁, w₂), Prod.ext h₁ h₂⟩
          · exact Or.inl (hβ0 _ h)
    _ = _ := by
        rw [integral_wedge_prodMap hι hκ hιi hκi hιo hκo hβ hK' hα
          fun z hz => Or.inr (Or.inl (hK'0 z hz)), hK'K]

end BVBFV.BoundaryGluing
