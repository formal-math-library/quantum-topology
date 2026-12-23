/-
Fields on the seam of a gluing and the forms that represent the action against them.
-/
import Canon.FieldTheory.BVBFV.GluedState
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.BoundaryKernel
import Canon.Lemmas.FieldTheory.BVBFV.State.Action
import Canon.Lemmas.Manifold.DifferentialForm.EmbeddedExtension
import Canon.Lemmas.Manifold.Integral.BoundaryParts
import Canon.Lemmas.Manifold.Integral.WedgeNondegenerate
import Canon.Lemmas.Manifold.ProductForm.FibreIntegral

/-!
# Seam fields

The integral over the seam pairs the fields on the seam of the first piece with those on the seam
of the second, and only zero pairs to zero with all fields of the first piece.  As a function of a
`𝔹`-field on the seam, the action of the first piece against any entry is this pairing with one
field of the second piece.

## Main definitions and results

* `BVBFV.BoundaryGluing.seamPairing`: the pairing, bilinear.
* `BVBFV.BoundaryGluing.eq_zero_of_forall_seamIntegral_eq_zero`: it is nondegenerate.
* `BVBFV.BoundaryGluing.exists_seamPartner`: the field representing the action.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- The seam of the first piece has invertible differentials. -/
theorem bijective_mfderiv_seam₁ (s : G.S) : Bijective (mfderiv (𝓡 n) (𝓡 n) G.seam₁ s) := by
  obtain ⟨A, hA, -⟩ := G.seam₁_spec.2.2.1 s
  rw [show ⇑(mfderiv (𝓡 n) (𝓡 n) G.seam₁ s) = ⇑A from funext fun v => (hA v).symm]
  exact A.bijective

/-- The seam of the second piece has invertible differentials. -/
theorem bijective_mfderiv_seam₂ (s : G.S) : Bijective (mfderiv (𝓡 n) (𝓡 n) G.seam₂ s) := by
  obtain ⟨A, hA, -⟩ := G.seam₂_spec.2.2.1 s
  rw [show ⇑(mfderiv (𝓡 n) (𝓡 n) G.seam₂ s) = ⇑A from funext fun v => (hA v).symm]
  exact A.bijective

/-- Every smooth form on the seam is the restriction of a field on the seam of the first piece. -/
theorem exists_formsOn_seam₁ {q : ℕ} {κ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin q]→L[ℝ] ℝ}
    (hκ : IsSmoothForm (𝓡 n) κ) :
    ∃ β : formsOn P₁ (range G.seam₁) q, pullback (𝓡 n) (𝓡 n) G.seam₁ β.1 = κ := by
  obtain ⟨η, hη, h₀, hpb⟩ := exists_isSmoothForm_pullback_eq_of_injective G.seam₁_spec.1
    G.seam₁_spec.2.1.injective G.bijective_mfderiv_seam₁ G.seam₁_spec.2.2.2.1.isClosed hκ
  exact ⟨⟨η, hη, h₀⟩, hpb⟩

/-- Every smooth form on the seam is the restriction of a field on the seam of the second piece. -/
theorem exists_formsOn_seam₂ {q : ℕ} {κ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin q]→L[ℝ] ℝ}
    (hκ : IsSmoothForm (𝓡 n) κ) :
    ∃ J : formsOn P₂ (range G.seam₂) q, pullback (𝓡 n) (𝓡 n) G.seam₂ J.1 = κ := by
  obtain ⟨η, hη, h₀, hpb⟩ := exists_isSmoothForm_pullback_eq_of_injective G.seam₂_spec.1
    G.seam₂_spec.2.1.injective G.bijective_mfderiv_seam₂ G.seam₂_spec.2.2.2.1.isClosed hκ
  exact ⟨⟨η, hη, h₀⟩, hpb⟩

/-- The seam integral as a bilinear map on complementary degrees. -/
def seamPairing (q : Fin (n + 1)) : formsOn P₁ (range G.seam₁) (q : ℕ) →ₗ[ℝ]
    formsOn P₂ (range G.seam₂) (n - (q : ℕ)) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (seamIntegral G)
    (fun β β' J => by
      show integral _ _ (wedgeForms (pullback _ _ _ (β.1 + β'.1)) _) = _
      rw [pullback_add]
      exact integral_wedgeForms_add_left _ (β.2.1.pullback G.seam₁_spec.1)
        (β'.2.1.pullback G.seam₁_spec.1) (J.2.1.pullback G.seam₂_spec.1))
    (fun c β J => by
      show integral _ _ (wedgeForms (pullback _ _ _ (c • β.1)) _) = c • seamIntegral G β J
      rw [pullback_smul, integral_wedgeForms_smul_left, smul_eq_mul]
      rfl)
    (fun β J J' => by
      show integral _ _ (wedgeForms _ (pullback _ _ _ (J.1 + J'.1))) = _
      rw [pullback_add]
      exact integral_wedgeForms_add_right _ (β.2.1.pullback G.seam₁_spec.1)
        (J.2.1.pullback G.seam₂_spec.1) (J'.2.1.pullback G.seam₂_spec.1))
    (fun c β J => by
      show integral _ _ (wedgeForms _ (pullback _ _ _ (c • J.1))) = c • seamIntegral G β J
      rw [pullback_smul, integral_wedgeForms_smul_right, smul_eq_mul]
      rfl)

/-- The value of the pairing. -/
theorem seamPairing_apply (q : Fin (n + 1)) (β : formsOn P₁ (range G.seam₁) (q : ℕ))
    (J : formsOn P₂ (range G.seam₂) (n - (q : ℕ))) :
    G.seamPairing q β J = seamIntegral G β J :=
  rfl

/-- Only zero pairs to zero with all fields on the seam of the first piece. -/
theorem eq_zero_of_forall_seamIntegral_eq_zero {q r : ℕ} (hqr : q + r = n)
    (J : formsOn P₂ (range G.seam₂) r)
    (h : ∀ β : formsOn P₁ (range G.seam₁) q, seamIntegral G β J = 0) : J = 0 := by
  have h0 : pullback (𝓡 n) (𝓡 n) G.seam₂ J.1 = 0 :=
    eq_zero_of_forall_integral_wedge_eq_zero G.seamOrientation hqr (J.2.1.pullback G.seam₂_spec.1)
      fun κ hκ => by
        obtain ⟨β, hβ⟩ := G.exists_formsOn_seam₁ hκ
        rw [← hβ]
        exact h β
  refine Subtype.ext (eq_of_pullback_eq_of_eq_zero (fun s => (G.bijective_mfderiv_seam₂ s).2)
    J.2.2 (fun _ _ => rfl) (h0.trans ?_))
  funext s
  ext v
  rfl

/-- A smooth form on the boundary of the first piece integrates against seam fields as a field on
the seam of the second piece. -/
theorem exists_seamIntegral_eq {q r : ℕ} {θ : (y : P₁.N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡 n) θ) :
    ∃ J : formsOn P₂ (range G.seam₂) r, ∀ β : formsOn P₁ (range G.seam₁) q,
      boundaryWedgeIntegral β.1 θ = seamIntegral G β J := by
  obtain ⟨J, hJ⟩ := G.exists_formsOn_seam₂ (hθ.pullback G.seam₁_spec.1)
  refine ⟨J, fun β => ?_⟩
  rw [boundaryWedgeIntegral, seamIntegral, hJ, ← WedgeAlgebra.pullback_wedgeForms]
  exact integral_eq_of_preserves_range G.seam₁_spec.1 G.seam₁_spec.2.1.injective
    G.seam₁_spec.2.2.1 (WedgeAlgebra.isSmoothForm_wedgeForms β.2.1 hθ)
    fun y hy => BoundaryKernel.wedgeForms_eq_zero_left (β.2.2 y hy)

variable (G₁ : GaugeFixing P₁)

omit G₁ in
/-- As a function of a `𝔹`-field, the action against an entry is the integral with one form on
the boundary. -/
theorem _root_.BVBFV.GaugeFixing.exists_boundaryWedgeIntegral_eq_bField {Q : PolarisedManifold n}
    (G₁ : GaugeFixing Q) (q : Fin (n + 1)) (y : (stateFields Q).Point) :
    ∃ θ : (x : Q.N) → TangentSpace (𝓡 n) x [⋀^Fin (n - (q : ℕ))]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 n) θ ∧ ∀ β : formsOn Q Q.bPart (q : ℕ),
        effectiveAction G₁ [⟨Sum.inr (Sum.inr (q : ℕ)), β⟩, y] = boundaryWedgeIntegral β.1 θ := by
  have hn : (q : ℕ) ≤ n := Nat.lt_succ_iff.1 q.2
  have hq : (q : ℕ) + (n - q) = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hzero : ∀ β : formsOn Q Q.bPart (q : ℕ), boundaryWedgeIntegral β.1
      (0 : (x : Q.N) → TangentSpace (𝓡 n) x [⋀^Fin (n - (q : ℕ))]→L[ℝ] ℝ) = 0 := fun β => by
    rw [boundaryWedgeIntegral, ← zero_smul ℝ
      (0 : (x : Q.N) → TangentSpace (𝓡 n) x [⋀^Fin (n - (q : ℕ))]→L[ℝ] ℝ),
      integral_wedgeForms_smul_right, zero_mul]
  have hscale : ∀ (β : formsOn Q Q.bPart (q : ℕ)) {r : ℕ} (hr : r = n - (q : ℕ)) (c : ℝ)
      (θ : (x : Q.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ),
      boundaryWedgeIntegral β.1 (c • castForm hr θ) = c * boundaryWedgeIntegral β.1 θ :=
    fun β r hr c θ => by
      subst hr
      rw [boundaryWedgeIntegral, boundaryWedgeIntegral, integral_wedgeForms_smul_right]
      rfl
  obtain ⟨i, v⟩ := y
  rcases i with g | (r | r)
  · obtain ⟨g⟩ := g
    by_cases h : ((n - (q : ℕ) : ℕ) : ℤ) = 1 - g
    · refine ⟨((-1 : ℝ) ^ n * (-1) ^ ((q : ℕ) * (1 + (n - (q : ℕ))))) •
        castForm rfl (pullback (𝓡 n) (𝓡∂ (n + 1)) Q.incl (G₁.repA _ (v.1 ⟨_, h⟩)).1.1),
        ((G₁.repA _ (v.1 ⟨_, h⟩)).1.2.1.pullback Q.smooth_incl).const_smul _, fun β => ?_⟩
      rw [hscale β rfl]
      show orderedAction G₁ _ _ + _ * 0 = _
      rw [mul_zero, add_zero]
      exact finsum_eq_single _ (⟨_, h⟩ : {k : ℕ // (k : ℤ) = 1 - g}) fun k hk =>
        absurd (Subtype.ext (Nat.cast_injective (k.2.trans h.symm))) hk
    · refine ⟨0, isSmoothForm_zero, fun β => (hzero β).symm ▸ ?_⟩
      show orderedAction G₁ _ _ + _ * 0 = _
      rw [mul_zero, add_zero]
      refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
      have hk : (q : ℕ) + k.1 ≠ finrank ℝ (EuclideanSpace ℝ (Fin n)) := fun hh => h <| by
        rw [← k.2]
        rw [finrank_euclideanSpace_fin] at hh
        omega
      show (-1 : ℝ) ^ n * (-1) ^ ((q : ℕ) * (1 + k.1)) * boundaryWedgeIntegral _ _ = 0
      rw [boundaryWedgeIntegral, integral, dif_neg hk, mul_zero]
  · by_cases h : (q : ℕ) + r = n
    · have hΘ : IsSmoothForm ((𝓡 n).prod (𝓡 n))
          (wedgeForms (boundaryPart G₁.propagator)
            (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd v.1)) :=
        WedgeAlgebra.isSmoothForm_wedgeForms G₁.isPropagator.isSmoothForm_boundaryPart
          (v.2.1.pullback contMDiff_snd)
      obtain ⟨γ, hγ, hint⟩ := exists_integral_fst_wedge_eq Q.boundaryOrientation
        Q.boundaryOrientation (q := n - (q : ℕ)) hq
        (show n - (q : ℕ) + finrank ℝ (EuclideanSpace ℝ (Fin n)) = n + r by
          rw [finrank_euclideanSpace_fin]; omega) hΘ
      refine ⟨((-1 : ℝ) ^ (n + 1) * (-1) ^ (((q : ℕ) + n) * (1 + r))) • castForm rfl γ,
        hγ.const_smul _, fun β => ?_⟩
      rw [hscale β rfl]
      show orderedAction G₁ _ _ + _ * 0 = _
      rw [mul_zero, add_zero]
      show _ * boundaryKernelIntegral G₁.propagator β.1 v.1 = _
      rw [boundaryKernelIntegral_eq_boundaryPart _ (fun y hy => β.2.2 y fun hr => hr hy) v.2.2,
        hint _ β.2.1]
      rfl
    · refine ⟨0, isSmoothForm_zero, fun β => (hzero β).symm ▸ ?_⟩
      show orderedAction G₁ _ _ + _ * 0 = _
      rw [mul_zero, add_zero]
      show _ * boundaryKernelIntegral G₁.propagator β.1 v.1 = _
      rw [boundaryKernelIntegral, integral, dif_neg, mul_zero]
      rw [finrank_prod, finrank_euclideanSpace_fin]
      omega
  · refine ⟨0, isSmoothForm_zero, fun β => (hzero β).symm ▸ ?_⟩
    show (0 : ℝ) + _ * 0 = 0
    rw [mul_zero, add_zero]

/-- **The seam partner**: the action against an entry is, on `𝔹`-fields of the seam, the seam
integral with one field on the seam of the second piece. -/
theorem exists_seamPartner (q : Fin (n + 1)) (y : (stateFields P₁).Point) :
    ∃ J : formsOn P₂ (range G.seam₂) (n - (q : ℕ)), ∀ β : formsOn P₁ (range G.seam₁) (q : ℕ),
      effectiveAction G₁ [seamFieldB G β, y] = seamIntegral G β J := by
  obtain ⟨θ, hθ, h⟩ := G₁.exists_boundaryWedgeIntegral_eq_bField q y
  obtain ⟨J, hJ⟩ := G.exists_seamIntegral_eq (q := (q : ℕ)) hθ
  exact ⟨J, fun β => (h (seamFieldB G β).2).trans (hJ β)⟩

end BVBFV.BoundaryGluing
