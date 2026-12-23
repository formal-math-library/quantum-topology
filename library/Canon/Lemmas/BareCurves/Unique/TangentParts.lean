/-
Tangent parts of vectors along a curve with boundary on a threefold.
-/
import Canon.Lemmas.BareCurves.Linear.NormalPlanes

/-!
# Tangent parts of vectors along a curve

Smooth complex projections to the tangent lines of a holomorphic curve, written as maps to the
tangent spaces of the surface, can be chosen such that the vectors of the threefold at the boundary
have tangent parts along the boundary.

## Main results

* `BareCurves.exists_tangentPart`: the projections.
* `BareCurves.isNormalProjection_of_tangentPart`: their complements are normal projections.
-/

open Filter Manifold Set SkeinCount SingularInstanton Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}

/-- The normal projection that belongs to the tangent parts `τ`. -/
theorem isNormalProjection_of_tangentPart (hu : IsBorderedCurve J i u)
    {τ : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hτ : ∀ w, IsSmoothAlong u w →
      ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ fun p => (⟨p, τ p (w p)⟩ : TangentBundle (𝓡∂ 2) S))
    (hτu : ∀ p v, τ p (curveDeriv u p v) = v)
    (hτJ : ∀ p e, τ p (structureAt J (u p) e) = turn (τ p e)) :
    IsNormalProjection J u fun p => .id ℝ E - (curveDeriv u p).comp (τ p) where
  isSmoothAlong w hw := by
    have h := contMDiff_field_add hw (contMDiff_field_smul (-1)
      (isSmoothAlong_curveDeriv hu.contMDiff (hτ w hw)))
    simp only [neg_one_smul, ← sub_eq_add_neg] at h
    exact h
  eq_zero_iff p x := by
    refine ⟨fun h => ⟨τ p x, (sub_eq_zero.1 h).symm⟩, ?_⟩
    rintro ⟨v, rfl⟩
    simp [hτu]
  apply_apply p x := by simp [hτu]
  map_structure p x := by simp [hτJ, hu.isHolomorphic]

/-- **Tangent parts.** Smooth complex projections to the tangent lines of the curve carry the
tangent vectors of the threefold to tangent vectors of the boundary. -/
theorem exists_tangentPart [FiniteDimensional ℝ E] [CompactSpace S] (hu : IsBorderedCurve J i u) :
    ∃ τ : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ w, IsSmoothAlong u w → ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
        fun p => (⟨p, τ p (w p)⟩ : TangentBundle (𝓡∂ 2) S)) ∧
      (∀ p v, τ p (curveDeriv u p v) = v) ∧
      (∀ p e, τ p (structureAt J (u p) e) = turn (τ p e)) ∧
      ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p → ∀ v, τ p (threefoldDeriv i m v) 0 = 0 := by
  obtain ⟨n, a, b, ha, hb, hab, hbJ, hreal⟩ := exists_isSummand hu hu.isSubbundle_id
  let A (p : S) : E →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    ((EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ).comp (a p)
  have hAk (p e k) : A p e k = a p e k := rfl
  have hAJ (p e) : A p (structureAt J (u p) e) = Complex.I • A p e := by
    ext k
    rw [hAk, (hab p e).2.2]
    rfl
  have hAi (p) : Function.Injective (A p) := fun e e' h => by
    have h1 : a p e = a p e' := funext fun k => congrArg (fun w : EuclideanSpace ℂ (Fin n) => w k) h
    have h2 := (hab p e).1
    rw [h1] at h2
    exact h2.symm.trans (hab p e').1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let d (p : S) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin n) := A p (curveDeriv u p x)
  have hd (p x) : d p x = planeEquiv x • d p e₁ := by
    have h1 : x = x 1 • e₁ + x 0 • turn e₁ := by
      ext k
      fin_cases k <;> simp [turn, e₁]
    have h2 : d p (turn e₁) = Complex.I • d p e₁ := by
      simp only [d, hu.isHolomorphic, hAJ]
    have h3 : d p x = x 1 • d p e₁ + x 0 • d p (turn e₁) := by
      conv_lhs => rw [h1]
      simp only [d, map_add, map_smul]
    rw [h3, h2, planeEquiv_apply]
    ext k
    apply Complex.ext <;> simp [sub_eq_add_neg]
  let τ (p : S) : E →L[ℝ] EuclideanSpace ℝ (Fin 2) := planeEquiv.symm.toContinuousLinearMap.comp
    ((‖d p e₁‖ ^ 2)⁻¹ • ((innerSL ℂ (d p e₁)).restrictScalars ℝ).comp (A p))
  have hτ (p e) : planeEquiv (τ p e) = (‖d p e₁‖ ^ 2)⁻¹ • ⟪d p e₁, A p e⟫_ℂ :=
    planeEquiv.apply_symm_apply _
  have hd₁ (p) : ((‖d p e₁‖ : ℂ)) ^ 2 ≠ 0 := by
    have h1 : d p e₁ ≠ 0 := fun h => by
      have h2 := hu.injective p (hAi p (h.trans ((congrArg (A p) (map_zero _)).trans
        (map_zero (A p))).symm))
      simpa [e₁] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h2
    exact pow_ne_zero 2 (by simpa using h1)
  refine ⟨τ, fun w hw p₀ => ?_, fun p v => planeEquiv.injective ?_,
    fun p e => planeEquiv.injective ?_, fun p hp m hm v => ?_⟩
  · obtain ⟨x, hx, hx₀⟩ : ∃ x : S → EuclideanSpace ℝ (Fin 2), ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
        (fun p => (⟨p, x p⟩ : TangentBundle (𝓡∂ 2) S)) ∧ x p₀ = e₁ :=
      Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡∂ 2) p₀ e₁
    have hsm (w) (hw : IsSmoothAlong u w) :
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ fun p => A p (w p) :=
      ((EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap.restrictScalars
        ℝ).contDiff.contMDiff.comp (ha w hw)
    have h1 := hsm _ (isSmoothAlong_curveDeriv hu.contMDiff hx)
    have h2 := hsm w hw
    have h3 : ‖d p₀ (x p₀)‖ ^ 2 ≠ 0 := by
      have h4 := hd₁ p₀
      rw [hx₀]
      exact_mod_cast h4
    let C (p : S) : ℂ := (‖d p (x p)‖ ^ 2)⁻¹ • ⟪d p (x p), A p (w p)⟫_ℂ
    have h5 : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ fun p => ‖d p (x p)‖ ^ 2 :=
      (contDiff_norm_sq ℂ).contMDiff.comp h1
    have hC : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ C p₀ :=
      ((contDiffAt_inv ℝ h3).contMDiffAt.comp p₀ h5.contMDiffAt).smul
        ((contDiff_inner (𝕜 := ℂ)).contMDiff.comp (h1.prodMk_space h2)).contMDiffAt
    have h6 := ((Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp p₀ hC).smul_section
      hx.contMDiffAt).add_section ((Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp p₀
        hC).smul_section (contMDiff_turn.comp hx).contMDiffAt)
    refine h6.congr_of_eventuallyEq ?_
    filter_upwards [h5.continuous.continuousAt.eventually_ne h3] with p hp
    refine congrArg (fun v => (⟨p, v⟩ : TangentBundle (𝓡∂ 2) S)) (planeEquiv.injective ?_)
    have h7 : planeEquiv ((C p).re • x p + (C p).im • turn (x p)) = C p * planeEquiv (x p) := by
      rw [map_add, map_smul, map_smul, planeEquiv_turn, Complex.real_smul, Complex.real_smul,
        ← mul_assoc, ← add_mul, Complex.re_add_im]
    have h8 : planeEquiv (x p) ≠ 0 := fun h => hp (by rw [hd, h, zero_smul, norm_zero]; simp)
    refine Eq.trans ?_ h7.symm
    rw [hτ]
    simp only [C]
    rw [hd p (x p), inner_smul_left, norm_smul, mul_pow, Complex.real_smul, Complex.real_smul]
    have h9 : (‖planeEquiv (x p)‖ : ℂ) ^ 2 =
      (starRingEnd ℂ) (planeEquiv (x p)) * planeEquiv (x p) := (Complex.conj_mul' _).symm
    have h10 : (starRingEnd ℂ) (planeEquiv (x p)) ≠ 0 := (map_ne_zero _).2 h8
    push_cast
    rw [h9]
    field_simp
  · rw [hτ]
    change (‖d p e₁‖ ^ 2)⁻¹ • ⟪d p e₁, d p v⟫_ℂ = planeEquiv v
    rw [hd p v, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.real_smul]
    push_cast
    rw [mul_left_comm]
    exact (congrArg _ (inv_mul_cancel₀ (hd₁ p))).trans (mul_one _)
  · rw [planeEquiv_turn, hτ, hτ, hAJ, inner_smul_right, mul_smul_comm]
  · have h1 : τ p (threefoldDeriv i m v) 0 = (planeEquiv (τ p (threefoldDeriv i m v))).im := by
      rw [planeEquiv_apply]
    obtain ⟨v₀, hv₀⟩ := hu.exists_threefoldDeriv_eq hp hm
    rw [h1, hτ, Complex.smul_im, PiLp.inner_apply, Complex.im_sum, Finset.sum_eq_zero, smul_zero]
    intro k _
    have h2 : (d p e₁ k).im = 0 := by
      change (a p (curveDeriv u p e₁) k).im = 0
      rw [← hv₀]
      exact (hreal p hp m hm).1 v₀ k
    have h3 : (A p (threefoldDeriv i m v) k).im = 0 := (hreal p hp m hm).1 v k
    simp [h2, h3]

end BareCurves
