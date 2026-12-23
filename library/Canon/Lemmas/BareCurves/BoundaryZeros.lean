/-
The zeros of a function near a boundary circle of a surface.
-/
import Canon.Lemmas.BareCurves.InsideCharts
import Canon.Lemmas.Bordism.Unoriented.TwoFaces
import Canon.Lemmas.Manifold.Orientation.CollarCompare
import Canon.Lemmas.Manifold.SignedZeros.Bijective
import Canon.Lemmas.Manifold.SignedZeros.Disc
import Canon.Lemmas.Manifold.SignedZeros.Parts
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLoop
import Canon.Lemmas.FurtherProofs.SkeinCount.OrientationBasis

/-!
# Zeros near a boundary circle

## Main results

* `BareCurves.exists_isOpen_hasZeroNumber`: near a boundary circle a function that is `1` away from
  the circle has as many zeros as it turns around zero on the circle.
-/

open Complex EmbeddedContact.Ends Filter Function Manifold Metric Set SignedZeros SkeinCount
  Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The direction of a number depends continuously on it. -/
private theorem continuousAt_exp_arg {x : ℂ} (hx : x ≠ 0) :
    ContinuousAt (fun x => Circle.exp (arg x)) x := by
  refine (IsInducing.subtypeVal.continuousAt_iff (f := fun x => Circle.exp (arg x))).2 ?_
  have h1 : ContinuousAt (fun x : ℂ => (‖x‖ : ℂ)⁻¹ * x) x :=
    ((continuous_ofReal.comp continuous_norm).continuousAt.inv₀
      (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx))).mul continuousAt_id
  refine h1.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  have h2 := norm_mul_exp_arg_mul_I y
  refine (inv_mul_eq_iff_eq_mul₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hy))).2 h2.symm

/-- The number of zeros in the unit disc of the plane. -/
private theorem hasZeroNumber_ball_plane {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1)) {m : ℤ}
    (hm : HasWinding (fun t => f (exp (2 * Real.pi * t * I))) 1 m) (L : ℂ ≃ₗᵢ[ℝ] R2) :
    HasZeroNumber (fun _ => OpenPartialHomeomorph.refl R2) (ball 0 1)
      (fun y => L (f (L.symm y))) m := by
  have h1 := isOrientedAtlas_refl.hasZeroNumber_image (f := fun y => L (f (L.symm y))) (0 : R2)
    L.toContinuousLinearEquiv isOpen_ball L.toContinuousLinearEquiv.contDiff.contDiffOn
    L.injective.injOn (fun _ _ => mem_univ _) (s := 1) one_ne_zero (fun p _ => ?_) (fun p _ => ?_)
    (hasZeroNumber_ball hf hm)
  · have h2 : L '' ball 0 1 = ball 0 1 := by simp
    rw [SignType.coe_one, one_mul] at h1
    exact h2 ▸ image_id (L '' ball 0 1) ▸ h1
  · rw [L.toContinuousLinearEquiv.fderiv]
    have h2 : (L.toContinuousLinearEquiv : ℂ →L[ℝ] R2).comp
        (L.toContinuousLinearEquiv.symm : R2 →L[ℝ] ℂ) = .id ℝ R2 := by
      ext x
      simp
    rw [h2]
    simp [ContinuousLinearMap.det]
  · exact congrArg (fun x => L (f x)) (L.symm_apply_apply p)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- A map to the plane that turns left along the boundary and points to the centre inwards keeps the
orientation. -/
private theorem preservesAt_of_boundary {Λ : S → R2} {p : S} {ζ : ℂ} (hζ : ζ ≠ 0) {a : ℝ}
    (ha : 0 < a) {D : R2 →L[ℝ] R2} (hD : D = mfderiv (𝓡∂ 2) 𝓘(ℝ, R2) Λ p)
    (h1 : D (EuclideanSpace.single 1 1) = a • !₂[-ζ.im, ζ.re]) {v : R2} (hv : 0 < v 0)
    (h0 : D v = -!₂[ζ.re, ζ.im]) :
    (BorderedRiemannSurface.orientation S).PreservesAt (Manifold.Orientation.euclidean 2) Λ p := by
  have hn : Module.finrank ℝ R2 = 2 := finrank_euclideanSpace_fin
  let b : Module.Basis (Fin 2) ℝ R2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  refine Manifold.Orientation.preservesAt_of_basis_det_pos hn hn
    (b.reindex (Equiv.swap 0 1)) b (orientation_apply p) ?_ ?_
  · exact (Module.Basis.orientation_reindex _ _).symm
  · have h2 : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
        v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    have h3 : v 0 • D (EuclideanSpace.single 0 1) =
        -!₂[ζ.re, ζ.im] - v 1 • a • !₂[-ζ.im, ζ.re] := by
      rw [← h0, ← h1, ← map_smul, ← map_smul, ← map_sub]
      exact congrArg D (eq_sub_of_add_eq h2.symm)
    have h4 : 0 < normSq ζ := normSq_pos.2 hζ
    rw [normSq_apply] at h4
    have h5 := congrArg (fun w : R2 => w 0) h3
    have h6 := congrArg (fun w : R2 => w 1) h3
    simp at h5 h6
    have h7 : (b.det fun i => D (b.reindex (Equiv.swap 0 1) i)) =
        a * (-ζ.im * D (EuclideanSpace.single 0 1) 1 - ζ.re * D (EuclideanSpace.single 0 1) 0) := by
      rw [Module.Basis.det_apply, Matrix.det_fin_two]
      simp [Module.Basis.toMatrix_apply, b, h1]
      ring
    rw [← hD]
    refine (mul_pos ha ?_).trans_eq h7.symm
    refine pos_of_mul_pos_right (a := v 0) ?_ hv.le
    linear_combination h4 + ζ.im * h6 + ζ.re * h5

/-- A collar of a boundary circle. -/
private theorem exists_circleCollar [CompactSpace S] {γ : ℝ → S}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hper : Periodic γ 1)
    (hb : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
    (hs : ∀ t, 0 < BorderedRiemannSurface.boundarySpeed γ univ t) (hi : InjOn γ (Ico 0 1)) :
    ∃ c : EuclideanHalfSpace 1 × Circle → S,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c ∧ Injective c ∧
        ∀ t, c (halfLineMk 0, Circle.exp (2 * Real.pi * t)) = γ t := by
  let δ : ℝ → S := fun x => γ ((2 * Real.pi)⁻¹ * x)
  have hδ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ δ :=
    hγ.comp
      (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun x : ℝ => (2 * Real.pi)⁻¹ * x).contMDiff
  have hδp : Periodic δ (2 * Real.pi) := fun x => by
    show γ _ = γ _
    rw [mul_add, inv_mul_cancel₀ (by positivity), hper]
  have hδ0 (x : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) δ x ≠ 0 := fun h0 => by
    have h1 := (hγ.mdifferentiable (by simp) ((2 * Real.pi)⁻¹ * x)).hasMFDerivAt.comp x
      (f := fun x => (2 * Real.pi)⁻¹ * x) ((hasDerivAt_id x).const_mul _).hasFDerivAt.hasMFDerivAt
    have h2 := DFunLike.congr_fun (h1.mfderiv.symm.trans h0) (2 * Real.pi)
    have h3 : (2 * Real.pi) • ((2 * Real.pi)⁻¹ * 1) = 1 := by
      rw [smul_eq_mul, mul_one, mul_inv_cancel₀ (by positivity)]
    have h4 : BorderedRiemannSurface.boundarySpeed γ univ ((2 * Real.pi)⁻¹ * x) •
        (EuclideanSpace.single 1 (1 : ℝ) : R2) = 0 :=
      (mfderiv_eq_boundarySpeed_smul (hγ.mdifferentiable (by simp) _) (hb _)).symm.trans
        ((congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ ((2 * Real.pi)⁻¹ * x)) h3.symm).trans h2)
    have h5 := congrArg (fun v : R2 => v 1) h4
    simp at h5
    exact (hs _).ne' h5
  have hj := contMDiff_circleDescent hδ hδp
  have : IsManifold (𝓡∂ (1 + 1)) ∞ S := inferInstanceAs (IsManifold (𝓡∂ 2) ∞ S)
  have hinj : ∀ x y, δ x = δ y → ∃ k : ℤ, x - y = k * (2 * Real.pi) := fun x y h => by
    have h1 (x : ℝ) : γ (Int.fract x) = γ x := by
      rw [Int.fract, ← mul_one (⌊x⌋ : ℝ)]
      exact hper.sub_int_mul_eq _
    have h2 : γ (Int.fract ((2 * Real.pi)⁻¹ * x)) = γ (Int.fract ((2 * Real.pi)⁻¹ * y)) := by
      rw [h1, h1]
      exact h
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 (hi ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h2)
    refine ⟨k, ?_⟩
    rw [← hk]
    field_simp
  obtain ⟨c, hc, hci, hc0⟩ := exists_collar_of_embedding (m := 1) (W := S) hj
    (injective_circleDescent hinj) (fun x => hb _) fun z => by
      have h1 : circleDescent δ ∘ Circle.exp = δ := funext (circleDescent_exp hδp)
      have h2 := injective_mfderiv_of_comp_circleExp (e := circleDescent δ) (t := Complex.arg z)
        (hj.mdifferentiableAt (by simp)) (by
          rw [h1]
          exact hδ0 _)
      rwa [Circle.exp_arg] at h2
  refine ⟨c, hc, hci, fun t => ?_⟩
  rw [hc0, circleDescent_exp hδp]
  show γ _ = γ _
  rw [inv_mul_cancel_left₀ (by positivity)]

/-- The derivative of the unit circle. -/
private theorem hasDerivAt_circleExp (L : ℂ →L[ℝ] R2) (t : ℝ) :
    HasDerivAt (fun t : ℝ => L (Circle.exp (2 * Real.pi * t)))
      ((2 * Real.pi) • L (I * Circle.exp (2 * Real.pi * t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => (Circle.exp (2 * Real.pi * t) : ℂ))
      ((2 * Real.pi : ℝ) • (I * Circle.exp (2 * Real.pi * t))) t := by
    have h2 := (((hasDerivAt_id t).const_mul (2 * Real.pi)).ofReal_comp.mul_const I).cexp
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp only [id, Circle.coe_exp, mul_one, real_smul]
      ring
    · simp [Circle.coe_exp]
  rw [← map_smul]
  exact L.hasFDerivAt.comp_hasDerivAt t h1

/-- **The number of zeros near a boundary circle** of a function that is `1` inside is its winding
number on the circle. -/
theorem exists_isOpen_hasZeroNumber [CompactSpace S] {γ : ℝ → S}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hper : Periodic γ 1)
    (hb : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
    (hs : ∀ t, 0 < BorderedRiemannSurface.boundarySpeed γ univ t) (hi : InjOn γ (Ico 0 1))
    {Ω : Set S} (hΩ : IsOpen Ω) (hγΩ : range γ ⊆ Ω) :
    ∃ A ⊆ Ω, IsOpen A ∧ range γ ⊆ A ∧ A ∩ (𝓡∂ 2).boundary S ⊆ range γ ∧ ∀ κ,
      IsInsideAtlas (BorderedRiemannSurface.orientation S) κ → ∀ (z : S → ℂ) (C : Set S) (w : ℤ),
        ContinuousOn z A → IsCompact C → C ⊆ A → (∀ p ∈ A \ C, z p = 1) →
          HasWinding (fun t => z (γ t)) 1 w →
            HasZeroNumber κ {p | (p : S) ∈ A} (fun p => !₂[(z p).re, (z p).im]) w := by
  have : IsManifold (𝓡∂ (1 + 1)) ∞ S := inferInstanceAs (IsManifold (𝓡∂ 2) ∞ S)
  obtain ⟨c, hc, hci, hcγ⟩ := exists_circleCollar hγ hper hb hs hi
  let L := Complex.orthonormalBasisOneI.repr
  have hL : ∀ x : ℂ, L x = !₂[x.re, x.im] := fun x => rfl
  let E : EuclideanHalfSpace 1 × Circle → R2 := fun q => (1 - halfLineCoord q.1) • L (q.2 : ℂ)
  have hE : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, R2) ∞ E :=
    (contMDiff_const.sub (contMDiff_halfLineCoord.comp contMDiff_fst)).smul
      ((L.toContinuousLinearEquiv.contDiff.contMDiff).comp
        ((contMDiff_circle_coe).comp contMDiff_snd))
  -- coordinates near the circle
  let Λ : S → R2 := E ∘ invFun c
  have hΛc : Λ ∘ c = E := funext fun q => congrArg E (leftInverse_invFun hci q)
  have hΛ : ∀ q, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, R2) ∞ Λ (c q) := fun q =>
    (hc q).contMDiffAt_comp_iff.1 (hΛc ▸ hE q)
  have hΛo : ∀ x : Circle, (BorderedRiemannSurface.orientation S).PreservesAt
      (Manifold.Orientation.euclidean 2) Λ (c (halfLineMk 0, x)) := fun x => by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = x := ⟨arg x / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
    have h1 := (hΛ (halfLineMk 0, Circle.exp (2 * Real.pi * t))).mdifferentiableAt (by simp)
    have h2 := mfderiv_halfLine_prod_apply (m := 1) (W := S)
      (hc (halfLineMk 0, Circle.exp (2 * Real.pi * t))) (hcγ t ▸ hb t) rfl
    have h3 := HasMFDerivAt.comp (halfLineMk 0, Circle.exp (2 * Real.pi * t)) h1.hasMFDerivAt
      ((hc (halfLineMk 0, Circle.exp (2 * Real.pi * t))).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [hΛc] at h3
    rw [hcγ t] at h1 h3 ⊢
    refine preservesAt_of_boundary
      (a := 2 * Real.pi / BorderedRiemannSurface.boundarySpeed γ univ t)
      (Circle.coe_ne_zero (Circle.exp (2 * Real.pi * t))) (div_pos (by positivity) (hs t)) rfl ?_
      h2.2.2 ?_
    · have h4 := HasMFDerivAt.comp t h1.hasMFDerivAt (hγ.mdifferentiable (by simp) t).hasMFDerivAt
      have h5 : Λ ∘ γ = fun t : ℝ => L.toContinuousLinearEquiv.toContinuousLinearMap
          (Circle.exp (2 * Real.pi * t)) := funext fun t => by
        rw [comp_apply, ← hcγ t]
        refine (congrFun hΛc _).trans ?_
        show (1 - halfLineCoord (halfLineMk 0)) • L _ = _
        rw [halfLineCoord_mk_of_nonneg le_rfl, sub_zero, one_smul]
        rfl
      have h6 := h4.mfderiv.symm.trans (h5 ▸
        (hasDerivAt_circleExp L.toContinuousLinearEquiv.toContinuousLinearMap
          t).hasFDerivAt.hasMFDerivAt.mfderiv)
      have h7 : mfderiv (𝓡∂ 2) 𝓘(ℝ, R2) Λ (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ)) =
          (2 * Real.pi) • L (I * Circle.exp (2 * Real.pi * t)) :=
        (DFunLike.congr_fun h6 (1 : ℝ)).trans (one_smul ℝ _)
      rw [mfderiv_eq_boundarySpeed_smul (hγ.mdifferentiable (by simp) _) (hb _)] at h7
      refine ((eq_inv_smul_iff₀ (hs t).ne').2 ((map_smul _ _ _).symm.trans h7)).trans ?_
      refine (smul_smul _ _ (L (I * Circle.exp (2 * Real.pi * t)) : R2)).trans ?_
      rw [inv_mul_eq_div]
      congr 1
      ext i
      fin_cases i <;> simp [hL]
    · have h4 := HasMFDerivAt.comp (halfLineMk 0) h3
        ((hasMFDerivAt_id (I := 𝓡∂ 1) _).prodMk (hasMFDerivAt_const (I' := 𝓡 1) _ _))
      have h5 : HasDerivAt (fun r : ℝ => (1 - r) • L (Circle.exp (2 * Real.pi * t)))
        (-L (Circle.exp (2 * Real.pi * t))) (halfLineCoord (halfLineMk 0)) := by
        simpa using ((hasDerivAt_id _).const_sub (1 : ℝ)).smul_const
          (L (Circle.exp (2 * Real.pi * t)))
      have h6 := HasMFDerivAt.comp (halfLineMk 0) h5.hasFDerivAt.hasMFDerivAt
        (hasMFDerivAt_halfLineCoord _)
      have h7 := DFunLike.congr_fun (hasMFDerivAt_unique h4 h6) (EuclideanSpace.single 0 (1 : ℝ))
      refine h7.trans ?_
      refine (one_smul ℝ (-L (Circle.exp (2 * Real.pi * t)) : R2)).trans ?_
      rw [hL]
  -- a thin collar
  obtain ⟨δ, hδ, hδ1, hδp⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ ∀ q : EuclideanHalfSpace 1 × Circle,
      halfLineCoord q.1 < δ → c q ∈ Ω ∧ (BorderedRiemannSurface.orientation S).PreservesAt
        (Manifold.Orientation.euclidean 2) Λ (c q) := by
    have h1 (x : Circle) : ∀ᶠ q in 𝓝 (halfLineMk 0, x), c q ∈ Ω ∧
        (BorderedRiemannSurface.orientation S).PreservesAt
          (Manifold.Orientation.euclidean 2) Λ (c q) := by
      refine (hc _).contMDiffAt.continuousAt.eventually ((hΩ.eventually_mem (hγΩ ?_)).and
        ((hΛo x).eventually ((hΛ _).of_le (by simp))))
      exact ⟨arg x / (2 * Real.pi), by
        rw [← hcγ, mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
    obtain ⟨u, v, hu, -, h0u, hv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := halfLineMk 0)) (isCompact_univ (X := Circle)) isOpen_interior
      fun q hq => mem_interior_iff_mem_nhds.2 (hq.1 ▸ h1 q.2)
    obtain ⟨δ, hδ, h⟩ := exists_halfLineCoord_lt_subset hu (h0u rfl)
    exact ⟨min δ (1 / 2), by positivity, min_le_right _ _, fun q hq =>
      (interior_subset (huv ⟨h _ (hq.trans_le (min_le_left _ _)), hv (mem_univ _)⟩) :)⟩
  have hAo : IsOpen (c '' {q | halfLineCoord q.1 < δ}) :=
    hc.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hint : ∀ q, c q ∈ (𝓡∂ 2).interior S ↔ 0 < halfLineCoord q.1 := fun q => by
    rw [← mem_preimage, hc.preimage_interior (by simp), ← ModelWithCorners.compl_boundary,
      mem_compl_iff, mem_boundary_halfLine_prod_iff,
      ModelWithCorners.Boundaryless.boundary_eq_empty]
    simp only [mem_empty_iff_false, or_false]
    exact ((halfLineCoord_nonneg q.1).lt_iff_ne.trans ne_comm).symm
  have hγq : ∀ q, c q ∉ (𝓡∂ 2).interior S → γ (arg q.2 / (2 * Real.pi)) = c q := fun q hq => by
    have h1 : 0 = halfLineCoord q.1 :=
      (halfLineCoord_nonneg q.1).antisymm (not_lt.1 ((hint q).not.1 hq))
    rw [← hcγ, mul_div_cancel₀ _ (by positivity), Circle.exp_arg, h1, halfLineMk_coord]
  refine ⟨c '' {q | halfLineCoord q.1 < δ}, ?_, hAo, ?_, ?_, fun κ hκ z C w hz hC hCA hz1 hw => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (hδp q hq).1
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, (halfLineCoord_mk_of_nonneg le_rfl).trans_lt hδ, hcγ t⟩
  · rintro _ ⟨⟨q, -, rfl⟩, hq⟩
    exact ⟨_, hγq q fun h => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨h, hq⟩⟩
  set A := c '' {q | halfLineCoord q.1 < δ}
  -- the inverse coordinates
  let G : ℂ → S := fun x => c (halfLineMk (1 - ‖x‖), Circle.exp (arg x))
  have hGΛ : ∀ p ∈ A, G (L.symm (Λ p)) = p := by
    rintro _ ⟨q, hq, rfl⟩
    have h1 : L.symm (Λ (c q)) = ((1 - halfLineCoord q.1 : ℝ) : ℂ) * q.2 := by
      rw [show Λ (c q) = _ from congrFun hΛc q, map_smul, L.symm_apply_apply, real_smul]
    have h2 : 0 < 1 - halfLineCoord q.1 := by
      have : halfLineCoord q.1 < δ := hq
      linarith
    show c (_, _) = _
    rw [h1, arg_real_mul _ h2, Circle.exp_arg, norm_mul, Circle.norm_coe, mul_one, norm_real,
      Real.norm_of_nonneg h2.le, sub_sub_cancel, halfLineMk_coord]
  have hΛG : ∀ x : ℂ, ‖x‖ ≤ 1 → Λ (G x) = L x := fun x hx => by
    refine (congrFun hΛc _).trans ?_
    show (1 - halfLineCoord (halfLineMk (1 - ‖x‖))) • L (Circle.exp (arg x)) = L x
    rw [halfLineCoord_mk_of_nonneg (sub_nonneg.2 hx), sub_sub_cancel, ← map_smul]
    exact congrArg L (norm_mul_exp_arg_mul_I x)
  have hGA : ∀ x : ℂ, ‖x‖ ≤ 1 → (G x ∈ A ↔ 1 - δ < ‖x‖) := fun x hx => by
    rw [hci.mem_set_image, mem_ofPred_eq, halfLineCoord_mk_of_nonneg (sub_nonneg.2 hx)]
    exact sub_lt_comm
  -- the function on the disc
  classical
  let z' : S → ℂ := A.piecewise z 1
  have hz'A : EqOn z' z A := piecewise_eqOn _ _ _
  have hz'C : ∀ p ∉ C, z' p = 1 := fun p hp => by
    by_cases h : p ∈ A
    · rw [hz'A h, hz1 p ⟨h, hp⟩]
    · exact piecewise_eq_of_notMem _ _ _ h
  have hz' : Continuous z' := continuous_iff_continuousAt.2 fun p => by
    by_cases h : p ∈ A
    · exact (hz.continuousAt (hAo.mem_nhds h)).congr
        (hz'A.symm.eventuallyEq_of_mem (hAo.mem_nhds h))
    · exact continuousAt_const.congr (eventually_of_mem
        (hC.isClosed.isOpen_compl.mem_nhds fun h1 => h (hCA h1)) fun p hp => (hz'C p hp).symm)
  have hF : ContinuousOn (z' ∘ G) (closedBall 0 1) := fun x hx => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h0 : x = 0
    · refine (continuousAt_const (y := (1 : ℂ))).congr ?_
      filter_upwards [ball_mem_nhds x (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
      rw [h0, mem_ball_zero_iff] at hy
      refine (hz'C _ fun h => ?_).symm
      have h1 := (hGA y (by linarith)).1 (hCA h)
      linarith
    · exact hz'.continuousAt.comp (hc.contMDiff.continuous.continuousAt.comp
        ((continuous_halfLineMk.comp (continuous_const.sub continuous_norm)).continuousAt.prodMk
          (continuousAt_exp_arg h0)))
  have hFw : HasWinding (fun t => (z' ∘ G) (exp (2 * Real.pi * t * I))) 1 w := by
    convert hw using 2 with t
    have h1 : exp (2 * Real.pi * t * I) = Circle.exp (2 * Real.pi * t) := by
      rw [Circle.coe_exp]
      push_cast
      rfl
    have h2 : G (exp (2 * Real.pi * t * I)) = γ t := by
      show c (_, _) = _
      rw [h1, Circle.norm_coe, Circle.exp_arg, sub_self, hcγ]
    rw [comp_apply, h2]
    exact hz'A ⟨_, (halfLineCoord_mk_of_nonneg le_rfl).trans_lt hδ, hcγ t⟩
  have h1 := hasZeroNumber_ball_plane hF hFw L
  -- the number of zeros near the circle
  have hΛn : ∀ q : EuclideanHalfSpace 1 × Circle, halfLineCoord q.1 < δ →
      ‖Λ (c q)‖ = 1 - halfLineCoord q.1 := fun q hq => by
    rw [show Λ (c q) = _ from congrFun hΛc q, norm_smul, L.norm_map, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (by linarith)]
  have hzV : ContinuousOn (fun p : (𝓡∂ 2).interior S => L (z p)) {p | (p : S) ∈ A} :=
    L.continuous.comp_continuousOn (hz.comp continuous_subtype_val.continuousOn fun p hp => hp)
  have hz0 : IsCompact ({p : (𝓡∂ 2).interior S | (p : S) ∈ A} ∩ (fun p => L (z p)) ⁻¹' {0}) := by
    rw [Subtype.isCompact_iff]
    have h1 : IsCompact {p | z' p = 0} := hC.of_isClosed_subset
      (isClosed_eq hz' continuous_const) fun p hp => by
        by_contra h
        exact one_ne_zero ((hz'C p h).symm.trans hp)
    convert h1 using 1
    ext p
    constructor
    · rintro ⟨p, ⟨hp, h⟩, rfl⟩
      exact (hz'A hp).trans (L.map_eq_zero_iff.1 h)
    · intro h
      have hp : p ∈ A := by
        by_contra h2
        exact one_ne_zero ((piecewise_eq_of_notMem A z 1 h2).symm.trans h)
      have hzp : z p = 0 := (hz'A hp).symm.trans h
      obtain ⟨q, hq, rfl⟩ := hp
      refine ⟨⟨c q, ?_⟩, ⟨mem_image_of_mem c hq, L.map_eq_zero_iff.2 hzp⟩, rfl⟩
      by_contra h3
      exact hw.1 _ ((congrArg z (hγq q h3)).trans hzp)
  obtain ⟨n, hn⟩ := hκ.isOrientedAtlas.exists_hasZeroNumber
    (hAo.preimage continuous_subtype_val) hzV hz0
  have hΛs : ∀ r ∈ {p : (𝓡∂ 2).interior S | (p : S) ∈ A},
      SmoothAt κ (fun p => Λ p) r ∧ jacobianSign κ (fun p => Λ p) r = 1 := fun r hr => by
    obtain ⟨q, hq, hqr⟩ := hr
    have h2 := hqr ▸ hΛ q
    exact ⟨hκ.smoothAt h2, (hκ.jacobianSign_eq h2).1 (hqr ▸ (hδp q hq).2)⟩
  have h2 := HasZeroNumber.of_comp (f := fun y => L ((z' ∘ G) (L.symm y)))
    (V := {y | 1 - δ < ‖y‖ ∧ ‖y‖ < 1}) (Φ := fun p : (𝓡∂ 2).interior S => Λ p) (hn.congr ?_)
    isOrientedAtlas_refl hκ.isOrientedAtlas ⟨?_, ?_, ?_⟩ ?_ fun r hr => ?_
  · have hfc : ContinuousOn (fun y => L ((z' ∘ G) (L.symm y))) (ball 0 1) :=
      L.continuous.comp_continuousOn (hF.comp L.symm.continuous.continuousOn fun y hy => by
        rw [mem_closedBall_zero_iff, L.symm.norm_map]
        exact (mem_ball_zero_iff.1 hy).le)
    have h3 := isOrientedAtlas_refl.hasZeroNumber_of_subset (W := ball 0 1)
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
      isOpen_ball (hfc.mono fun y hy => mem_ball_zero_iff.2 hy.2) hfc h2
      (fun y hy _ => mem_ball_zero_iff.2 hy.2) (fun y hy h0 => ⟨?_, mem_ball_zero_iff.1 hy⟩)
      fun _ _ => rfl
    · exact isOrientedAtlas_refl.hasZeroNumber_unique isOpen_ball hfc h3 h1 ▸ hn
    · have h4 : ‖L.symm y‖ = ‖y‖ := L.symm.norm_map y
      rw [← h4, ← hGA _ (h4.trans_le (mem_ball_zero_iff.1 hy).le)]
      refine hCA ?_
      by_contra h5
      exact one_ne_zero ((hz'C _ h5).symm.trans (L.map_eq_zero_iff.1 h0))
  · intro p hp
    show L (z p) = L (z' (G (L.symm (Λ p))))
    rw [hGΛ _ hp, hz'A hp]
  · rintro ⟨_, hp⟩ ⟨q, hq, rfl⟩
    have h3 := (hint q).1 hp
    have h4 : halfLineCoord q.1 < δ := hq
    rw [mem_ofPred_eq, hΛn q hq]
    exact ⟨by linarith, by linarith⟩
  · intro p hp p' hp' h
    rw [Subtype.ext_iff, ← hGΛ _ hp, ← hGΛ _ hp']
    exact congrArg (fun x => G (L.symm x)) h
  · intro y hy
    have h4 : ‖L.symm y‖ = ‖y‖ := L.symm.norm_map y
    have h5 : ‖L.symm y‖ ≤ 1 := h4.trans_le hy.2.le
    refine ⟨⟨G (L.symm y), (hint _).2 ?_⟩, (hGA _ h5).2 (h4 ▸ hy.1), ?_⟩
    · rw [halfLineCoord_mk_of_nonneg (sub_nonneg.2 h5), sub_pos, h4]
      exact hy.2
    · exact (hΛG _ h5).trans (L.apply_symm_apply y)
  · intro r hr
    have h3 := (hκ.isOrientedAtlas.exists_injOn (hΛs r hr).1
      ((hΛs r hr).2.trans_ne one_ne_zero)).2
    exact le_antisymm (hκ.isOrientedAtlas.continuousAt (hΛs r hr).1) fun s hs =>
      mem_of_superset (h3 _ hs) (image_preimage_subset _ _)
  · exact ⟨(hΛs r hr).1, sign_eq_one_iff.1
      ((by decide : ∀ s : SignType, (s : ℤ) = 1 → s = 1) _ (hΛs r hr).2)⟩

end BareCurves
