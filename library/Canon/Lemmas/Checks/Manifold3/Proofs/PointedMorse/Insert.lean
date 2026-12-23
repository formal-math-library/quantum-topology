/-
A gradient-like pair replaced in a ball.
-/
import Canon.Lemmas.Bordism.GradientField
import Canon.Lemmas.HandleCalculus.Proofs.Morse.OrderedValues
import Canon.Lemmas.Links2.Proofs.Morse.BasinChart

/-!
# Gradient-like pairs replaced in a ball

A function and a gradient-like field on a manifold are given, and another such pair on Euclidean
space.  If they agree, up to the scale of the functions, outside a ball of an embedded Euclidean
space, then the second pair can be put in place of the first one in this ball.

## Main results

* `Checks.MorseDiagrams.exists_insert`: the new pair.
* `Checks.MorseDiagrams.exists_lift_chart`: charts of the embedded space.
-/

noncomputable section

open Set Function Metric Canon
open scoped Manifold ContDiff Topology

namespace Checks.MorseDiagrams

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {e : EuclideanSpace ℝ (Fin n) → M}

/-- A chart of Euclidean space, scaled, is a chart of a manifold in which the space is embedded. -/
theorem exists_lift_chart (he : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e) (hinj : Injective e)
    {χ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {a : ℝ} (ha : a ≠ 0) :
    ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      ψ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M ∧ ψ.source = e '' (χ.source ∩ U) ∧
      (∀ y, ψ (e y) = a • χ y) ∧ ∀ y ∈ χ.source ∩ U, ∀ w,
        differential (𝓡 n) (𝓡 n) ψ (e y) (differential (𝓡 n) (𝓡 n) e y w) =
          a • differential (𝓡 n) (𝓡 n) χ y w := by
  set P := IsLocalDiffeomorph.toPartialDiffeomorphOfInjective he hinj
  set L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)
  set ψ := (P.toOpenPartialHomeomorph.symm ≫ₕ χ.restr U).transHomeomorph L.toHomeomorph with hψ
  have hinv : ∀ y, P.toOpenPartialHomeomorph.symm (e y) = y := leftInverse_invFun hinj
  have hval : ∀ y, ψ (e y) = a • χ y := fun y => congrArg (fun z => a • χ z) (hinv y)
  have hsrc : ψ.source = e '' (χ.source ∩ U) := by
    ext x
    simp only [hψ, OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.restr_source' _ _ hU]
    constructor
    · rintro ⟨⟨y, rfl⟩, hy⟩
      exact ⟨y, by simpa [hinv] using hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, rfl⟩, by simpa [hinv] using hy⟩
  have hψm : ψ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := by
    refine ψ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · refine L.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hχ).comp
        (P.contMDiffOn_invFun.mono ?_) ?_)
      · rw [hsrc]
        exact image_subset_range _ _
      · rw [hsrc]
        rintro _ ⟨y, hy, rfl⟩
        show invFun e (e y) ∈ χ.source
        rw [leftInverse_invFun hinj]
        exact hy.1
    · refine he.contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas hχ).comp
        L.symm.contDiff.contMDiff.contMDiffOn fun z hz => ?_)
      simp only [hψ, OpenPartialHomeomorph.transHomeomorph_target,
        OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.restr_target] at hz
      exact hz.1.1
  refine ⟨ψ, hψm, hsrc, hval, fun y hy w => ?_⟩
  have h1 : MDifferentiableAt (𝓡 n) (𝓡 n) ψ (e y) :=
    ((contMDiffOn_of_mem_maximalAtlas hψm).contMDiffAt (ψ.open_source.mem_nhds
      (hsrc ▸ mem_image_of_mem e hy))).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 n) (𝓡 n) χ y :=
    ((contMDiffOn_of_mem_maximalAtlas hχ).contMDiffAt
      (χ.open_source.mem_nhds hy.1)).mdifferentiableAt (by simp)
  have h3 := h1.hasMFDerivAt.comp y ((he y).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [show ψ ∘ e = fun y => a • χ y from funext hval] at h3
  exact DFunLike.congr_fun (hasMFDerivAt_unique h3 (h2.hasMFDerivAt.const_smul a)) w

variable [T2Space M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)}
  {F : EuclideanSpace ℝ (Fin n) → ℝ} {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {R R' v c : ℝ}

open scoped Classical in
/-- **A gradient-like pair replaced in a ball.**  If a function `f` and a gradient-like field `X`
are, on an embedded Euclidean space and outside the ball of radius `R`, the function `F`, scaled,
and the field `Y`, they can be replaced by these in the ball. -/
theorem exists_insert (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hX : IsGradientLike f X)
    (he : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e) (hinj : Injective e) (hF : ContDiff ℝ ∞ F)
    (hY : IsGradientLike F Y) (hR : R < R') (hc : 0 < c)
    (hXY : ∀ y, R ≤ ‖y‖ → X (e y) = differential (𝓡 n) (𝓡 n) e y (Y y))
    (hfF : ∀ y, R ≤ ‖y‖ → ‖y‖ < R' → f (e y) = v + c * F y) :
    ∃ (f' : M → ℝ) (X' : M → EuclideanSpace ℝ (Fin n)), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f' ∧
      IsGradientLike f' X' ∧ (∀ x ∉ e '' closedBall 0 R, f' x = f x ∧ X' x = X x) ∧
      (∀ y, X' (e y) = differential (𝓡 n) (𝓡 n) e y (Y y)) ∧
      (∀ y, ‖y‖ < R' → f' (e y) = v + c * F y ∧
        (IsCriticalPoint (𝓡 n) f' (e y) → IsCriticalPoint (𝓡 n) F y)) ∧
      ∀ y i χ, ‖y‖ < R' → IsMorseChart F y i χ → IsLinearChart Y y i χ →
        ∃ ψ, IsMorseChart f' (e y) i ψ ∧ IsLinearChart X' (e y) i ψ ∧
          ψ.source = e '' (χ.source ∩ ball 0 R') ∧ ∀ z, ψ (e z) = √c • χ z := by
  set K : Set M := e '' closedBall 0 R with hK
  have hKc : IsClosed K := ((isCompact_closedBall 0 R).image he.contMDiff.continuous).isClosed
  have hmem : ∀ y, e y ∈ K ↔ ‖y‖ ≤ R := fun y => by
    rw [hK, hinj.mem_set_image, mem_closedBall_zero_iff]
  set f' : M → ℝ := fun x => if x ∈ K then v + c * F (invFun e x) else f x with hf'
  set X' : M → EuclideanSpace ℝ (Fin n) := fun x =>
    if x ∈ K then Manifold.pushField (𝓡 n) (𝓡 n) e Y x else X x with hX'
  have hoff : ∀ x ∉ K, f' x = f x ∧ X' x = X x := fun x hx => ⟨if_neg hx, if_neg hx⟩
  have hX'e : ∀ y, X' (e y) = differential (𝓡 n) (𝓡 n) e y (Y y) := fun y => by
    by_cases h : e y ∈ K
    · exact (if_pos h).trans (Manifold.pushField_apply hinj Y y)
    · exact (if_neg h).trans (hXY y (not_le.1 fun h' => h ((hmem y).2 h')).le)
  have hf'e : ∀ y, ‖y‖ < R' → f' (e y) = v + c * F y := fun y hy => by
    by_cases h : e y ∈ K
    · exact (if_pos h).trans (by rw [leftInverse_invFun hinj])
    · exact (if_neg h).trans (hfF y (not_le.1 fun h' => h ((hmem y).2 h')).le hy)
  have hnear : ∀ x ∉ K, f' =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hKc.isOpen_compl.mem_nhds hx] with y hy using (hoff y hy).1
  have hcov : ∀ x ∈ K, ∃ y, ‖y‖ < R' ∧ e y = x := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, (mem_closedBall_zero_iff.1 hy).trans_lt hR, rfl⟩
  have hop : IsOpen (range e) := he.isOpen_range
  have hinv : ∀ x ∈ range e, ContMDiffAt (𝓡 n) (𝓡 n) ∞ (invFun e) x := fun x hx =>
    (IsLocalDiffeomorph.toPartialDiffeomorphOfInjective he hinj).contMDiffOn_invFun.contMDiffAt
      (hop.mem_nhds hx)
  have hball : ∀ y, ‖y‖ < R' → ∀ᶠ x in 𝓝 (e y), ∃ z, ‖z‖ < R' ∧ e z = x := fun y hy => by
    filter_upwards [(he.isLocalHomeomorph.isOpenMap _ isOpen_ball).mem_nhds
      ⟨y, mem_ball_zero_iff.2 hy, rfl⟩] with x ⟨z, hz, hx⟩ using ⟨z, mem_ball_zero_iff.1 hz, hx⟩
  have hf's : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f' := fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨y, hy, rfl⟩ := hcov x hx
      have h : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun z => v + c * F z :=
        (contDiff_const.add (contDiff_const.mul hF)).contMDiff
      refine (h.contMDiffAt.comp (e y) (hinv _ ⟨y, rfl⟩)).congr_of_eventuallyEq ?_
      filter_upwards [hball y hy] with x ⟨z, hz, hx⟩
      rw [← hx, hf'e z hz, comp_apply, leftInverse_invFun hinj]
    · exact (hf x).congr_of_eventuallyEq (hnear x hx)
  have hder : ∀ y, ‖y‖ < R' → ∀ w, differential (𝓡 n) 𝓘(ℝ, ℝ) f' (e y)
      (differential (𝓡 n) (𝓡 n) e y w) = c * differential (𝓡 n) 𝓘(ℝ, ℝ) F y w := fun y hy w => by
    have h1 := (hf's.mdifferentiable (by simp) (e y)).hasMFDerivAt.comp y
      ((he y).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) (fun z => v + c * F z) y
        (c • fderiv ℝ F y : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      (((hF.differentiable (by simp) y).hasFDerivAt.const_mul c).const_add v).hasMFDerivAt
    have h3 := h2.congr_of_eventuallyEq (f₁ := f' ∘ e) (by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
      exact hf'e z (mem_ball_zero_iff.1 hz))
    rw [show differential (𝓡 n) 𝓘(ℝ, ℝ) F y = fderiv ℝ F y from mfderiv_eq_fderiv]
    exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h3) w
  have hsurj : ∀ y, Surjective (differential (𝓡 n) (𝓡 n) e y) := fun y =>
    (bijective_differential (he y) (by simp)).2
  have hcrit : ∀ y, ‖y‖ < R' → (IsCriticalPoint (𝓡 n) f' (e y) → IsCriticalPoint (𝓡 n) F y) :=
    fun y hy h => ⟨(hF.differentiable (by simp) y).mdifferentiableAt,
      ContinuousLinearMap.ext fun w => (mul_eq_zero.1 ((hder y hy w).symm.trans (by
        show mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f' (e y) _ = 0
        rw [h.2]
        rfl))).resolve_left hc.ne'⟩
  have hlift : ∀ y i χ, ‖y‖ < R' → IsMorseChart F y i χ → IsLinearChart Y y i χ →
      ∃ ψ, IsMorseChart f' (e y) i ψ ∧ IsLinearChart X' (e y) i ψ ∧
        ψ.source = e '' (χ.source ∩ ball 0 R') ∧ ∀ z, ψ (e z) = √c • χ z := by
    intro y i χ hy hχ hχ'
    obtain ⟨ψ, hψ, hs, hv, hd⟩ := exists_lift_chart he hinj hχ.1 (isOpen_ball (x := 0) (ε := R'))
      (Real.sqrt_ne_zero'.2 hc)
    have hm : e y ∈ ψ.source := hs ▸ mem_image_of_mem e ⟨hχ.2.1, mem_ball_zero_iff.2 hy⟩
    have h0 : ψ (e y) = 0 := by rw [hv, hχ.2.2.1, smul_zero]
    refine ⟨ψ, ⟨hψ, hm, h0, ?_⟩, ⟨hψ, hm, h0, ?_⟩, hs, hv⟩ <;> rw [hs] <;> rintro _ ⟨z, hz, rfl⟩
    · rw [hf'e z (mem_ball_zero_iff.1 hz.2), hf'e y hy, hχ.2.2.2 z hz.1, hv]
      simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hc.le, mul_add, Finset.mul_sum,
        add_assoc]
      congr 3 with l
      ring
    · intro l
      rw [hX'e, hd z hz, hv, PiLp.smul_apply, PiLp.smul_apply, hχ'.differential_apply z hz.1,
        smul_eq_mul, smul_eq_mul]
      ring
  refine ⟨f', X', hf's, ⟨fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩, hoff, hX'e,
    fun y hy => ⟨hf'e y hy, hcrit y hy⟩, hlift⟩
  · by_cases hx : x ∈ K
    · obtain ⟨y, hy, rfl⟩ := hcov x hx
      have h := Manifold.contMDiffOn_pushField hinj he isOpen_univ hY.1.contMDiffOn
      rw [image_univ] at h
      refine (h.contMDiffAt (hop.mem_nhds ⟨y, rfl⟩)).congr_of_eventuallyEq ?_
      filter_upwards [hop.mem_nhds ⟨y, rfl⟩] with x ⟨z, hz⟩
      rw [← hz, hX'e]
      exact congrArg _ (Manifold.pushField_apply hinj Y z).symm
    · refine (hX.1 x).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds hx] with y hy
      exact congrArg _ (hoff y hy).2
  · by_cases hxK : x ∈ K
    · obtain ⟨y, hy, rfl⟩ := hcov x hxK
      rw [hX'e, hder y hy]
      refine mul_pos hc (hY.2.1 y fun h => hx ⟨hf's.mdifferentiable (by simp) _, ?_⟩)
      refine ContinuousLinearMap.ext fun w => ?_
      obtain ⟨w, rfl⟩ := hsurj y w
      refine (hder y hy w).trans ?_
      rw [show differential (𝓡 n) 𝓘(ℝ, ℝ) F y w = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) F y w from rfl, h.2]
      exact mul_zero c
    · have h := (hnear x hxK).mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ))
      rw [(hoff x hxK).2]
      show 0 < (show EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f' x) (X x)
      rw [h]
      exact hX.2.1 x fun hc => hx ⟨hf's.mdifferentiable (by simp) _, h.trans hc.2⟩
  · by_cases hxK : x ∈ K
    · obtain ⟨y, hy, rfl⟩ := hcov x hxK
      obtain ⟨i, χ, h1, h2⟩ := hY.2.2 y (hcrit y hy hx)
      obtain ⟨ψ, h3, h4, -⟩ := hlift y i χ hy h1 ⟨h1.1, h1.2.1, h1.2.2.1, h2⟩
      exact ⟨i, ψ, h3, h4.differential_apply⟩
    · have h := (hnear x hxK).mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ))
      obtain ⟨i, χ, h1, h2⟩ := hX.2.2 x ⟨hf.mdifferentiable (by simp) _, h.symm.trans hx.2⟩
      have h3 : IsLinearChart X x i χ := ⟨h1.1, h1.2.1, h1.2.2.1, h2⟩
      exact ⟨i, χ.restr Kᶜ, h1.restr hKc.isOpen_compl hxK fun y hy => (hoff y hy).1,
        (h3.congr hKc.isOpen_compl hxK fun y hy => (hoff y hy).2).differential_apply⟩

end Checks.MorseDiagrams
