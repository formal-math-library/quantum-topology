/-
The field of a Morse function with one critical point.
-/
import Canon.Lemmas.Bordism.FlowLine
import Canon.Lemmas.Bordism.RegularInterval
import Canon.Lemmas.BordismPresentation.Generation.Handle.Chart
import Canon.Lemmas.BordismPresentation.Generation.Morse.NormalForm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The slab of a Morse function with one critical point

A Morse function with exactly one critical point on a bordism, quadratic in a chart at this point,
has a field along which it increases at unit speed, which is the coordinate field of the collars
near the two ends and the standard field in the chart.  The flow of this field, cut off near the
ends and near the critical point, gives the complete flows asked of a slab.

## Main results

* `BordismPresentation.IsMorseFunctionOn.exists_field`: the field.
* `BordismPresentation.IsMorseFunctionOn.exists_isSlab`: the slab and its Morse chart.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Function Filter Manifold BordismB

noncomputable section

namespace BordismPresentation

namespace Handle

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- The standard field is smooth off the origin. -/
theorem contDiffOn_stdField : ContDiffOn ℝ ∞ (stdField : U × V → U × V) {0}ᶜ := by
  have h1 : ContDiff ℝ ∞ fun z : U × V => 2 * sqNorm z :=
    contDiff_const.mul ((contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ))
  exact (h1.contDiffOn.inv fun z (hz : z ≠ 0) =>
    mul_ne_zero two_ne_zero fun h0 => hz ((sqNorm_eq_zero_iff z).1 h0)).smul
    (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn

/-- Along the standard field the form increases at unit speed. -/
theorem exists_hasFDerivAt_quad_stdField {z : U × V} (hz : z ≠ 0) :
    ∃ L : U × V →L[ℝ] ℝ, HasFDerivAt quad L z ∧ L (stdField z) = 1 := by
  refine ⟨_, (hasFDerivAt_snd.norm_sq).sub (hasFDerivAt_fst.norm_sq), ?_⟩
  have hne : sqNorm z ≠ 0 := fun h0 => hz ((sqNorm_eq_zero_iff z).1 h0)
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, stdField,
    Prod.smul_fst, Prod.smul_snd, inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq,
    nsmul_eq_mul]
  field_simp
  simp only [sqNorm]
  ring

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W]

/-- The image of the standard field under the inverse of a smooth chart is smooth off the centre
of the chart. -/
theorem contMDiffOn_mfderiv_symm_stdField {χ : OpenPartialHomeomorph W (U × V)}
    (hχ : ContMDiffOn I 𝓘(ℝ, U × V) ∞ χ χ.source)
    (hχ' : ContMDiffOn 𝓘(ℝ, U × V) I ∞ χ.symm χ.target) :
    ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, mfderiv 𝓘(ℝ, U × V) I χ.symm (χ x)
        (stdField (χ x) : TangentSpace 𝓘(ℝ, U × V) (χ x))⟩ : TangentBundle I W))
      (χ.source ∩ χ ⁻¹' {0}ᶜ) := by
  have hT : ContMDiffOn 𝓘(ℝ, U × V).tangent I.tangent ∞
      (tangentMapWithin 𝓘(ℝ, U × V) I χ.symm χ.target)
      (Bundle.TotalSpace.proj ⁻¹' χ.target) :=
    hχ'.contMDiffOn_tangentMapWithin le_rfl χ.open_target.uniqueMDiffOn
  have hstd : ContMDiffOn 𝓘(ℝ, U × V) 𝓘(ℝ, U × V).tangent ∞
      (fun z => (⟨z, stdField z⟩ : TangentBundle 𝓘(ℝ, U × V) (U × V))) {0}ᶜ := fun z hz =>
    contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.2 (contDiffOn_stdField z hz)
  have hcomp : ContMDiffOn I I.tangent ∞
      (fun x => tangentMapWithin 𝓘(ℝ, U × V) I χ.symm χ.target
        (⟨χ x, stdField (χ x)⟩ : TangentBundle 𝓘(ℝ, U × V) (U × V)))
      (χ.source ∩ χ ⁻¹' {0}ᶜ) :=
    hT.comp (hstd.comp (hχ.mono inter_subset_left) fun x hx => hx.2)
      fun x hx => χ.map_source hx.1
  refine hcomp.congr fun x hx => ?_
  have h3 : ∀ (y : W) (v : E), y = x →
      (⟨x, v⟩ : TangentBundle I W) = ⟨y, v⟩ := by
    rintro y v rfl
    rfl
  rw [tangentMapWithin, mfderivWithin_of_isOpen χ.open_target (χ.map_source hx.1)]
  exact h3 _ _ (χ.left_inv hx.1)

omit [IsManifold I ∞ W] in
/-- If a function is a constant plus the form in a chart, its derivative along the image of the
standard field is one off the centre. -/
theorem mfderiv_apply_mfderiv_symm_stdField {χ : OpenPartialHomeomorph W (U × V)} {f : W → ℝ}
    {c : ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hχ' : ContMDiffOn 𝓘(ℝ, U × V) I ∞ χ.symm χ.target)
    (hfc : ∀ z ∈ χ.target, f (χ.symm z) = c + quad z) {z : U × V} (hz : z ∈ χ.target)
    (hz0 : z ≠ 0) :
    mfderiv I 𝓘(ℝ, ℝ) f (χ.symm z)
      (mfderiv 𝓘(ℝ, U × V) I χ.symm z (stdField z : TangentSpace 𝓘(ℝ, U × V) z)) = (1 : ℝ) := by
  obtain ⟨L, hL, hL1⟩ := exists_hasFDerivAt_quad_stdField hz0
  have h1 : HasMFDerivAt 𝓘(ℝ, U × V) 𝓘(ℝ, ℝ) (f ∘ χ.symm) z
      ((mfderiv I 𝓘(ℝ, ℝ) f (χ.symm z)).comp (mfderiv 𝓘(ℝ, U × V) I χ.symm z)) :=
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      ((hχ'.contMDiffAt (χ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : f ∘ χ.symm =ᶠ[𝓝 z] fun w => c + quad w :=
    eventually_of_mem (χ.open_target.mem_nhds hz) hfc
  exact (DFunLike.congr_fun ((h1.congr_of_eventuallyEq h2.symm).mfderiv.symm.trans
    (hL.const_add c).hasMFDerivAt.mfderiv) (stdField z)).trans hL1

end Push

end Handle

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N} {f : W.carrier → ℝ}
  {a b : ℝ}

/-- The velocity of a line of a collar, the end of the collar allowed. -/
theorem hasMFDerivWithinAt_collar_line {L : ClosedOrientedManifold m}
    {c : EuclideanHalfSpace 1 × L.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) {φ : ℝ → ℝ} {φ' : ℝ}
    {S : Set ℝ} {t : ℝ} (hφ : HasDerivWithinAt φ φ' S t) (hS : ∀ u ∈ S, 0 ≤ φ u) (ht : t ∈ S)
    (y : L.carrier) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (m + 1)) (fun u => c (halfLineMk (φ u), y)) S t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (φ' • mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk (φ t), y)
          ((EuclideanSpace.single 0 1, 0) :
            TangentSpace ((𝓡∂ 1).prod (𝓡 m)) (halfLineMk (φ t), y)))) := by
  have h1 := (Manifold.hasMFDerivWithinAt_halfLineMk_comp hφ hS ht).prodMk
    (hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 m) y S t)
  have h2 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk (φ t), y)
      (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk (φ t), y)) :=
    ((hc _).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := HasMFDerivAt.comp_hasMFDerivWithinAt t h2 h1
  refine h3.congr_mfderiv (ContinuousLinearMap.ext fun r => ?_)
  have key : ∀ (A : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1))) (v : EuclideanSpace ℝ (Fin 1)) (c₁ c₂ : ℝ),
      A (c₁ • c₂ • v, 0) = c₁ • c₂ • A (v, 0) := fun A v c₁ c₂ => by
    rw [← map_smul, ← map_smul, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero]
  exact key _ _ r φ'

namespace IsMorseFunctionOn

/-- **The field.**  On the collars of height `δ` it is the coordinate field, in a chart it is the
standard field, and the function increases at unit speed along it off the critical point. -/
theorem exists_field (h : IsMorseFunctionOn W f a b) {ρ δ : ℝ}
    (hA : IsCollarAdapted W f a b ρ) (hδ : δ < ρ) {p : W.carrier}
    (hC : {x | IsCriticalPoint (𝓡∂ (m + 1)) f x} = {p}) {k l : ℕ}
    {χ : OpenPartialHomeomorph W.carrier (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))}
    {r : ℝ} (hr : 0 < r) (hp : p ∈ χ.source) (hp0 : χ p = 0)
    (htar : χ.target = {z | Handle.sqNorm z < r})
    (hχ : ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) ∞
      χ χ.source)
    (hχ' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) (𝓡∂ (m + 1)) ∞
      χ.symm χ.target)
    (hquad : ∀ z ∈ χ.target, f (χ.symm z) = f p + Handle.quad z)
    (hlev : ∀ x ∈ χ.source, f x ∈ Ioo (a + ρ) (b - ρ)) :
    ∃ X : (x : W.carrier) → TangentSpace (𝓡∂ (m + 1)) x,
      (∀ x, x ≠ p → ContMDiffAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ (m + 1)) W.carrier)) x) ∧
      (∀ x, x ≠ p → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x (X x) = (1 : ℝ)) ∧
      (∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 ≤ δ →
        X (W.inCollar q) = mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.inCollar q
          ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
            (0 : EuclideanSpace ℝ (Fin m)))) ∧
      (∀ q : EuclideanHalfSpace 1 × N.carrier, q.1.1 0 ≤ δ →
        X (W.outCollar q) = -mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar q
          ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
            (0 : EuclideanSpace ℝ (Fin m)))) ∧
      ∀ z, Handle.sqNorm z < r / 2 → z ≠ 0 →
        X (χ.symm z) = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))
          (𝓡∂ (m + 1)) χ.symm z (Handle.stdField z :
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) z) := by
  classical
  have hf := h.contMDiff
  have hfc : Continuous f := hf.continuous
  let Zc : (x : W.carrier) → TangentSpace (𝓡∂ (m + 1)) x := fun x =>
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) (𝓡∂ (m + 1)) χ.symm (χ x)
      (Handle.stdField (χ x) :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) (χ x))
  have hne0 : ∀ x ∈ χ.source, x ≠ p → χ x ≠ 0 := fun x hx hxp h0 =>
    hxp (χ.injOn hx hp (h0.trans hp0.symm))
  have hZ1 : ∀ x ∈ χ.source, χ x ≠ 0 →
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x (Zc x) = (1 : ℝ) := by
    intro x hx hx0
    have key : ∀ (y : W.carrier) (v : EuclideanSpace ℝ (Fin (m + 1))), y = x →
        mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f y v = (1 : ℝ) →
        mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x v = (1 : ℝ) := by
      rintro y v rfl hv
      exact hv
    exact key _ _ (χ.left_inv hx)
      (Handle.mfderiv_apply_mfderiv_symm_stdField hf hχ' hquad (χ.map_source hx) hx0)
  have hsq : Continuous (Handle.sqNorm :
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) → ℝ) := by
    unfold Handle.sqNorm
    fun_prop
  -- closed and open discs in the chart
  let D : ℝ → Set W.carrier := fun s => χ.symm '' {z | Handle.sqNorm z ≤ s}
  let B : ℝ → Set W.carrier := fun s => χ.source ∩ χ ⁻¹' {z | Handle.sqNorm z < s}
  have hB : ∀ s, IsOpen (B s) := fun s =>
    χ.isOpen_inter_preimage (isOpen_Iio.preimage hsq)
  have hD : ∀ s < r, IsClosed (D s) := by
    intro s hs
    have hsub : {z | Handle.sqNorm z ≤ s} ⊆ χ.target := fun z (hz : Handle.sqNorm z ≤ s) => by
      rw [htar]
      exact hz.trans_lt hs
    refine (IsCompact.image_of_continuousOn ?_ (χ.continuousOn_symm.mono hsub)).isClosed
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_Iic.preimage hsq)
      ((Metric.isBounded_closedBall (x := 0) (r := √s)).subset
        fun z (hz : Handle.sqNorm z ≤ s) => ?_)
    have hz' : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ s := hz
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.2‖]))
      (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.1‖]))
  have hmemD : ∀ {s : ℝ} {x : W.carrier}, s < r → x ∈ D s →
      x ∈ χ.source ∧ Handle.sqNorm (χ x) ≤ s := by
    rintro s _ hs ⟨z, hz, rfl⟩
    have hzt : z ∈ χ.target := by
      rw [htar]
      exact hz.trans_lt hs
    exact ⟨χ.map_target hzt, by rw [χ.right_inv hzt]; exact hz⟩
  -- the conditions on the value of the field at a point
  let t : (x : W.carrier) → Set (TangentSpace (𝓡∂ (m + 1)) x) := fun x =>
    {v | (x ∉ B (r / 4) → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x v = (1 : ℝ)) ∧
      (∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 ≤ δ → W.inCollar q = x →
        (v : EuclideanSpace ℝ (Fin (m + 1))) =
          mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.inCollar q
            ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
              (0 : EuclideanSpace ℝ (Fin m)))) ∧
      (∀ q : EuclideanHalfSpace 1 × N.carrier, q.1.1 0 ≤ δ → W.outCollar q = x →
        (v : EuclideanSpace ℝ (Fin (m + 1))) =
          -mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar q
            ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
              (0 : EuclideanSpace ℝ (Fin m)))) ∧
      (x ∈ χ.source → r / 4 ≤ Handle.sqNorm (χ x) → Handle.sqNorm (χ x) ≤ 3 * r / 4 →
        v = Zc x)}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x v₁ hv₁ v₂ hv₂ c₁ c₂ _ _ hc
    have key : ∀ u : EuclideanSpace ℝ (Fin (m + 1)), c₁ • u + c₂ • u = u := fun u => by
      rw [← add_smul, hc, one_smul]
    refine ⟨fun hx => ?_, fun q hq hqx => ?_, fun q hq hqx => ?_, fun h₁ h₂ h₃ => ?_⟩
    · rw [map_add, map_smul, map_smul, hv₁.1 hx, hv₂.1 hx]
      show c₁ * 1 + c₂ * 1 = 1
      rw [mul_one, mul_one, hc]
    · show c₁ • (v₁ : EuclideanSpace ℝ (Fin (m + 1))) + c₂ • (v₂ : EuclideanSpace ℝ (Fin (m + 1)))
        = _
      rw [hv₁.2.1 q hq hqx, hv₂.2.1 q hq hqx]
      exact key _
    · show c₁ • (v₁ : EuclideanSpace ℝ (Fin (m + 1))) + c₂ • (v₂ : EuclideanSpace ℝ (Fin (m + 1)))
        = _
      rw [hv₁.2.2.1 q hq hqx, hv₂.2.2.1 q hq hqx]
      exact key _
    · rw [hv₁.2.2.2 h₁ h₂ h₃, hv₂.2.2.2 h₁ h₂ h₃]
      exact key _
  have hin : ∀ {q : EuclideanHalfSpace 1 × M.carrier} {y : W.carrier}, q.1.1 0 ≤ δ →
      W.inCollar q = y → f y ≤ a + δ := fun {q} {y} hq hy => by
    rw [← hy, hA.inCollar q (hq.trans_lt hδ)]
    linarith
  have hout : ∀ {q : EuclideanHalfSpace 1 × N.carrier} {y : W.carrier}, q.1.1 0 ≤ δ →
      W.outCollar q = y → b - δ ≤ f y := fun {q} {y} hq hy => by
    rw [← hy, hA.outCollar q (hq.trans_lt hδ)]
    linarith
  have hloc : ∀ x₀ : W.carrier, ∃ U ∈ 𝓝 x₀,
      ∃ s : (x : W.carrier) → TangentSpace (𝓡∂ (m + 1)) x,
        ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞
          (fun x => (⟨x, s x⟩ : TangentBundle (𝓡∂ (m + 1)) W.carrier)) U ∧
        ∀ y ∈ U, s y ∈ t y := by
    intro x₀
    by_cases h1 : f x₀ < a + ρ
    · obtain ⟨q₀, -, -⟩ := hA.exists_inCollar x₀ h1
      have : Nonempty M.carrier := ⟨q₀.2⟩
      refine ⟨f ⁻¹' Iio (a + ρ), (isOpen_Iio.preimage hfc).mem_nhds h1,
        fun y => mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.inCollar
          (Function.invFun W.inCollar y)
          ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
            (0 : EuclideanSpace ℝ (Fin m))), ?_, fun y hy => ?_⟩
      · refine (contMDiffOn_collarField W.isLocalDiffeomorph_inCollar
          W.injective_inCollar).mono fun y hy => ?_
        obtain ⟨q, -, rfl⟩ := hA.exists_inCollar y hy
        exact mem_range_self q
      · obtain ⟨q, hq, rfl⟩ := hA.exists_inCollar y hy
        have hg : Function.invFun W.inCollar (W.inCollar q) = q :=
          Function.leftInverse_invFun W.injective_inCollar q
        refine ⟨fun _ => ?_, fun q' _ hq' => ?_, fun q' _ hq' => ?_, fun hy' _ _ => ?_⟩
        · beta_reduce
          rw [hg]
          exact hA.mfderiv_inCollar hf hq
        · beta_reduce
          rw [hg, W.injective_inCollar hq']
        · exact (W.inCollar_ne_outCollar q q' hq'.symm).elim
        · exact absurd hy (not_lt.2 (hlev _ hy').1.le)
    by_cases h2 : b - ρ < f x₀
    · obtain ⟨q₀, -, -⟩ := hA.exists_outCollar x₀ h2
      have : Nonempty N.carrier := ⟨q₀.2⟩
      refine ⟨f ⁻¹' Ioi (b - ρ), (isOpen_Ioi.preimage hfc).mem_nhds h2,
        fun y => -mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar
          (Function.invFun W.outCollar y)
          ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
            (0 : EuclideanSpace ℝ (Fin m))), ?_, fun y hy => ?_⟩
      · refine ((contMDiffOn_collarField W.isLocalDiffeomorph_outCollar
          W.injective_outCollar).mono fun y hy => ?_).neg_section
        obtain ⟨q, -, rfl⟩ := hA.exists_outCollar y hy
        exact mem_range_self q
      · obtain ⟨q, hq, rfl⟩ := hA.exists_outCollar y hy
        have hg : Function.invFun W.outCollar (W.outCollar q) = q :=
          Function.leftInverse_invFun W.injective_outCollar q
        refine ⟨fun _ => ?_, fun q' _ hq' => ?_, fun q' _ hq' => ?_, fun hy' _ _ => ?_⟩
        · beta_reduce
          rw [hg, map_neg, hA.mfderiv_outCollar hf hq]
          exact neg_neg (1 : ℝ)
        · exact (W.inCollar_ne_outCollar q' q hq').elim
        · beta_reduce
          rw [hg, W.injective_outCollar hq']
        · exact absurd hy (not_lt.2 (hlev _ hy').2.le)
    by_cases h3 : x₀ = p
    · subst h3
      refine ⟨B (r / 4), (hB _).mem_nhds ⟨hp, ?_⟩, fun _ => 0,
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ (m + 1)))).contMDiffOn, fun y hy => ?_⟩
      · rw [mem_preimage, hp0]
        show Handle.sqNorm _ < r / 4
        rw [(Handle.sqNorm_eq_zero_iff _).2 rfl]
        positivity
      · exact ⟨fun hy' => absurd hy hy',
          fun q hq hqy => absurd (hlev y hy.1).1 (not_lt.2 ((hin hq hqy).trans (by linarith))),
          fun q hq hqy => absurd (hlev y hy.1).2
            (not_lt.2 ((show b - ρ ≤ b - δ by linarith).trans (hout hq hqy))),
          fun _ h' _ => absurd (show Handle.sqNorm (χ y) < r / 4 from hy.2) (not_lt.2 h')⟩
    by_cases h4 : x₀ ∈ χ.source
    · refine ⟨χ.source ∩ χ ⁻¹' {0}ᶜ,
        (χ.isOpen_inter_preimage isOpen_compl_singleton).mem_nhds ⟨h4, hne0 _ h4 h3⟩, Zc,
        Handle.contMDiffOn_mfderiv_symm_stdField hχ hχ', fun y hy => ?_⟩
      exact ⟨fun _ => hZ1 y hy.1 hy.2,
        fun q hq hqy => absurd (hlev y hy.1).1 (not_lt.2 ((hin hq hqy).trans (by linarith))),
        fun q hq hqy => absurd (hlev y hy.1).2
          (not_lt.2 ((show b - ρ ≤ b - δ by linarith).trans (hout hq hqy))),
        fun _ _ _ => rfl⟩
    · have hne : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x₀ ≠ 0 := fun h0 => h3 <| by
        have : x₀ ∈ ({p} : Set W.carrier) :=
          hC ▸ ⟨(hf x₀).mdifferentiableAt (by simp), h0⟩
        exact this
      obtain ⟨U, hU, Y, hY, hY1⟩ := Manifold.exists_local_field_mfderiv_eq_one hf hne
      refine ⟨U ∩ ((D (3 * r / 4))ᶜ ∩ f ⁻¹' Ioo (a + δ) (b - δ)),
        inter_mem hU (((hD _ (by linarith)).isOpen_compl.inter
          (isOpen_Ioo.preimage hfc)).mem_nhds ⟨fun hx => h4 (hmemD (by linarith) hx).1,
            by linarith, by linarith⟩),
        Y, hY.mono inter_subset_left, fun y hy => ?_⟩
      exact ⟨fun _ => hY1 y hy.1, fun q hq hqy => absurd hy.2.2.1 (not_lt.2 (hin hq hqy)),
        fun q hq hqy => absurd hy.2.2.2 (not_lt.2 (hout hq hqy)),
        fun h₁ _ h₃ => absurd ⟨χ y, h₃, χ.left_inv h₁⟩ hy.2.1⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡∂ (m + 1))
    (TangentSpace (𝓡∂ (m + 1))) (n := ⊤) t ht hloc
  -- the chart field on a disc, the glued field elsewhere
  let X : (x : W.carrier) → TangentSpace (𝓡∂ (m + 1)) x := fun x =>
    if x ∈ D (r / 2) then Zc x else s x
  have hXs : ∀ x, x ∉ D (r / 2) → X x = s x := fun x hx => if_neg hx
  have hXZ : ∀ x ∈ B (3 * r / 4), X x = Zc x := by
    intro x hx
    by_cases hxD : x ∈ D (r / 2)
    · exact if_pos hxD
    · rw [hXs x hxD]
      have h2 : r / 2 < Handle.sqNorm (χ x) :=
        not_le.1 fun hle => hxD ⟨χ x, hle, χ.left_inv hx.1⟩
      exact (hs x).2.2.2 hx.1 (by linarith) (le_of_lt hx.2)
  refine ⟨X, fun x hx => ?_, fun x hx => ?_, fun q hq => ?_, fun q hq => ?_, fun z hz hz0 => ?_⟩
  · by_cases hxD : x ∈ D (r / 2)
    · obtain ⟨hxs, hxr⟩ := hmemD (by linarith) hxD
      have hxB : x ∈ B (3 * r / 4) := ⟨hxs, show Handle.sqNorm (χ x) < _ by linarith⟩
      refine ((Handle.contMDiffOn_mfderiv_symm_stdField hχ hχ').contMDiffAt
        ((χ.isOpen_inter_preimage isOpen_compl_singleton).mem_nhds
          ⟨hxs, hne0 x hxs hx⟩)).congr_of_eventuallyEq ?_
      filter_upwards [(hB _).mem_nhds hxB] with y hy
      rw [hXZ y hy]
    · refine (s.contMDiff x).congr_of_eventuallyEq ?_
      filter_upwards [(hD _ (by linarith)).isOpen_compl.mem_nhds hxD] with y hy
      rw [hXs y hy]
  · by_cases hxD : x ∈ D (r / 2)
    · obtain ⟨hxs, hxr⟩ := hmemD (by linarith) hxD
      rw [show X x = Zc x from if_pos hxD]
      exact hZ1 x hxs (hne0 x hxs hx)
    · rw [hXs x hxD]
      exact (hs x).1 fun hxB => hxD ⟨χ x,
        show Handle.sqNorm (χ x) ≤ r / 2 by linarith [show Handle.sqNorm (χ x) < r / 4 from hxB.2],
        χ.left_inv hxB.1⟩
  · rw [hXs _ fun hx => absurd (hlev _ (hmemD (by linarith) hx).1).1
      (not_lt.2 ((hin hq rfl).trans (by linarith)))]
    exact (hs _).2.1 q hq rfl
  · rw [hXs _ fun hx => absurd (hlev _ (hmemD (by linarith) hx).1).2
      (not_lt.2 ((show b - ρ ≤ b - δ by linarith).trans (hout hq rfl)))]
    exact (hs _).2.2.1 q hq rfl
  · have hzt : z ∈ χ.target := by
      rw [htar]
      show Handle.sqNorm z < r
      linarith
    rw [hXZ _ ⟨χ.map_target hzt, by
      rw [mem_preimage, χ.right_inv hzt]; show Handle.sqNorm z < _; linarith⟩]
    exact congrArg (fun w => (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))
      (𝓡∂ (m + 1)) χ.symm w (Handle.stdField w :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) w) :
          EuclideanSpace ℝ (Fin (m + 1)))) (χ.right_inv hzt)

/-- **The slab of a Morse function with one critical point.**  If the function is quadratic in a
chart at its only critical point, there are a field making the bordism a slab between its two
ends and a Morse chart of the function and the field. -/
theorem exists_isSlab (h : IsMorseFunctionOn W f a b) {p : W.carrier}
    (hC : {x | IsCriticalPoint (𝓡∂ (m + 1)) f x} = {p}) {k l : ℕ}
    (hq : HasQuadraticChart (𝓡∂ (m + 1)) f p k l) :
    ∃ (X : (x : W.carrier) → TangentSpace (𝓡∂ (m + 1)) x)
      (χ : OpenPartialHomeomorph W.carrier
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))) (r : ℝ),
      Handle.IsSlab (𝓡∂ (m + 1)) (𝓡 m) f X p a b W.inCollar W.outCollar ∧
        Handle.IsMorseChart (𝓡∂ (m + 1)) f X p χ r := by
  obtain ⟨χ₀, r₀, hp₀, hp00, hr₀, htar₀, hs₀, hs₀', hquad₀⟩ := hq
  have hpc : p ∈ {x | IsCriticalPoint (𝓡∂ (m + 1)) f x} := hC.ge (mem_singleton p)
  obtain ⟨hpa, hpb⟩ := h.mem_Ioo p fun hb =>
    ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint p).1 (h.isInteriorPoint hpc) hb
  obtain ⟨ρ₀, hA₀⟩ :=
    exists_isCollarAdapted h.contMDiff.continuous h.lt h.inCollar h.outCollar h.mem_Ioo
  obtain ⟨ρ, hρ, hρ₀, hρa, hρb⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ a + ρ < f p ∧ f p < b - ρ :=
    ⟨min ρ₀ (min ((f p - a) / 2) ((b - f p) / 2)),
      lt_min hA₀.pos (lt_min (by linarith) (by linarith)), min_le_left _ _,
      by linarith [(min_le_right ρ₀ _).trans (min_le_left ((f p - a) / 2) ((b - f p) / 2))],
      by linarith [(min_le_right ρ₀ _).trans (min_le_right ((f p - a) / 2) ((b - f p) / 2))]⟩
  have hA : IsCollarAdapted W f a b ρ := by
    refine ⟨hρ, by linarith [hA₀.lt], fun q hq => hA₀.inCollar q (hq.trans_le hρ₀),
      fun q hq => hA₀.outCollar q (hq.trans_le hρ₀), fun w hw => ?_, fun w hw => ?_,
      hA₀.mem_Icc⟩
    · obtain ⟨q, hq, rfl⟩ := hA₀.exists_inCollar w (by linarith)
      exact ⟨q, by linarith [hA₀.inCollar q hq], rfl⟩
    · obtain ⟨q, hq, rfl⟩ := hA₀.exists_outCollar w (by linarith)
      exact ⟨q, by linarith [hA₀.outCollar q hq], rfl⟩
  obtain ⟨χ, r, hp, hp0, hr, htar, hs, hs', hχ⟩ := exists_shrink hp₀ hp00 hs₀ hs₀'
    ((isOpen_Ioo.preimage h.contMDiff.continuous).mem_nhds
      (show f p ∈ Ioo (a + ρ) (b - ρ) from ⟨hρa, hρb⟩))
  have hquad : ∀ z ∈ χ.target, f (χ.symm z) = f p + Handle.quad z := fun z hz => by
    obtain ⟨h1, h2, -⟩ := hχ z hz
    rw [h2]
    exact hquad₀ z h1
  obtain ⟨X, hXs, hX1, hXin, hXout, hXχ⟩ := h.exists_field hA (δ := ρ / 2) (by linarith) hC hr hp
    hp0 htar hs hs' hquad fun x hx => by
      have h1 := (hχ (χ x) (χ.map_source hx)).2.2
      rwa [χ.left_inv hx] at h1
  have hinl : ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ρ / 2 → W.inCollar q ≠ p := by
    intro q hq he
    rw [← he, hA.inCollar q (by linarith)] at hρa
    linarith
  have houtl : ∀ q : EuclideanHalfSpace 1 × N.carrier, q.1.1 0 < ρ / 2 → W.outCollar q ≠ p := by
    intro q hq he
    rw [← he, hA.outCollar q (by linarith)] at hρb
    linarith
  have hcoord : ∀ u : ℝ, 0 ≤ u → (halfLineMk u).1 0 = u := fun u hu =>
    halfLineCoord_mk_of_nonneg hu
  let S : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) :=
    {z | Handle.sqNorm z < r / 2}
  have hS : IsOpen S := isOpen_lt (by unfold Handle.sqNorm; fun_prop) continuous_const
  refine ⟨X, χ.restrOpen (χ.source ∩ χ ⁻¹' S) (χ.isOpen_inter_preimage hS), r / 2,
    { contMDiff := h.contMDiff
      mem_Icc := hA.mem_Icc
      lt_apply := hpa
      apply_lt := hpb
      contMDiffAt := hXs
      mfderiv_apply := hX1
      bottom := ?_
      top := ?_
      cutoff := ?_ }, ?_⟩
  · refine ⟨ρ / 2, by linarith, W.injective_inCollar.injOn,
      fun q hq => ⟨W.isLocalDiffeomorph_inCollar q, hA.inCollar q (by linarith)⟩, fun x hx => ?_,
      fun s₁ s₂ y h0 h12 h2 => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := hA.exists_inCollar x (by linarith)
      refine ⟨q.2, ?_⟩
      rw [hA.inCollar q hq, add_sub_cancel_left]
      exact congrArg W.inCollar (Prod.ext (halfLineMk_coord q.1) rfl)
    · have hnn : ∀ u ∈ Icc 0 (s₂ - s₁), 0 ≤ s₁ + u := fun u hu => by linarith [hu.1]
      refine ⟨sub_nonneg.2 h12, fun u => W.inCollar (halfLineMk (s₁ + u), y), by simp, by simp,
        fun u hu => ?_, fun u hu => hinl _ ?_⟩
      · have h3 := hasMFDerivWithinAt_collar_line W.isLocalDiffeomorph_inCollar
          (((hasDerivWithinAt_id u (Icc 0 (s₂ - s₁))).const_add s₁)) hnn hu y
        refine h3.congr_mfderiv ?_
        congr 1
        rw [one_smul]
        exact (hXin (halfLineMk (s₁ + u), y)
          (by rw [hcoord _ (hnn u hu)]; linarith [hu.2])).symm
      · rw [hcoord _ (hnn u hu)]
        linarith [hu.2]
  · refine ⟨ρ / 2, by linarith, W.injective_outCollar.injOn,
      fun q hq => ⟨W.isLocalDiffeomorph_outCollar q, hA.outCollar q (by linarith)⟩,
      fun x hx => ?_, fun s₁ s₂ y h2 h21 h1 => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := hA.exists_outCollar x (by linarith)
      refine ⟨q.2, ?_⟩
      rw [hA.outCollar q hq, sub_sub_cancel]
      exact congrArg W.outCollar (Prod.ext (halfLineMk_coord q.1) rfl)
    · have hnn : ∀ u ∈ Icc 0 (s₁ - s₂), 0 ≤ s₁ - u := fun u hu => by linarith [hu.2]
      refine ⟨sub_nonneg.2 h21, fun u => W.outCollar (halfLineMk (s₁ - u), y), by simp, by simp,
        fun u hu => ?_, fun u hu => houtl _ ?_⟩
      · have h3 := hasMFDerivWithinAt_collar_line W.isLocalDiffeomorph_outCollar
          (((hasDerivWithinAt_id u (Icc 0 (s₁ - s₂))).const_sub s₁)) hnn hu y
        refine h3.congr_mfderiv ?_
        congr 1
        rw [neg_one_smul]
        exact (hXout (halfLineMk (s₁ - u), y)
          (by rw [hcoord _ (hnn u hu)]; linarith [hu.1])).symm
      · rw [hcoord _ (hnn u hu)]
        linarith [hu.1]
  · intro K hK hKp
    -- cut the field off outside a compact neighbourhood of `K`
    have hO : IsOpen (f ⁻¹' Ioo a b ∩ {p}ᶜ) :=
      (isOpen_Ioo.preimage h.contMDiff.continuous).inter isOpen_compl_singleton
    obtain ⟨T, hT, hKT, hTO⟩ := exists_compact_between hK.isCompact hO
      fun x hx => ⟨(hKp x hx).2, (hKp x hx).1⟩
    obtain ⟨φ, hφ1, hφ0, -⟩ :=
      exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ (m + 1)) (n := ⊤) hK hKT
    let Y : (x : W.carrier) → TangentSpace (𝓡∂ (m + 1)) x := fun x => φ x • X x
    have hY : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞
        (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡∂ (m + 1)) W.carrier)) := by
      intro x
      by_cases hx : x ∈ T
      · exact (φ.contMDiff x).smul_section (hXs x (hTO hx).2)
      · refine (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ (m + 1))) x).congr_of_eventuallyEq
          ?_
        filter_upwards [hT.isClosed.isOpen_compl.mem_nhds hx] with y hy
        simp [Y, hφ0 y hy, Bundle.zeroSection]
    have hTint : ∀ x ∈ T, (𝓡∂ (m + 1)).IsInteriorPoint x := fun x hx => by
      refine ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb => ?_
      have hb' : x ∈ (𝓡∂ (m + 1)).boundary W.carrier := hb
      have h1 : f x ∈ Ioo a b := (hTO hx).1
      rw [W.boundary_eq] at hb'
      rcases hb' with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · rw [hA.inCollar q (by rw [show q.1.1 0 = 0 from hq]; exact hρ),
          show q.1.1 0 = 0 from hq, add_zero] at h1
        exact h1.1.false
      · rw [hA.outCollar q (by rw [show q.1.1 0 = 0 from hq]; exact hρ),
          show q.1.1 0 = 0 from hq, sub_zero] at h1
        exact h1.2.false
    obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, -, -, -⟩ :=
      exists_contMDiff_flow hY hT hTint fun x hx => by simp [Y, hφ0 x hx]
    refine ⟨Θ, interior {x | φ x = 1}, hΘ, hΘ0, hΘadd, isOpen_interior,
      fun x hx => mem_interior_iff_mem_nhds.2 (hφ1.filter_mono (nhds_le_nhdsSet hx)),
      fun x t₁ t₂ ht12 hV => ⟨sub_nonneg.2 ht12, (fun r => Θ r x) ∘ (· + t₁), by simp, by simp,
        fun u hu => ?_, fun u hu he => ?_⟩⟩
    · have h1 : u + t₁ ∈ Icc t₁ t₂ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h2 := ((hΘc x).comp_add t₁) u
      refine h2.hasMFDerivWithinAt.congr_mfderiv ?_
      congr 1
      show φ (Θ (u + t₁) x) • X (Θ (u + t₁) x) = _
      rw [show φ (Θ (u + t₁) x) = 1 from interior_subset (s := {x | φ x = 1}) (hV _ h1), one_smul]
      rfl
    · have h1 : u + t₁ ∈ Icc t₁ t₂ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h2 : φ (Θ (u + t₁) x) = 1 := interior_subset (s := {x | φ x = 1}) (hV _ h1)
      have h3 : Θ (u + t₁) x = p := he
      rw [h3, hφ0 p fun hpT => (hTO hpT).2 rfl] at h2
      exact zero_ne_one h2
  · refine ⟨⟨hp, hp, ?_⟩, hp0, by linarith, ?_, hs.mono fun x hx => hx.1, hs'.mono ?_, ?_, ?_⟩
    · show Handle.sqNorm (χ p) < r / 2
      rw [hp0, (Handle.sqNorm_eq_zero_iff _).2 rfl]
      positivity
    · ext z
      show z ∈ χ.target ∧ χ.symm z ∈ χ.source ∩ χ ⁻¹' S ↔ z ∈ S
      constructor
      · rintro ⟨hz, -, hz'⟩
        rwa [mem_preimage, χ.right_inv hz] at hz'
      · intro hz
        have hzt : z ∈ χ.target := by
          rw [htar]
          exact show Handle.sqNorm z < r from lt_trans hz (by linarith)
        exact ⟨hzt, χ.map_target hzt, by rwa [mem_preimage, χ.right_inv hzt]⟩
    · exact fun z hz => hz.1
    · exact fun z hz => hquad z hz.1
    · intro z hz hz0
      have hz' := hz.2.2
      rw [mem_preimage, χ.right_inv hz.1] at hz'
      exact hXχ z hz' hz0

end IsMorseFunctionOn

end BordismPresentation
