/-
The normal operator of a holomorphic curve near a puncture.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LinearisedFlow
import Canon.Lemmas.FloerApplications.Taubes.Frames.CoordinateEquation
import Canon.Lemmas.FloerApplications.Taubes.Frames.EndLift
import Canon.Lemmas.FloerApplications.Taubes.Frames.FrameOperator
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# The normal operator near a puncture

Near a puncture an immersed holomorphic curve has a frame of the normal bundle that comes from a
section `ψ` of the contact planes.  In coordinates near the orbit the term of order zero of the
normal operator in this frame is given by the curve and its differential.

## Main definitions

* `FarFloer.Taubes.fieldMultiple K W`: the complex multiples of a vector field in coordinates.

## Main results

* `FarFloer.Taubes.framePotential_endMap`: the term of order zero.
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold3 Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {T : ℝ} {Ψ : ℝ × ℂ → M}

/-- The differential of the coordinates near an orbit. -/
theorem fderiv_modelDeriv_eq (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) (q x : ℝ × ℝ × ℂ) :
    (fderiv ℝ (fun q : ℝ × ℝ × ℂ => T * q.1) q x, modelDeriv (fun q : ℝ × ℝ × ℂ => Ψ q.2) q x) =
      tubeDeriv T Ψ q.2 x := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℂ => T * q.1)
      (T • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)) q := hasFDerivAt_fst.const_mul T
  have h2 := ((hΨ.mdifferentiable (by simp)) q.2).hasMFDerivAt.comp q
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).hasMFDerivAt
  rw [h1.fderiv, tubeDeriv_apply]
  exact Prod.ext rfl (congrArg (fun L : ℝ × ℝ × ℂ →L[ℝ] Space => L x) h2.mfderiv)

variable [IsManifold (𝓡 3) ∞ M]

/-- Smooth vector fields in local coordinates. -/
theorem exists_fieldInCoordinates {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Ψ : V → M} {ψ : (x : M) → TangentSpace (𝓡 3) x}
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hΨ : ContMDiff 𝓘(ℝ, V) (𝓡 3) ∞ Ψ) :
    ∃ W : V → V, ∀ q, Function.Bijective (modelDeriv Ψ q) →
      ContDiffAt ℝ ∞ W q ∧ ∀ᶠ q' in 𝓝 q, modelDeriv Ψ q' (W q') = ψ (Ψ q') := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hi {q : V} (hq : Function.Bijective (modelDeriv Ψ q)) :
      (mfderiv 𝓘(ℝ, V) (𝓡 3) Ψ q).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective (modelDeriv Ψ q) (LinearMap.ker_eq_bot.2 hq.1)
      (LinearMap.range_eq_top.2 hq.2), rfl⟩
  refine ⟨VectorField.mpullback 𝓘(ℝ, V) (𝓡 3) Ψ ψ, fun q hq => ⟨?_, ?_⟩⟩
  · exact contMDiffAt_vectorSpace_iff_contDiffAt.1
      (ContMDiffAt.mpullback_vectorField_preimage (hψ (Ψ q)) (hΨ q) (hi hq) (by simp))
  · filter_upwards [Manifold.eventually_bijective_mfderiv (hΨ.contMDiffAt.of_le (by simp)) hq]
      with q' hq'
    exact (hi hq').self_apply_inverse _

/-- The complex multiples of the vector field `W` in coordinates near an orbit. -/
def fieldMultiple (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (W : ℝ × ℂ → ℝ × ℂ) (q : ℝ × ℂ) :
    ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  reCLM.smulRight (0, W q) + imCLM.smulRight (K q (0, W q))

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {W : ℝ × ℂ → ℝ × ℂ} {q : ℝ × ℂ}

theorem fieldMultiple_apply (c : ℂ) :
    fieldMultiple K W q c = c.re • (0, W q) + c.im • K q (0, W q) := rfl

theorem apply_fieldMultiple (hK : ∀ x, K q (K q x) = -x) (c : ℂ) :
    K q (fieldMultiple K W q c) = fieldMultiple K W q (I * c) := by
  rw [fieldMultiple_apply, fieldMultiple_apply, map_add, map_smul, map_smul, hK, I_mul_re, I_mul_im]
  module

theorem contDiffAt_fieldMultiple (hK : ContDiff ℝ ∞ K) (hW : ContDiffAt ℝ ∞ W q) :
    ContDiffAt ℝ ∞ (fieldMultiple K W) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q => ((0, W q) : ℝ × ℝ × ℂ)) q := contDiffAt_const.prodMk hW
  have h2 (L : ℂ →L[ℝ] ℝ) {f : ℝ × ℂ → ℝ × ℝ × ℂ} (hf : ContDiffAt ℝ ∞ f q) :
      ContDiffAt ℝ ∞ (fun q => L.smulRight (f q)) q :=
    (ContinuousLinearMap.smulRightL ℝ ℂ (ℝ × ℝ × ℂ) L).contDiff.contDiffAt.comp q hf
  exact (h2 _ h1).add (h2 _ (hK.contDiffAt.clm_apply h1))

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}

theorem tubeDeriv_fieldMultiple (h : (tubeDeriv T Ψ q).comp (K q) =
      (complexStructure α J (Ψ q)).comp (tubeDeriv T Ψ q))
    (hW : modelDeriv Ψ q (W q) = ψ (Ψ q)) (c : ℂ) :
    tubeDeriv T Ψ q (fieldMultiple K W q c) = complexLine α J (Ψ q) (0, ψ (Ψ q)) c := by
  have h1 : tubeDeriv T Ψ q (0, W q) = (0, ψ (Ψ q)) := Prod.ext (mul_zero T) hW
  have h2 := congrArg (fun L => L (0, W q)) h
  simp only [ContinuousLinearMap.comp_apply, h1] at h2
  rw [fieldMultiple_apply, map_add, map_smul, map_smul, h1, h2]
  rfl

variable {v : Parametrisation M} {p : v.Domain} {s : ℤˣ} {θ R : ℝ} {U : ℂ → ℝ × ℝ × ℂ}
  {X : v.Domain → ℂ} {b : ℂ → ℂ} {Ω : Set ℂ} {ζ : ℂ} {k : ℤ}

/-- **The linearised equation near a puncture** along a multiple of the section `ψ` of the contact
planes that turns `k` times. -/
theorem linearisedEquation_endSection (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hE : IsCoordinate v X (endMap v p s) b Ω) (hζ : ζ ∈ Ω) (hU : IsEndLift v p s θ T Ψ K U R)
    (hR : R < s * ζ.re) (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) (hK : ContDiff ℝ ∞ K)
    (hKK : ∀ q x, K q (K q x) = -x) (hW : ContDiffAt ℝ ∞ W (U ζ).2)
    (hq : ∀ᶠ q in 𝓝 (U ζ).2, (tubeDeriv T Ψ q).comp (K q) =
      (complexStructure α J (Ψ q)).comp (tubeDeriv T Ψ q) ∧ modelDeriv Ψ q (W q) = ψ (Ψ q))
    (hk : ∀ᶠ ζ' in 𝓝 ζ, endTurn v p s k (endMap v p s ζ') = exp (2 * Real.pi * k * ζ'.im * I))
    (c : ℂ) :
    linearisedEquation α J v (fun z => complexLine α J (v.map z).2 (0, ψ (v.map z).2)
        (endTurn v p s k z * c)) (endMap v p s ζ) (conj (b ζ) * X (endMap v p s ζ)) =
      tubeDeriv T Ψ (U ζ).2 (zeroOrderTerm K (fieldMultiple K W) (U ζ).2 (fderiv ℝ U ζ)
        (exp (2 * Real.pi * k * ζ.im * I) * c) - (2 * Real.pi * k : ℝ) •
          fieldMultiple K W (U ζ).2 (exp (2 * Real.pi * k * ζ.im * I) * c)) := by
  have hΩ : IsOpen {ζ : ℂ | R < s * ζ.re} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_re)
  have hUd : HasFDerivAt U (fderiv ℝ U ζ) ζ :=
    ((hU.contDiffOn.contDiffAt (hΩ.mem_nhds hR)).differentiableAt (by simp)).hasFDerivAt
  set q := (U ζ).2 with hqd
  set A := fderiv ℝ U ζ
  let g (ζ : ℂ) : ℂ := exp (2 * Real.pi * k * ζ.im * I) * c
  have hg : HasFDerivAt g (imCLM.smulRight (2 * Real.pi * k * I * g ζ)) ζ := by
    have h1 : HasDerivAt (fun t : ℝ => exp (2 * Real.pi * k * t * I) * c)
        (2 * Real.pi * k * I * g ζ) ζ.im :=
      ((((hasDerivAt_id ζ.im).ofReal_comp.const_mul (2 * Real.pi * k : ℂ)).mul_const
        I).cexp.mul_const c).congr_deriv (by simp [g]; ring)
    refine (h1.hasFDerivAt.comp ζ imCLM.hasFDerivAt).congr_fderiv ?_
    ext
    simp
  let F := fieldMultiple K W
  have hF : HasFDerivAt F (fderiv ℝ F q) q :=
    ((contDiffAt_fieldMultiple hK hW).differentiableAt (by simp)).hasFDerivAt
  have hξ : HasFDerivAt (fun ζ => F (U ζ).2 (g ζ)) _ ζ := (hF.comp ζ hUd.snd).clm_apply hg
  have key := hE.linearisedEquation_eq hζ hα hJ (a := fun x : ℝ × ℝ × ℂ => T * x.1)
    (Ψ := fun x : ℝ × ℝ × ℂ => Ψ x.2) (K := fun x => K x.2) (U := U) (ξ := fun ζ => F (U ζ).2 (g ζ))
    (η := fun z => complexLine α J (v.map z).2 (0, ψ (v.map z).2) (endTurn v p s k z * c))
    (by fun_prop) ((hΨ.comp contDiff_snd.contMDiff) _)
    (((hK.comp contDiff_snd).differentiable (by simp)) _) ?_ ?_ ?_ hUd hξ ?_
  · rw [fderiv_modelDeriv_eq hΨ] at key
    refine key.trans (congrArg (tubeDeriv T Ψ q) ?_)
    have h1 : fderiv ℝ (fun x : ℝ × ℝ × ℂ => K x.2) (U ζ) =
        (fderiv ℝ K q).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)) :=
      ((hK.differentiable (by simp) q).hasFDerivAt.comp (U ζ) hasFDerivAt_snd).fderiv
    have h2 : K q (F q (2 * Real.pi * k * I * g ζ)) = -((2 * Real.pi * k : ℝ) • F q (g ζ)) := by
      rw [apply_fieldMultiple (hKK q), ← map_smul, ← map_neg, real_smul]
      congr 1
      push_cast
      linear_combination 2 * Real.pi * k * g ζ * I_mul_I
    rw [h1]
    change F q ((1 : ℂ).im • (2 * Real.pi * k * I * g ζ)) + fderiv ℝ F q (A 1).2 (g ζ) +
        K q (F q (I.im • (2 * Real.pi * k * I * g ζ)) + fderiv ℝ F q (A I).2 (g ζ)) +
          fderiv ℝ K q (F q (g ζ)).2 (A I) = fderiv ℝ F q (A 1).2 (g ζ) +
        K q (fderiv ℝ F q (A I).2 (g ζ)) + fderiv ℝ K q (F q (g ζ)).2 (A I) -
      (2 * Real.pi * k : ℝ) • F q (g ζ)
    rw [one_im, zero_smul, map_zero, I_im, one_smul, map_add, h2]
    abel
  · filter_upwards [(continuous_snd.tendsto (U ζ)).eventually hq] with x hx y
    rw [fderiv_modelDeriv_eq hΨ, fderiv_modelDeriv_eq hΨ]
    exact (congrArg (fun L => L y) hx.1).symm
  · filter_upwards [hΩ.mem_nhds hR] with ζ' h1
    exact hU.map_endMap h1
  · filter_upwards [hΩ.mem_nhds hR, hk, hUd.continuousAt.snd.eventually hq] with ζ' h1 h2 h3
    rw [fderiv_modelDeriv_eq hΨ, tubeDeriv_fieldMultiple h3.1 h3.2, h2, hU.map_endMap h1]
  · intro w
    have h1 : A 1 + K q (A I) = 0 := hU.holomorphic hR
    have h2 := congrArg (K q) h1
    rw [map_add, hKK, map_zero] at h2
    have h3 (w : ℂ) : A w = w.re • A 1 + w.im • A I := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    change A w + K q (A (I * w)) = 0
    rw [h3 w, h3 (I * w), I_mul_re, I_mul_im, map_add, map_smul, map_smul]
    linear_combination (norm := module) w.re • h1 - w.im • h2

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the curve near a puncture. -/
theorem IsEndLift.curveDeriv_eq (hv : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map
      (endMap v p s ζ)) (hE : IsCoordinate v X (endMap v p s) b Ω) (hζ : ζ ∈ Ω)
    (hU : IsEndLift v p s θ T Ψ K U R) (hR : R < s * ζ.re) (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ)
    (w : ℂ) : curveDeriv v (endMap v p s ζ) (conj (b ζ) * X (endMap v p s ζ) * w) =
      tubeDeriv T Ψ (U ζ).2 (fderiv ℝ U ζ w) :=
  hU.curveDeriv_endMap hv (hE.hasMFDerivAt hζ) hR hΨ w

/-- **The term of order zero near a puncture** in a frame that turns `k` times against `ψ`. -/
theorem framePotential_endMap (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : v.IsCurve α J) (hi : Function.Injective (curveDeriv v (endMap v p s ζ)))
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    {e : v.Domain → ℝ × Space} (he : IsSmoothAlong v e v.interior)
    (hn : ∀ᶠ z in 𝓝 (endMap v p s ζ), normalPart α J v z (e z) = e z)
    (he0 : e (endMap v p s ζ) ≠ 0)
    (hE : IsCoordinate v X (endMap v p s) b Ω) (hζ : ζ ∈ Ω) (hU : IsEndLift v p s θ T Ψ K U R)
    (hR : R < s * ζ.re) (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) (hK : ContDiff ℝ ∞ K)
    (hKK : ∀ q x, K q (K q x) = -x) (hW : ContDiffAt ℝ ∞ W (U ζ).2)
    (hq : ∀ᶠ q in 𝓝 (U ζ).2, (tubeDeriv T Ψ q).comp (K q) =
      (complexStructure α J (Ψ q)).comp (tubeDeriv T Ψ q) ∧ modelDeriv Ψ q (W q) = ψ (Ψ q))
    (hk : ∀ᶠ ζ' in 𝓝 ζ, endTurn v p s k (endMap v p s ζ') = exp (2 * Real.pi * k * ζ'.im * I))
    (hek : ∀ᶠ y in 𝓝 (endMap v p s ζ), e y = complexLine α J (v.map y).2
      (normalPart α J v y (0, ψ (v.map y).2)) (endTurn v p s k y))
    (hA : ((fderiv ℝ U ζ).coprod (fieldMultiple K W (U ζ).2)).IsInvertible) (c : ℂ) :
    b ζ * framePotential α J v e X (endMap v p s ζ) c = (exp (2 * Real.pi * k * ζ.im * I))⁻¹ *
      normalCoefficient K (fieldMultiple K W) (U ζ).2 (fderiv ℝ U ζ)
        (exp (2 * Real.pi * k * ζ.im * I) * c) - 2 * Real.pi * k * c := by
  have : T2Space v.Domain := hv.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  have hh := hv.2.2.2.2.2.1
  have hvo : IsOpen v.interior := v.punctures.finite_toSet.isClosed.isOpen_compl
  set z := endMap v p s ζ with hzd
  have hz : z ∈ v.interior := hE.mem_interior hζ
  have h0 : curveDeriv v z 1 ≠ 0 := fun h =>
    one_ne_zero (α := ℂ) (hi (h.trans (map_zero _).symm))
  set u := exp (2 * Real.pi * k * ζ.im * I) with hu
  set N := normalCoefficient K (fieldMultiple K W) (U ζ).2 (fderiv ℝ U ζ)
  let r (y : v.Domain) : ℝ × Space := (0, ψ (v.map y).2)
  let η (y : v.Domain) : ℝ × Space := complexLine α J (v.map y).2 (r y) (endTurn v p s k y * c)
  let Q := quotientMap α J (v.map z).2 (e z)
  have hu0 : u ≠ 0 := exp_ne_zero _
  have hku : endTurn v p s k z = u := hk.self_of_nhds
  have hez : e z = complexLine α J (v.map z).2 (normalPart α J v z (r z)) u :=
    hku ▸ hek.self_of_nhds
  have hQe : Q (e z) = 1 := quotientMap_self hα hJ _ he0
  -- the section of the contact planes
  have h3 : Q (r z) = u⁻¹ := by
    have h4 : complexLine α J (v.map z).2 (e z) u⁻¹ = normalPart α J v z (r z) := by
      rw [hez, complexLine_complexLine hα hJ, inv_mul_cancel₀ hu0, complexLine_apply]
      simp
    have h5 : Q (normalPart α J v z (r z)) = Q (r z) :=
      quotientMap_normalPart hα hJ (hh z hz) h0 hn.self_of_nhds _
    rw [← h5, ← h4]
    exact (quotientMap_complexLine hα hJ _ _ _ _).trans ((congrArg _ hQe).trans (mul_one _))
  -- the frame and the section
  have h1 : Q (linearisedEquation α J v η z (conj (b ζ) * X z)) =
      b ζ * framePotential α J v e X z c := by
    have hU' := hvo.mem_nhds hz
    have hr : IsSmoothAlong v r v.interior :=
      ⟨contMDiffOn_const, hψ.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hv.2.2.2.2.1)⟩
    have hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => endTurn v p s k y * c) z := by
      have h4 : ContDiff ℝ ∞ fun ζ' : ℂ => exp (2 * Real.pi * k * ζ'.im * I) * c :=
        ((contDiff_const.mul (ofRealCLM.contDiff.comp imCLM.contDiff)).mul
          contDiff_const).cexp.mul contDiff_const
      refine (hE.contMDiffAt hζ ?_).mdifferentiableAt (by simp)
      exact h4.contDiffAt.congr_of_eventuallyEq (hk.mono fun ζ' h => congrArg (· * c) h)
    have hη : IsDifferentiableAlong v η z :=
      ((hr.isDifferentiableAlong hU').smul (reCLM.differentiableAt.mdifferentiableAt.comp z hg)).add
        (((hr.complexStructure hα hJ hvo).isDifferentiableAlong hU').smul
          (imCLM.differentiableAt.mdifferentiableAt.comp z hg))
    have hec : IsSmoothAlong v (fun y => complexLine α J (v.map y).2 (e y) c) v.interior :=
      he.complexLine hα hJ hvo contMDiffOn_const
    have h4 := quotientMap_linearisedEquation_eq hα hJ hv.2.2.2.2.1 hh hz hi hη
      (hec.isDifferentiableAlong hU') ?_ hn.self_of_nhds (conj (b ζ) * X z)
    · refine h4.trans ?_
      rw [linearisedEquation_mul hα hJ (hh z hz), conj_conj, quotientMap_complexLine hα hJ]
      have h5 : linearisedEquation α J v (fun y => complexLine α J (v.map y).2 (e y) c) z (X z) =
          c.re • linearisedEquation α J v e z (X z) + c.im • linearisedEquation α J v
            (fun y => complexStructure α J (v.map y).2 (e y)) z (X z) := by
        refine (linearisedEquation_complexLine hα hJ (g := fun _ => c) mdifferentiableAt_const
          (he.isDifferentiableAlong hU')
            ((he.complexStructure hα hJ hvo).isDifferentiableAlong hU') (X z)).trans ?_
        rw [mfderiv_const]
        have h6 : (0 : ℂ) + I * 0 = 0 := by simp
        exact add_eq_right.2 ((congrArg _ h6).trans (map_zero _))
      rw [h5, map_add, map_smul, map_smul]
      rfl
    · filter_upwards [hek, hvo.mem_nhds hz, hn] with y h5 h6 h7
      rw [normalPart_complexLine hα hJ (hh y h6), normalPart_complexLine hα hJ (hh y h6), h7,
        h5, complexLine_complexLine hα hJ, mul_comm c]
  have h2 : linearisedEquation α J v η z (conj (b ζ) * X z) = _ :=
    linearisedEquation_endSection hα hJ hE hζ hU hR hΨ hK hKK hW hq hk c
  obtain ⟨r', hr'⟩ := zeroOrderTerm_eq (K := K) hA (u * c)
  have h4 : Q (tubeDeriv T Ψ (U ζ).2 (fderiv ℝ U ζ r')) = 0 := by
    rw [← hU.curveDeriv_eq ((hv.2.2.2.2.1.contMDiffAt (hvo.mem_nhds hz)).mdifferentiableAt
      (by simp)) hE hζ hR hΨ]
    exact quotientMap_curveDeriv hα hJ (hh z hz) h0 hn.self_of_nhds _
  have h5 (c' : ℂ) : Q (tubeDeriv T Ψ (U ζ).2 (fieldMultiple K W (U ζ).2 c')) = c' * u⁻¹ := by
    have h6 := tubeDeriv_fieldMultiple (α := α) (J := J) hq.self_of_nhds.1 hq.self_of_nhds.2 c'
    have h7 : (v.map z).2 = Ψ (U ζ).2 := congrArg Prod.snd (hU.map_endMap hR)
    rw [h6, ← h7, ← h3]
    exact quotientMap_complexLine hα hJ _ _ _ _
  rw [← h1, h2, hr', map_sub, map_sub, map_add, map_add, h4, h5, map_smul, map_smul, h5, zero_add,
    real_smul]
  field_simp
  push_cast
  ring

end FarFloer.Taubes
