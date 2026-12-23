/-
The open book of a fibred knot of the 3-sphere, and its tubes.
-/
import Canon.Lemmas.ContactOpenBook.Existence
import Canon.Lemmas.ContactOpenBook.Tubes
import Canon.Lemmas.FloerApplications.KnotFibred.Proofs.SmoothFibration
import Canon.Lemmas.Knot.Solvable.FramingLift
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Lemmas.FloerApplications.LensSpace.Integral.TubeCarrier
import Canon.Manifold.Orientation.Sphere

/-!
# The open book of a fibred knot

A fibred knot of the 3-sphere is the binding of an open book: a smooth angle off the knot without
critical points, which in an orientation preserving tube is the direction of the disc coordinate.
Such a tube is zero-framed.

## Main results

* `FarFloer.LensSpace.isZeroFramed_of_angle`: such a tube is zero-framed.
* `FarFloer.LensSpace.exists_book_of_isFibred`: the angle and the tube.
-/

open Set Function Filter Topology Metric Knot
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarFloer.LensSpace

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A tube of a knot of the 3-sphere in which an angle off the knot is the direction of the disc
coordinate is zero-framed. -/
theorem isZeroFramed_of_angle (T : Knot.Tube K) {θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}
    (hθc : ContinuousOn θ (⋃ j, range (K j))ᶜ) (hθn : ∀ x ∉ ⋃ j, range (K j), ‖θ x‖ = 1)
    (hθT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → θ (T 0 (t, w)) = w / (‖w‖ : ℂ)) : T.IsZeroFramed := by
  have hmem : ∀ x : ↥(range (K 0))ᶜ, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      (⋃ j, range (K j))ᶜ := fun x h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rw [Subsingleton.elim j 0] at hj
    exact x.2 hj
  let u : C(↥(range (K 0))ᶜ, Circle) :=
    ⟨fun x => ⟨θ x, mem_sphere_zero_iff_norm.2 (hθn x (hmem x))⟩,
      (hθc.comp_continuous continuous_subtype_val hmem).subtype_mk _⟩
  refine T.isZeroFramed_of_lift u ⟨fun p => p.2, continuous_snd⟩ (fun t s => Subtype.ext ?_)
    rfl (by simp [Real.pi_ne_zero])
  show (Circle.exp s : ℂ) = θ (T 0 (t, Complex.exp (s * Complex.I)))
  rw [hθT t _ (Complex.exp_ne_zero _), Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one,
    div_one, Circle.coe_exp]

/-- A function with regular zero set a knot and regular angle elsewhere gives an angle off the
knot and an orientation preserving zero-framed tube in which it is the direction of the disc
coordinate. -/
theorem exists_book_of_bindingFunction {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) (h0 : ∀ x, g x = 0 ↔ x ∈ K.carrier)
    (hsub : ∀ x, g x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g x))
    (hreg : ∀ x, g x ≠ 0 → ∃ v : TangentSpace (𝓡 3) x,
      (conj (g x) * mvfderiv (𝓡 3) g x v).im ≠ 0) :
    ∃ (θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ) (T : Knot.Tube K),
      (∀ x ∉ ⋃ j, range (K j), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x ∧ ‖θ x‖ = 1 ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x ≠ 0) ∧
      (∀ j t (w : ℂ), w ≠ 0 → θ (T j (t, w)) = w / (‖w‖ : ℂ)) ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧ T.IsZeroFramed := by
  obtain ⟨n, L, T₀, hL, hT₀, hmul⟩ :=
    ContactOpenBook.exists_link_tube_of_regular (Manifold.sphereOrientation 3) hg hsub
  have hcar : L.carrier = K.carrier := hL.trans (Set.ext h0)
  obtain rfl : n = 1 := Knot.Link.eq_of_carrier_eq L K hcar
  obtain ⟨T, hT, hTe⟩ := exists_preservesOrientation_of_carrier_eq T₀ hT₀ hcar
  -- the sign of the direction of the knot
  obtain ⟨e, ε, hec, hε, hre, him, hTmul⟩ : ∃ (e : ℂ →L[ℝ] ℂ) (ε : ℝ), Bijective e ∧
      ε ≠ 0 ∧ (∀ z, (e z).re = z.re) ∧ (∀ z, (e z).im = ε * z.im) ∧
      ∀ t w, ∃ c : ℝ, 0 < c ∧ e (g (T 0 (t, w))) = c • w := by
    rcases hTe with h | h
    · refine ⟨ContinuousLinearMap.id ℝ ℂ, 1, bijective_id, one_ne_zero, fun z => rfl,
        fun z => (one_mul _).symm, fun t w => ?_⟩
      obtain ⟨s, hs⟩ := h t w
      rw [hs]
      exact hmul 0 s w
    · refine ⟨Complex.conjCLE.toContinuousLinearMap, -1, Complex.conjCLE.bijective,
        neg_ne_zero.2 one_ne_zero, fun z => Complex.conj_re z,
        fun z => by simp, fun t w => ?_⟩
      obtain ⟨s, hs⟩ := h t w
      obtain ⟨c, hc, he⟩ := hmul 0 s (conj w)
      refine ⟨c, hc, ?_⟩
      rw [hs, he, map_smul]
      simp
  set θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ :=
    fun x => e (g x) / (‖e (g x)‖ : ℂ) with hθ
  have he0 : ∀ x, e (g x) = 0 ↔ x ∈ ⋃ j, range (K j) := fun x =>
    ⟨fun h => (h0 x).1 (hec.1 (h.trans (map_zero e).symm)), fun h => by
      rw [(h0 x).2 h, map_zero]⟩
  have hnorm : ∀ x ∉ ⋃ j, range (K j), ‖θ x‖ = 1 := fun x hx => by
    rw [hθ, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 fun h => hx ((he0 x).1 h))]
  have hsm : ∀ x ∉ ⋃ j, range (K j), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x := fun x hx =>
    (ContactOpenBook.contDiffAt_unit fun h => hx ((he0 x).1 h)).contMDiffAt.comp x
      (e.contMDiff.contMDiffAt.comp x (hg x))
  have hdir : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → θ (T 0 (t, w)) = w / (‖w‖ : ℂ) := fun t w hw => by
    obtain ⟨c, hc, he⟩ := hTmul t w
    rw [hθ]
    simp only [he]
    rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le,
      Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hc.ne')]
  refine ⟨θ, T, fun x hx => ⟨hsm x hx, hnorm x hx, fun hd => ?_⟩,
    fun j t w hw => by rw [Subsingleton.elim j 0]; exact hdir t w hw, hT,
    isZeroFramed_of_angle T (fun x hx => (hsm x hx).continuousAt.continuousWithinAt) hnorm hdir⟩
  · -- no critical point
    have hne : g x ≠ 0 := fun h => hx ((h0 x).1 h)
    have hne' : e (g x) ≠ 0 := fun h => hx ((he0 x).1 h)
    obtain ⟨v, hv⟩ := hreg x hne
    set a : ℂ := mvfderiv (𝓡 3) g x v with ha
    have hθv : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x v =
        fderiv ℝ (fun z : ℂ => z / (‖z‖ : ℂ)) (e (g x)) (e a) := by
      have h1 := mfderiv_comp x e.mdifferentiableAt ((hg x).mdifferentiableAt (by simp))
      rw [e.mfderiv_eq] at h1
      have h2 := mfderiv_comp x
        ((ContactOpenBook.contDiffAt_unit hne').differentiableAt (by simp)).mdifferentiableAt
        ((e.contMDiff.contMDiffAt.comp x (hg x)).mdifferentiableAt (by simp))
      rw [h1, mfderiv_eq_fderiv] at h2
      exact congrArg (fun A : TangentSpace (𝓡 3) x →L[ℝ] ℂ => A v) h2
    have h3 := ContactOpenBook.im_conj_unit_fderiv hne' (e a)
    rw [← hθv, hd] at h3
    change (conj (e (g x) / (‖e (g x)‖ : ℂ)) * 0).im = _ at h3
    rw [mul_zero, Complex.zero_im, eq_comm, div_eq_zero_iff] at h3
    have h4 : (conj (e (g x)) * e a).im = 0 :=
      h3.resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 hne'))
    refine hv (mul_left_cancel₀ hε ?_)
    rw [mul_zero, ← h4]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, hre, him]
    ring

/-- **The open book of a fibred knot.**  A fibred knot of the 3-sphere has an angle without
critical points and a zero-framed orientation preserving tube in which the angle is the direction
of the disc coordinate. -/
theorem exists_book_of_isFibred (hK : Knot.IsFibred K) :
    ∃ (θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ) (T : Knot.Tube K),
      (∀ x ∉ ⋃ j, range (K j), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x ∧ ‖θ x‖ = 1 ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x ≠ 0) ∧
      (∀ j t (w : ℂ), w ≠ 0 → θ (T j (t, w)) = w / (‖w‖ : ℂ)) ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧ T.IsZeroFramed := by
  obtain ⟨f, hf, hf0, hfsub, hfreg⟩ := FibredDetection.exists_bindingFunction_of_isFibred hK
  exact exists_book_of_bindingFunction hf hf0 hfsub hfreg

end FarFloer.LensSpace

end
