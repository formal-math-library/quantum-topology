/-
The term of order zero of a linearisation read in a coordinate of the strip and in a frame.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.SectionOfZero
import Canon.Lemmas.FloerAnalysis.TRI.GaugeTransfer
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEndCalculus
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficientMaps
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEndCoordinates

/-!
# The term of order zero in a coordinate and a frame

The term of order zero of the linearisation at a section is transformed in a conformal coordinate
by the factor of the coordinate and in a frame by conjugation.  In both, it is the fibre derivative
of the transformed term, the derivative of the frame in the coordinate and a vector that is small
with the derivative of the section and the transformed term.

## Main definitions

* `FloerAnalysis.sectionTerm`: the term of order zero of the linearisation at a section.
* `FloerAnalysis.frameTerm`: this term in a frame.

## Main results

* `FloerAnalysis.cornerFactor_frameTerm`: the term in a frame, in a coordinate.
* `FloerAnalysis.norm_sectionVector_le`: the small vector.
* `FloerAnalysis.baseDeriv_curve_congr`: base derivatives along curves on which a family agrees.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients
open ContinuousLinearMap (inr inl)

noncomputable section

namespace FloerAnalysis

open GLUB IndexBridge

/-- The derivatives of the sections `z ↦ F (a, z)` of a smooth function are continuous in both
variables. -/
theorem continuousOn_fderiv_section {A B G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set A}
    (hS : UniqueDiffOn ℝ S) {O : Set B} (hO : IsOpen O) {F : A × B → G}
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ O)) :
    ContinuousOn (fun q : A × B => fderiv ℝ (fun z => F (q.1, z)) q.2) (S ×ˢ O) := by
  refine ((hF.continuousOn_fderivWithin (hS.prod hO.uniqueDiffOn) (by simp)).clm_comp
    (continuousOn_const (c := inr ℝ A B))).congr fun q hq => ?_
  refine ((HasFDerivWithinAt.comp q.2 (f := fun w => (q.1, w)) (t := S ×ˢ O) (s := O)
    ((hF q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
    (hasFDerivAt_prodMk_right q.1 q.2).hasFDerivWithinAt
    fun w hw => ⟨hq.1, hw⟩).hasFDerivAt (hO.mem_nhds hq.2)).fderiv

variable {d : ℕ}

/-- The term of order zero of the linearisation at the section `f` of the equation with the
coefficients `a`, `b`. -/
def sectionTerm (a : ℝ × ℝ → (Fin d → ℂ) → RealLinearMaps d)
    (b : ℝ × ℝ → (Fin d → ℂ) → Fin d → ℂ) (f : ℝ × ℝ → Fin d → ℂ) (x : ℝ × ℝ) :
    RealLinearMaps d :=
  (ContinuousLinearMap.apply ℝ (Fin d → ℂ) (fderivWithin ℝ f triangleStrip x (0, 1))).comp
      (fderiv ℝ (a x) (f x)) + fderiv ℝ (b x) (f x)

/-- The term of order zero of the linearisation at a section in the frame `G`. -/
def frameTerm (a : ℝ × ℝ → (Fin d → ℂ) → RealLinearMaps d)
    (b : ℝ × ℝ → (Fin d → ℂ) → Fin d → ℂ) (f : ℝ × ℝ → Fin d → ℂ)
    (G : ℝ × ℝ → RealLinearMaps d) (x : ℝ × ℝ) : RealLinearMaps d :=
  Ring.inverse (G x) * (fderivWithin ℝ G triangleStrip x (1, 0) +
    a x (f x) * fderivWithin ℝ G triangleStrip x (0, 1) + sectionTerm a b f x * G x)

/-- The derivative along a conformal coordinate: `Re κ` and `Im κ` times a derivative are
derivatives in the coordinate. -/
theorem exists_norm_coordinate {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : ℝ × ℝ →L[ℝ] W) {κ : ℂ} (hκ : κ ≠ 0) {c : ℝ} (hc : |c| ≤ ‖κ‖) :
    ‖c • L (0, 1)‖ ≤ 2 * ‖L.comp (planeMul κ)‖ := by
  have hm : planeMul κ (planeMul ((c : ℂ) / κ) (0, 1)) = c • ((0 : ℝ), (1 : ℝ)) := by
    simp only [planeMul, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [mul_assoc, div_mul_cancel₀ _ hκ]
    simp [Complex.equivRealProdCLM_symm_apply, Complex.equivRealProdCLM_apply]
  rw [← map_smul, ← hm, ← ContinuousLinearMap.comp_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [mul_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine ((planeMul _).le_opNorm _).trans ?_
  calc ‖planeMul ((c : ℂ) / κ)‖ * ‖((0 : ℝ), (1 : ℝ))‖ ≤ 2 * ‖(c : ℂ) / κ‖ * 1 :=
        mul_le_mul (Punctured.norm_planeMul_le _) (by simp [Prod.norm_def]) (norm_nonneg _)
          (by positivity)
    _ ≤ 2 * 1 * 1 := by
        gcongr
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
        exact (div_le_one (norm_pos_iff.2 hκ)).2 hc
    _ = 2 := by norm_num

/-- In a frame the factor of a coordinate is the factor of the structure, conjugated. -/
theorem cornerFactor_conj {a G : RealLinearMaps d} (hG : IsUnit G) (k : ℂ)
    (Y : RealLinearMaps d) :
    Punctured.cornerFactor (Ring.inverse G * a * G) k * (Ring.inverse G * Y) =
      Ring.inverse G * (Punctured.cornerFactor a k * Y) := by
  have h1 : Punctured.cornerFactor (Ring.inverse G * a * G) k =
      Ring.inverse G * Punctured.cornerFactor a k * G := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : Ring.inverse G (G v) = v := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hG) v
    simp only [Punctured.cornerFactor_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, map_sub, map_smul, hv]
  rw [h1, mul_assoc, mul_assoc, ← mul_assoc G, Ring.mul_inverse_cancel _ hG, one_mul]

/-- **The term in a coordinate.**  With `e = Re k f_t + Im k a f_t + Im k b` the factor of the
coordinate times the term is the fibre derivative of the transformed term plus `D a · e`. -/
theorem cornerFactor_sectionTerm {a : ℝ × ℝ → (Fin d → ℂ) → RealLinearMaps d}
    {b : ℝ × ℝ → (Fin d → ℂ) → Fin d → ℂ} {f : ℝ × ℝ → Fin d → ℂ} {x : ℝ × ℝ}
    (ha : DifferentiableAt ℝ (a x) (f x)) (hb : DifferentiableAt ℝ (b x) (f x))
    (hsq : ∀ᶠ v in 𝓝 (f x), ∀ w, a x v (a x v w) = -w) (k : ℂ) :
    Punctured.cornerFactor (a x (f x)) k * sectionTerm a b f x =
      fderiv ℝ (fun v => Punctured.cornerFactor (a x v) k (b x v)) (f x) +
        (ContinuousLinearMap.apply ℝ (Fin d → ℂ)
          (k.re • fderivWithin ℝ f triangleStrip x (0, 1) +
            k.im • a x (f x) (fderivWithin ℝ f triangleStrip x (0, 1)) + k.im • b x (f x))).comp
          (fderiv ℝ (a x) (f x)) := by
  set ft := fderivWithin ℝ f triangleStrip x (0, 1)
  set Da := fderiv ℝ (a x) (f x)
  set Db := fderiv ℝ (b x) (f x)
  have hda := ha.hasFDerivAt
  have hab := hda.clm_apply hb.hasFDerivAt
  have hZ := (hb.hasFDerivAt.const_smul k.re).sub (hab.const_smul k.im)
  have hZ' : fderiv ℝ (fun v => Punctured.cornerFactor (a x v) k (b x v)) (f x) =
      k.re • Db - k.im • ((a x (f x)).comp Db + Da.flip (b x (f x))) :=
    (hZ.congr_of_eventuallyEq (Eventually.of_forall fun v => by
      simp [Punctured.cornerFactor_apply])).fderiv
  have hanti : ∀ v w, Da v (a x (f x) w) + a x (f x) (Da v w) = 0 := fun v w => by
    have h1 := hda.clm_apply (hda.clm_apply (hasFDerivAt_const w (f x)))
    have h2 : HasFDerivAt (fun z => a x z (a x z w)) (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f x) :=
      (hasFDerivAt_const (-w) (f x)).congr_of_eventuallyEq (hsq.mono fun z hz => hz w)
    have h3 := congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L v) (h1.unique h2)
    simp at h3
    rw [add_comm]
    simpa [Da] using h3
  rw [hZ']
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [sectionTerm, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.apply_apply, Punctured.cornerFactor_apply, sub_apply, smul_apply,
    ContinuousLinearMap.flip_apply, map_add, map_smul]
  rw [eq_neg_of_add_eq_zero_left (hanti v ft)]
  module

/-- The factor of a coordinate times `X + a Y` in the derivatives in the coordinate. -/
theorem cornerFactor_mul_add {A : RealLinearMaps d} (hA : ∀ u, A (A u) = -u) (k : ℂ)
    (Y Z : RealLinearMaps d) :
    Punctured.cornerFactor A k * (Y + A * Z) =
      (k.re • Y + k.im • Z) + A * (k.re • Z - k.im • Y) :=
  ContinuousLinearMap.ext fun u => by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      smul_apply, Punctured.cornerFactor_apply, map_add, map_sub, map_smul, hA]
    module

/-- **The term in a frame, in a coordinate of derivative `k`**, through the derivative `D` of the
frame in the coordinate. -/
theorem cornerFactor_frameTerm {a : ℝ × ℝ → (Fin d → ℂ) → RealLinearMaps d}
    {b : ℝ × ℝ → (Fin d → ℂ) → Fin d → ℂ} {f : ℝ × ℝ → Fin d → ℂ} {G : ℝ × ℝ → RealLinearMaps d}
    {x : ℝ × ℝ} (ha : DifferentiableAt ℝ (a x) (f x)) (hb : DifferentiableAt ℝ (b x) (f x))
    (hsq : ∀ᶠ v in 𝓝 (f x), ∀ w, a x v (a x v w) = -w) (hG : IsUnit (G x)) {k : ℂ}
    {D : ℝ × ℝ →L[ℝ] RealLinearMaps d}
    (hD : D = (fderivWithin ℝ G triangleStrip x).comp (planeMul k)) :
    Punctured.cornerFactor (Ring.inverse (G x) * a x (f x) * G x) k * frameTerm a b f G x =
      Ring.inverse (G x) * (D (1, 0) + a x (f x) * D (0, 1) +
        (fderiv ℝ (fun v => Punctured.cornerFactor (a x v) k (b x v)) (f x) +
          (ContinuousLinearMap.apply ℝ (Fin d → ℂ)
            (k.re • fderivWithin ℝ f triangleStrip x (0, 1) +
              k.im • a x (f x) (fderivWithin ℝ f triangleStrip x (0, 1)) +
              k.im • b x (f x))).comp (fderiv ℝ (a x) (f x))) * G x) := by
  have hsplit : ∀ p q : ℝ, fderivWithin ℝ G triangleStrip x (p, q) =
      p • fderivWithin ℝ G triangleStrip x (1, 0) + q • fderivWithin ℝ G triangleStrip x (0, 1) :=
    fun p q => by rw [← map_smul, ← map_smul, ← map_add]; simp
  have hd1 : D (1, 0) = k.re • fderivWithin ℝ G triangleStrip x (1, 0) +
      k.im • fderivWithin ℝ G triangleStrip x (0, 1) := by
    rw [hD, ← hsplit]
    simp
  have hd2 : D (0, 1) = k.re • fderivWithin ℝ G triangleStrip x (0, 1) -
      k.im • fderivWithin ℝ G triangleStrip x (1, 0) := by
    rw [hD, ContinuousLinearMap.comp_apply]
    refine Eq.trans ?_ ((hsplit (-k.im) k.re).trans ?_)
    · simp
    · module
  rw [frameTerm, cornerFactor_conj hG, mul_add, ← mul_assoc _ (sectionTerm a b f x),
    cornerFactor_sectionTerm ha hb hsq k, cornerFactor_mul_add hsq.self_of_nhds, hd1, hd2]

/-- The vector of `cornerFactor_sectionTerm` is bounded by the derivative and the term in the
coordinate. -/
theorem norm_sectionVector_le {A : RealLinearMaps d} (hA : ∀ u, A (A u) = -u)
    (L : ℝ × ℝ →L[ℝ] (Fin d → ℂ)) {k : ℂ} (hk : k ≠ 0) (v : Fin d → ℂ) :
    ‖k.re • L (0, 1) + k.im • A (L (0, 1)) + k.im • v‖ ≤
      (1 + ‖A‖) * (2 * ‖L.comp (planeMul k)‖) + (1 + ‖A‖) * ‖Punctured.cornerFactor A k v‖ := by
  have hre := exists_norm_coordinate L hk (Complex.abs_re_le_norm k)
  have him : ‖k.im • A (L (0, 1))‖ ≤ ‖A‖ * (2 * ‖L.comp (planeMul k)‖) := by
    rw [← map_smul]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (exists_norm_coordinate L hk (Complex.abs_im_le_norm k)) (norm_nonneg _))
  have hv : k.im • v =
      Punctured.cornerFactor A ((k.im : ℂ) * k⁻¹) (Punctured.cornerFactor A k v) := by
    rw [Punctured.cornerFactor_cornerFactor hA, mul_assoc, inv_mul_cancel₀ hk, mul_one]
    simp [Punctured.cornerFactor_apply]
  have hn : ‖(k.im : ℂ) * k⁻¹‖ ≤ 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv]
    exact (div_le_one (norm_pos_iff.2 hk)).2 (Complex.abs_im_le_norm k)
  have hvn : ‖k.im • v‖ ≤ (1 + ‖A‖) * ‖Punctured.cornerFactor A k v‖ := by
    rw [hv, Punctured.cornerFactor_apply A ((k.im : ℂ) * k⁻¹)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans hn)
      (norm_nonneg _)) ((mul_le_of_le_one_left (norm_nonneg _)
        ((Complex.abs_im_le_norm _).trans hn)).trans (A.le_opNorm _))
  refine (norm_add₃_le ..).trans ?_
  rw [add_mul]
  linarith

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}

/-- Along two curves on which a chart family agrees its base derivatives agree. -/
theorem baseDeriv_curve_congr {v : Fin d → ℂ} {c₁ c₂ : ℝ → ℝ × ℝ} {u₁ u₂ : ℝ × ℝ} {S : Set ℝ}
    {a : ℝ} (hS : UniqueDiffWithinAt ℝ S a) (ha : a ∈ S) (h₁ : HasDerivWithinAt c₁ u₁ S a)
    (h₂ : HasDerivWithinAt c₂ u₂ S a)
    (hΦ₁ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (c₁ a, v))
    (hΦ₂ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (c₂ a, v))
    (heq : ∀ᶠ b in 𝓝[S] a, Φ (c₁ b, v) = Φ (c₂ b, v)) :
    baseDeriv Φ (c₁ a, v) u₁ = baseDeriv Φ (c₂ a, v) u₂ := by
  have g₁ := hΦ₁.hasMFDerivAt.comp_hasMFDerivWithinAt (f := fun b => (c₁ b, v)) a
    (h₁.hasFDerivWithinAt.prodMk (hasFDerivWithinAt_const v a S)).hasMFDerivWithinAt
  have g₂ := hΦ₂.hasMFDerivAt.comp_hasMFDerivWithinAt (f := fun b => (c₂ b, v)) a
    (h₂.hasFDerivWithinAt.prodMk (hasFDerivWithinAt_const v a S)).hasMFDerivWithinAt
  have g₂' := g₂.congr_of_eventuallyEq (f₁ := Φ ∘ fun b => (c₁ b, v)) heq
    (heq.self_of_nhdsWithin ha)
  have := DFunLike.congr_fun
    ((uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hS).eq g₁ g₂') (1 : ℝ)
  have key : ∀ (L : (ℝ × ℝ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (u : ℝ × ℝ),
      (L.comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))) u =
        (L.comp ((ContinuousLinearMap.toSpanSingleton ℝ u).prod 0)) (1 : ℝ) := fun L u => by simp
  exact (key _ _).trans (this.trans (key _ _).symm)

end FloerAnalysis
