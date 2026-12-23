/-
The diagonal Cauchy-Riemann operators on sections with real boundary values, mode by mode.
-/
import Canon.FloerAnalysis.CauchyRiemann
import Canon.Lemmas.FloerAnalysis.CR.ModeODE
import Canon.Lemmas.FloerAnalysis.CR.ModeCoefficient
import Canon.Lemmas.FloerAnalysis.CR.ModeDensity
import Canon.Lemmas.FloerAnalysis.CR.ModelSection
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The diagonal operators mode by mode

For `A x v k = i κ_k(t) v_k` the operator `∂_s + i ∂_t + A` acts on the coefficient of the mode `n`
in the coordinate `k` as `c ↦ c' + (π n + κ_k) c`.

## Main results

* `FloerAnalysis.integral_mode_diagonal`: this equation, tested.
* `FloerAnalysis.exists_blockSection`: decaying solutions give sections mapped to mode blocks.
-/

open Set MeasureTheory Filter HeegaardFloer
open scoped ENNReal ContDiff ComplexConjugate Real Topology

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The rate `π n + κ` of the mode `n`. -/
def modeRate (κ : ℝ → ℝ) (n : ℤ) (t : ℝ) : ℝ := π * n + κ t

/-- The rate has the shifted end values. -/
lemma HasEndValues.modeRate {κ : ℝ → ℝ} {a b T : ℝ} (h : HasEndValues κ a b T) (n : ℤ) :
    HasEndValues (FloerAnalysis.modeRate κ n) (π * n + a) (π * n + b) T :=
  h.const_add (π * n)

/-- A coefficient constant at both ends is bounded. -/
lemma HasEndValues.exists_abs_le {κ : ℝ → ℝ} {a b T : ℝ} (h : HasEndValues κ a b T) :
    ∃ C, ∀ t, |κ t| ≤ C := by
  obtain ⟨M, hM⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (h.continuous.continuousOn (s := Icc (-T) T))
  refine ⟨max |a| (max |b| M), fun t => ?_⟩
  rcases le_total t (-T) with h₁ | h₁
  · exact (h.left t h₁).symm ▸ le_max_left _ _
  rcases le_total T t with h₂ | h₂
  · exact (h.right t h₂).symm ▸ (le_max_left _ _).trans (le_max_right _ _)
  · exact ((hM t ⟨h₁, h₂⟩).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- The exponential solution of a smooth coefficient is smooth. -/
lemma contDiff_modeExp {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ (modeExp κ) := by
  have hI : ContDiff ℝ ∞ fun t => ∫ x in (0 : ℝ)..t, κ x :=
    contDiff_infty_iff_deriv.2
      ⟨fun t => (hκ.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt, by
        rw [funext fun t => (hκ.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.deriv]
        exact hκ⟩
  exact Real.contDiff_exp.comp hI.neg

/-- The coefficient of a mode is unchanged by changing the map off the interval. -/
lemma modeCoeff_congr {f g : ℝ → ℂ} (h : EqOn f g (Icc 0 1)) (n : ℤ) :
    modeCoeff n f = modeCoeff n g :=
  intervalIntegral.integral_congr fun s hs => by
    rw [uIcc_of_le zero_le_one] at hs
    simp only [h hs]

/-- The time slices of a map continuous on the strip. -/
lemma continuousOn_slice {u : ℝ × ℝ → Fin d → ℂ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (k : Fin d) (t : ℝ) :
    ContinuousOn (fun s => u (s, t) k) (Icc 0 1) :=
  (continuous_apply k).comp_continuousOn
    (hu.comp (by fun_prop) fun _ hs => ⟨hs, mem_univ t⟩)

/-- The coefficient of a map continuous on the strip is continuous in the time. -/
lemma continuous_modeCoeff_slice {u : ℝ × ℝ → Fin d → ℂ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (k : Fin d) (n : ℤ) :
    Continuous fun t => modeCoeff n fun s => u (s, t) k := by
  set cl : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hcl : ∀ s, cl s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hid : ∀ s ∈ Icc (0 : ℝ) 1, cl s = s := fun s hs => by
    simp only [cl, min_eq_right hs.2, max_eq_right hs.1]
  have hv : Continuous fun x : ℝ × ℝ => u (cl x.2, x.1) k :=
    (continuous_apply k).comp (hu.comp_continuous
      ((by fun_prop : Continuous cl).comp continuous_snd |>.prodMk continuous_fst)
      fun x => ⟨hcl x.2, mem_univ _⟩)
  have h : Continuous fun t => modeCoeff n fun s => u (cl s, t) k := by
    unfold modeCoeff
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t s => (u (cl s, t) k * conj (stripMode n s)).re)
      (Complex.continuous_re.comp (hv.mul (by fun_prop))) 0 1
  have e : ∀ t, modeCoeff n (fun s => u (cl s, t) k) = modeCoeff n fun s => u (s, t) k := fun t =>
    modeCoeff_congr (fun s hs => by simp only [hid s hs]) n
  simp only [e] at h
  exact h

/-- An integral over the strip of a function of the time times a mode pairing is the integral
against the coefficient. -/
lemma integral_strip_mul_modeCoeff {g : ℝ → ℝ} {h : ℝ × ℝ → ℂ} (n : ℤ)
    (hi : Integrable (fun x : ℝ × ℝ => g x.2 * (h x * conj (stripMode n x.1)).re)
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) :
    ∫ x in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), g x.2 * (h x * conj (stripMode n x.1)).re =
      ∫ t, g t * modeCoeff n fun s => h (s, t) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hi ⊢
  rw [integral_prod_symm _ hi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [modeCoeff]
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

variable {R : Submodule ℝ (Fin d → ℂ)} {κ : Fin d → ℝ → ℝ}
  {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {D : stripBoundarySpace (fun _ => R) (fun _ => R) p →L[ℝ]
    Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))}

/-- A continuous compactly supported function of the time times a pairing with a mode of a locally
integrable map is integrable on the strip. -/
lemma integrable_time_mul_pair {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ' : HasCompactSupport φ)
    {f : ℝ × ℝ → ℂ}
    (hf : LocallyIntegrable f (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) (n : ℤ) :
    Integrable (fun x => φ x.2 * (f x * conj (stripMode n x.1)).re)
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ tsupport φ
  have hK : IsCompact K := isCompact_Icc.prod hφ'.isCompact
  have h : IntegrableOn f K volume := by
    have h := hf.integrableOn_isCompact hK
    rwa [IntegrableOn, Measure.restrict_restrict hK.measurableSet,
      inter_eq_left.2 (prod_mono Subset.rfl (subset_univ _))] at h
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := K) ?_
    (measurableSet_Icc.prod MeasurableSet.univ) fun x hx => ?_
  · exact IntegrableOn.continuousOn_mul (by fun_prop) (h.mul_continuousOn (by fun_prop) hK).re hK
  · have : φ x.2 = 0 := image_eq_zero_of_notMem_tsupport fun h => hx.2 ⟨hx.1.1, h⟩
    simp [this]

/-- The components of a jet are locally integrable. -/
lemma locallyIntegrable_jet
    (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) (k : Fin d) :
    LocallyIntegrable (fun x => (ξ x).1 k) (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ∧
    LocallyIntegrable (fun x => (ξ x).2.1 k) (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ∧
    LocallyIntegrable (fun x => (ξ x).2.2 k)
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
  have h := (Lp.memLp ξ).locallyIntegrable Fact.out
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k
  let P₁ := ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))
  let P₂ := ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))
  let Q₁ := ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)
  let Q₂ := ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)
  refine ⟨?_, ?_, ?_⟩ <;> refine fun x => ?_
  · obtain ⟨U, hU, hi⟩ := h x
    exact ⟨U, hU, (P.comp P₁).integrable_comp hi⟩
  · obtain ⟨U, hU, hi⟩ := h x
    exact ⟨U, hU, (P.comp (Q₁.comp P₂)).integrable_comp hi⟩
  · obtain ⟨U, hU, hi⟩ := h x
    exact ⟨U, hU, (P.comp (Q₂.comp P₂)).integrable_comp hi⟩

/-- A weak derivative of a vector map gives one of each coordinate, against the representative. -/
lemma weak_test_component {v : ℝ × ℝ} {f g u : ℝ × ℝ → Fin d → ℂ} (k : Fin d)
    (h : HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) v f g)
    (hu : f =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] u) (w : ℝ × ℝ → ℝ)
    (hw : ContDiff ℝ ∞ w) (hw' : HasCompactSupport w)
    (hs : tsupport w ⊆ interior (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :
    ∫ x in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w x • g x k =
      -∫ x in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), fderiv ℝ w x v • u x k := by
  obtain ⟨hg, hf, he⟩ := (h.congr hu (EventuallyEq.refl _ g)) w hw hw' hs
  have := congrArg (fun y : Fin d → ℂ => y k) he
  simp only [Pi.neg_apply] at this
  rwa [eval_integral fun i => Integrable.eval hg i, eval_integral fun i => Integrable.eval hf i]
    at this

/-- **The equation of a mode for a diagonal operator**, tested against a function of the time. -/
theorem integral_mode_diagonal (hκ : ∀ k, Continuous (κ k))
    (hA : ∀ x v k, A x v k = Complex.I * (κ k x.2 : ℂ) * v k)
    (hD : IsCauchyRiemannOperator A D) (hR : ∀ v, v ∈ R ↔ ∀ k, (v k).im = 0)
    (ξ : stripBoundarySpace (fun _ => R) (fun _ => R) p) {u : ℝ × ℝ → Fin d → ℂ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (he : (fun x => ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) x).1)
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] u)
    (hedge : ∀ t, u (0, t) ∈ R ∧ u (1, t) ∈ R) (k : Fin d) (n : ℤ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ' : HasCompactSupport φ) :
    ∫ x in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        φ x.2 * ((-Complex.I * D ξ x k) * conj (stripMode n x.1)).re =
      ∫ t, (modeRate (κ k) n t * φ t - deriv φ t) * modeCoeff n fun s => u (s, t) k := by
  set J : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
    (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
  obtain ⟨-, hs, ht⟩ := locallyIntegrable_jet J k
  have hw := ξ.2.1
  have huk : ContinuousOn (fun x => u x k) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    (continuous_apply k).comp_continuousOn hu
  have hul : LocallyIntegrable (fun x => u x k)
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := fun x => by
    obtain ⟨U, hU, hi⟩ := (locallyIntegrable_jet J k).1 x
    exact ⟨U, hU, hi.congr (ae_restrict_of_ae (he.mono fun y hy => congrFun hy k))⟩
  have base := integral_mode_weak_dbar (u := fun x => u x k) (us := fun x => (J x).2.1 k)
    (ut := fun x => (J x).2.2 k) huk hs ht
    (fun w a b c => weak_test_component k hw.1 he w a b c)
    (fun w a b c => weak_test_component k hw.2 he w a b c)
    (fun t => ⟨(hR _).1 (hedge t).1 k, (hR _).1 (hedge t).2 k⟩) n hφ hφ'
  have hsplit : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))),
      φ x.2 * ((-Complex.I * D ξ x k) * conj (stripMode n x.1)).re =
        φ x.2 * ((-Complex.I * ((J x).2.1 k + Complex.I * (J x).2.2 k)) *
          conj (stripMode n x.1)).re +
        φ x.2 * κ k x.2 * (u x k * conj (stripMode n x.1)).re := by
    filter_upwards [hD ξ, he] with x hx hxu
    simp only [hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA]
    rw [← hxu]
    simp only [J, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hst : LocallyIntegrable (fun x => -Complex.I * ((J x).2.1 k + Complex.I * (J x).2.2 k))
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    (hs.add (ht.smul Complex.I)).smul (-Complex.I)
  have i1 := integrable_time_mul_pair hφ.continuous hφ' hst n
  have i2 := integrable_time_mul_pair (φ := fun t => φ t * κ k t) (hφ.continuous.mul (hκ k))
    hφ'.mul_right hul n
  rw [integral_congr_ae hsplit, integral_add i1 i2]
  have hφd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have i3 := integrable_time_mul_pair (φ := fun t => π * n * φ t - deriv φ t) (by fun_prop)
    (hφ'.mul_left.sub hφ'.deriv) hul n
  have i4 := integrable_time_mul_pair (φ := fun t => modeRate (κ k) n t * φ t - deriv φ t)
    (by have := hκ k; unfold modeRate; fun_prop) (hφ'.mul_left.sub hφ'.deriv) hul n
  refine (congrArg (· + _) base).trans ?_
  rw [← integral_strip_mul_modeCoeff (h := fun x => u x k) n i4]
  refine (integral_add i3 i2).symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [modeRate]
  ring

/-- The map `(s, t) ↦ c t • exp (iπns)` in the coordinate `k`. -/
def modeSection (k : Fin d) (n : ℤ) (c : ℝ → ℝ) (x : ℝ × ℝ) : Fin d → ℂ :=
  Pi.single k ((c x.2 : ℂ) * stripMode n x.1)

/-- A compactly supported continuous function is bounded by an exponential. -/
lemma exists_exp_bound_of_hasCompactSupport {g : ℝ → ℝ} (hg : Continuous g)
    (hg' : HasCompactSupport g) (δ : ℝ) :
    ∃ C, ∀ t, |g t| ≤ C * Real.exp (-δ * |t|) := by
  have hc : Continuous fun t => g t * Real.exp (δ * |t|) := by fun_prop
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hg'.mul_right
  refine ⟨C, fun t => ?_⟩
  have h := hC t
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp] at h
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-δ * |t|)).le
  rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one] at h'
  rwa [neg_mul]

/-- Decaying solutions of the equation of a mode give sections mapped to mode blocks. -/
theorem exists_blockSection (hκ : ∀ k, Continuous (κ k))
    (hA : ∀ x v k, A x v k = Complex.I * (κ k x.2 : ℂ) * v k)
    (hD : IsCauchyRiemannOperator A D) (hR : ∀ v, v ∈ R ↔ ∀ k, (v k).im = 0)
    (k : Fin d) (n : ℤ) {c g : ℝ → ℝ} (hg : Continuous g)
    (hc : ∀ t, HasDerivAt c (g t - modeRate (κ k) n t * c t) t)
    (hκb : ∃ C, ∀ t, |κ k t| ≤ C) {δ : ℝ} (hδ : 0 < δ) {C : ℝ}
    (hcd : ∀ t, |c t| ≤ C * Real.exp (-δ * |t|)) (hgd : ∀ t, |g t| ≤ C * Real.exp (-δ * |t|)) :
    ∃ ξ : stripBoundarySpace (fun _ => R) (fun _ => R) p,
      (fun x => ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
          (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) x).1)
        =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] modeSection k n c ∧
      ⇑(D ξ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] modeBlock k n g := by
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun t => (hc t).continuousAt
  have hrate : Continuous (modeRate (κ k) n) := continuous_const.add (hκ k)
  set c' : ℝ → ℝ := fun t => g t - modeRate (κ k) n t * c t
  have hc1 : ContDiff ℝ 1 c :=
    contDiff_one_iff_deriv.2 ⟨fun t => (hc t).differentiableAt,
      by rw [funext fun t => (hc t).deriv]; exact hg.sub (hrate.mul hcc)⟩
  set L : ℂ →L[ℝ] (Fin d → ℂ) := ContinuousLinearMap.single ℝ (fun _ : Fin d => ℂ) k
  set f : ℝ × ℝ → ℂ := fun x => (c x.2 : ℂ) * stripMode n x.1
  have hf : ContDiff ℝ 1 f :=
    (Complex.ofRealCLM.contDiff.comp (hc1.comp contDiff_snd)).mul
      (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (by fun_prop : ContDiff ℝ 1 fun x : ℝ × ℝ => π * n * x.1)).mul contDiff_const))
  have hu : ContDiff ℝ 1 (modeSection k n c) := L.contDiff.comp hf
  have hder : ∀ x, fderiv ℝ f x (1, 0) = (c x.2 : ℂ) * ((π * n : ℝ) * Complex.I * stripMode n x.1) ∧
      fderiv ℝ f x (0, 1) = (c' x.2 : ℂ) * stripMode n x.1 := fun x => by
    obtain ⟨hs, ht⟩ := fderiv_apply_slices (W := f) (x := x) (hf.differentiable one_ne_zero x)
    exact ⟨hs.unique ((hasDerivAt_stripMode n x.1).const_mul (c x.2 : ℂ)),
      ht.unique (((hc x.2).ofReal_comp).mul_const (stripMode n x.1))⟩
  have hfd : ∀ x v, fderiv ℝ (modeSection k n c) x v = Pi.single k (fderiv ℝ f x v) := fun x v => by
    have h := (L.hasFDerivAt.comp x (hf.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [show modeSection k n c = L ∘ f from rfl, h]
    rfl
  obtain ⟨K, hK⟩ := hκb
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg (c 0)).trans (hcd 0)
    simpa using this
  set C₁ : ℝ := C + C + (2 * |π * n| + K) * C
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖modeSection k n c x‖ ≤ C₁ * Real.exp (-δ * |x.2|) ∧
      ‖fderiv ℝ (modeSection k n c) x‖ ≤ C₁ * Real.exp (-δ * |x.2|) := fun x _ => by
    have h0 : ‖modeSection k n c x‖ = |c x.2| := by
      rw [modeSection, Pi.norm_single, norm_mul, Complex.norm_real, norm_stripMode, mul_one,
        Real.norm_eq_abs]
    have hm : |modeRate (κ k) n x.2| ≤ |π * n| + K :=
      (abs_add_le _ _).trans (by linarith [hK x.2])
    have he : 0 < Real.exp (-δ * |x.2|) := Real.exp_pos _
    have h1 : |c' x.2| ≤ (C + (|π * n| + K) * C) * Real.exp (-δ * |x.2|) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, add_mul, mul_assoc]
      exact add_le_add (hgd _) (mul_le_mul hm (hcd _) (abs_nonneg _) (by positivity))
    refine ⟨h0 ▸ (hcd x.2).trans (mul_le_mul_of_nonneg_right ?_ he.le), ?_⟩
    · have : 0 ≤ (2 * |π * n| + K) * C := by positivity
      simp only [C₁]; linarith
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by positivity) he.le) fun v => ?_
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul, ← hv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hfd, hfd, Pi.norm_single, Pi.norm_single, (hder x).1, (hder x).2,
      norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Complex.norm_I, norm_stripMode, mul_one, mul_one, mul_one]
    simp only [Real.norm_eq_abs]
    have h3 : |c x.2| * |π * n| ≤ C * Real.exp (-δ * |x.2|) * |π * n| :=
      mul_le_mul_of_nonneg_right (hcd x.2) (abs_nonneg _)
    have h4 : |v.1| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_fst_le v)
    have h5 : |v.2| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_snd_le v)
    calc |v.1| * (|c x.2| * |π * n|) + |v.2| * |c' x.2|
        ≤ ‖v‖ * (C * Real.exp (-δ * |x.2|) * |π * n|) +
          ‖v‖ * ((C + (|π * n| + K) * C) * Real.exp (-δ * |x.2|)) :=
          add_le_add (mul_le_mul h4 h3 (by positivity) (norm_nonneg _))
            (mul_le_mul h5 h1 (abs_nonneg _) (norm_nonneg _))
      _ = (C + (2 * |π * n| + K) * C) * Real.exp (-δ * |x.2|) * ‖v‖ := by ring
      _ ≤ C₁ * Real.exp (-δ * |x.2|) * ‖v‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ he.le) (norm_nonneg _)
          simp only [C₁]; linarith
  have hedge : ∀ t : ℝ, modeSection k n c (0, t) ∈ R ∧ modeSection k n c (1, t) ∈ R := fun t => by
    constructor <;> refine (hR _).2 fun i => ?_ <;> rcases eq_or_ne i k with rfl | hi <;>
      simp [modeSection, *, Complex.mul_im, im_stripMode_left, im_stripMode_right]
  obtain ⟨ξ, hξ⟩ := exists_section_of_decay (p := p) (F₀ := fun _ => R) (F₁ := fun _ => R) hu hδ
    hbound hedge
  refine ⟨ξ, hξ.mono fun x hx => by simp only [hx], ?_⟩
  filter_upwards [hD ξ, hξ] with x hx hxξ
  rw [hx, hxξ]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA, hfd]
  rcases eq_or_ne i k with rfl | hi
  · simp only [Pi.single_eq_same, modeSection, modeBlock, (hder x).1, (hder x).2, c', modeRate]
    push_cast
    ring
  · simp [modeSection, modeBlock, hi]

end FloerAnalysis
