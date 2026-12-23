/-
Tubes around a framed link whose radial segments along the framing are straight.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Straight tubes

The band of a surgery presentation is swept linearly by the framing vectors. A tube with this
property is obtained from the framed coordinates about the link by shrinking each of the two
disc coordinates with an increasing bounded function that is the identity on `[-1, 1]`.

## Main results

* `Canon.SpatialFramedLink.exists_hasTubeFramings_straight`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon

/-- An increasing bounded function which is the identity on `[-1, 1]`. -/
private def confine (x : ℝ) : ℝ :=
  x + smoothTransition (x - 1) * (2 + arctan x - x) +
    smoothTransition (-x - 1) * (-2 + arctan x - x)

private theorem confine_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : confine x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [confine, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

private theorem contDiff_confine : ContDiff ℝ ∞ confine := by
  refine (contDiff_id.add ?_).add ?_
  · exact (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      ((contDiff_const.add contDiff_arctan).sub contDiff_id)
  · exact (smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const)).mul
      ((contDiff_const.add contDiff_arctan).sub contDiff_id)

private theorem abs_confine_lt (x : ℝ) : |confine x| < 4 := by
  have hb : |arctan x| < 2 := abs_lt.2
    ⟨by linarith [neg_pi_div_two_lt_arctan x, pi_le_four], by
      linarith [arctan_lt_pi_div_two x, pi_le_four]⟩
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
  have h0 := smoothTransition.nonneg
  have h1 := smoothTransition.le_one
  rw [confine]
  rcases le_or_gt x 1 with hx | hx
  · rw [smoothTransition.zero_of_nonpos (by linarith : x - 1 ≤ 0)]
    rcases le_or_gt (-1) x with hx' | hx'
    · rw [smoothTransition.zero_of_nonpos (by linarith : -x - 1 ≤ 0), abs_lt]
      constructor <;> linarith
    · rcases le_or_gt (-2) x with hx'' | hx''
      · set s := smoothTransition (-x - 1)
        have : 0 ≤ s := h0 _
        have : s ≤ 1 := h1 _
        rw [abs_lt]
        constructor <;> nlinarith
      · rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ -x - 1), abs_lt]
        constructor <;> linarith
  · rw [smoothTransition.zero_of_nonpos (by linarith : -x - 1 ≤ 0)]
    rcases le_or_gt x 2 with hx' | hx'
    · set s := smoothTransition (x - 1)
      have : 0 ≤ s := h0 _
      have : s ≤ 1 := h1 _
      rw [abs_lt]
      constructor <;> nlinarith
    · rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ x - 1), abs_lt]
      constructor <;> linarith

private theorem deriv_confine_pos (x : ℝ) : 0 < deriv confine x := by
  have hs : ∀ y, HasDerivAt smoothTransition (deriv smoothTransition y) y := fun y =>
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) y).hasDerivAt
  have hs0 : ∀ y, 0 ≤ deriv smoothTransition y := fun y => smoothTransition.monotone.deriv_nonneg
  have hout : ∀ y, y < 0 ∨ 1 < y → deriv smoothTransition y = 0 := fun y hy => by
    rcases hy with hy | hy
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (0 : ℝ))
        (Filter.mem_of_superset (Iio_mem_nhds hy) fun z hz => ?_), deriv_const]
      exact smoothTransition.zero_of_nonpos (le_of_lt hz)
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (1 : ℝ))
        (Filter.mem_of_superset (Ioi_mem_nhds hy) fun z hz => ?_), deriv_const]
      exact smoothTransition.one_of_one_le (le_of_lt hz)
  set d : ℝ := 1 / (1 + x ^ 2) with hd
  have hd0 : 0 < d := by positivity
  have h1 := ((hs (x - 1)).comp x ((hasDerivAt_id x).sub_const 1)).mul
    (((hasDerivAt_arctan x).const_add 2).sub (hasDerivAt_id x))
  have h2 := ((hs (-x - 1)).comp x ((hasDerivAt_id x).neg.sub_const 1)).mul
    (((hasDerivAt_arctan x).const_add (-2)).sub (hasDerivAt_id x))
  have htot : HasDerivAt confine _ x := ((hasDerivAt_id x).add h1).add h2
  rw [htot.deriv]
  simp only [Function.comp_apply, id_eq, mul_one, mul_neg, Pi.sub_apply, Pi.neg_apply, ← hd]
  have hb1 := neg_pi_div_two_lt_arctan x
  have hb2 := arctan_lt_pi_div_two x
  have hq : ∀ y, 0 ≤ smoothTransition y ∧ smoothTransition y ≤ 1 := fun y =>
    ⟨smoothTransition.nonneg y, smoothTransition.le_one y⟩
  have e1 : 0 ≤ deriv smoothTransition (x - 1) * (2 + arctan x - x) := by
    rcases le_or_gt x 2 with h | h
    · rcases lt_or_ge x 1 with h' | h'
      · rw [hout _ (Or.inl (by linarith)), zero_mul]
      · have : 0 ≤ arctan x := arctan_nonneg.2 (by linarith)
        exact mul_nonneg (hs0 _) (by linarith)
    · rw [hout _ (Or.inr (by linarith)), zero_mul]
  have e2 : deriv smoothTransition (-x - 1) * (-2 + arctan x - x) ≤ 0 := by
    rcases le_or_gt (-2) x with h | h
    · rcases lt_or_ge (-1) x with h' | h'
      · rw [hout _ (Or.inl (by linarith)), zero_mul]
      · have : arctan x ≤ 0 := by
          have := arctan_mono (show x ≤ 0 by linarith)
          rwa [arctan_zero] at this
        exact mul_nonpos_of_nonneg_of_nonpos (hs0 _) (by linarith)
    · rw [hout _ (Or.inr (by linarith)), zero_mul]
  obtain ⟨a0, a1⟩ := hq (x - 1)
  obtain ⟨b0, b1⟩ := hq (-x - 1)
  rcases le_or_gt x 0 with hx | hx
  · rw [smoothTransition.zero_of_nonpos (by linarith : x - 1 ≤ 0)] at *
    nlinarith [mul_nonneg b0 hd0.le, e1, e2]
  · rw [smoothTransition.zero_of_nonpos (by linarith : -x - 1 ≤ 0)] at *
    nlinarith [mul_nonneg a0 hd0.le, e1, e2]

private theorem injective_confine : Function.Injective confine :=
  (strictMono_of_deriv_pos deriv_confine_pos).injective

/-- Both coordinates of a complex number confined, scaled by `η`. -/
private def confineDisc (η : ℝ) (w : ℂ) : ℂ := ⟨η * confine w.re, η * confine w.im⟩

private theorem confineDisc_eq (η : ℝ) :
    confineDisc η = fun w => η • (confine w.re • (1 : ℂ) + confine w.im • Complex.I) :=
  funext fun w => Complex.ext (by simp [confineDisc]) (by simp [confineDisc])

private theorem contDiff_confineDisc (η : ℝ) : ContDiff ℝ ∞ (confineDisc η) := by
  rw [confineDisc_eq]
  exact (((contDiff_confine.comp Complex.reCLM.contDiff).smul contDiff_const).add
    ((contDiff_confine.comp Complex.imCLM.contDiff).smul contDiff_const)).const_smul η

private theorem surjective_fderiv_confineDisc {η : ℝ} (hη : 0 < η) (w : ℂ) :
    Function.Surjective (fderiv ℝ (confineDisc η) w) := by
  have hc : ∀ y, HasDerivAt confine (deriv confine y) y := fun y =>
    (contDiff_confine.differentiable (by simp) y).hasDerivAt
  have h := ((((hc w.re).comp_hasFDerivAt w Complex.reCLM.hasFDerivAt).smul_const (1 : ℂ)).add
    (((hc w.im).comp_hasFDerivAt w Complex.imCLM.hasFDerivAt).smul_const Complex.I)).const_smul η
  rw [confineDisc_eq]
  rw [show fderiv ℝ (fun w : ℂ => η • (confine w.re • (1 : ℂ) + confine w.im • Complex.I)) w = _
    from h.fderiv]
  have ha := deriv_confine_pos w.re
  have hb := deriv_confine_pos w.im
  intro z
  obtain ⟨a, hA⟩ : ∃ a : ℝ, η * deriv confine w.re * a = z.re :=
    ⟨z.re / (η * deriv confine w.re), by field_simp⟩
  obtain ⟨b, hB⟩ : ∃ b : ℝ, η * deriv confine w.im * b = z.im :=
    ⟨z.im / (η * deriv confine w.im), by field_simp⟩
  refine ⟨(a : ℂ) + (b : ℂ) * Complex.I, ?_⟩
  apply Complex.ext
  · simp [← hA, mul_assoc]
  · simp [← hB, mul_assoc]

private theorem norm_confineDisc_lt {η : ℝ} (hη : 0 < η) (w : ℂ) :
    ‖confineDisc η w‖ < 8 * η := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  show |η * confine w.re| + |η * confine w.im| < _
  rw [abs_mul, abs_mul, abs_of_pos hη]
  nlinarith [abs_confine_lt w.re, abs_confine_lt w.im]

private theorem injective_confineDisc {η : ℝ} (hη : 0 < η) :
    Function.Injective (confineDisc η) := fun a b h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [confineDisc] at h1 h2
  exact Complex.ext (injective_confine (mul_left_cancel₀ hη.ne' h1))
    (injective_confine (mul_left_cancel₀ hη.ne' h2))

private theorem confineDisc_ofReal (η : ℝ) {c : ℝ} (hc : |c| ≤ 1) :
    confineDisc η (c : ℂ) = ((η * c : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [confineDisc, confine_of_abs_le hc]
  · simp [confineDisc, confine_of_abs_le (show |(0 : ℝ)| ≤ 1 by simp)]

/-- **Every framed link has tubes that realise its framing numbers and are straight along the
framing**: between the core and the longitude the radial segments are swept linearly by one
positive multiple of the framing vectors, and the differential at a point of the core sends the
three coordinate vectors to the velocity, that multiple of the framing and that multiple of their
normal vector. -/
theorem SpatialFramedLink.exists_hasTubeFramings_straight (L : SpatialFramedLink) :
    ∃ (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (ε : ℝ), 0 < ε ∧
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      (∀ i s, ∀ c ∈ Icc (0 : ℝ) 1, τ i (s, (c : ℂ)) = L.curve i s + (c * ε) • L.framing i s) ∧
      ∀ i t (q : ℝ × ℂ), fderiv ℝ (τ i) (t, 0) q = q.1 • deriv (L.curve i) t +
        (q.2.re * ε) • L.framing i t +
          (q.2.im * ε) • normalVector (deriv (L.curve i) t) (L.framing i t) := by
  obtain ⟨δ, f, hδ, -, hf, hfv, -, hg⟩ := L.toLink.exists_tubeMaps_along
    (v := L.framing) (fun i => (L.isFraming i).smooth) (fun i => (L.isFraming i).periodic)
    (fun i => (L.isFraming i).ne_smul_deriv) one_pos
  set η : ℝ := δ / 9 with hη'
  have hη : 0 < η := by positivity
  set B := OpenPartialHomeomorph.univBall (0 : ℂ) δ
  have hball : ∀ w, confineDisc η w ∈ B.target := fun w => by
    rw [OpenPartialHomeomorph.univBall_target _ hδ, mem_ball_zero_iff]
    linarith [norm_confineDisc_lt hη w]
  have hB : ∀ w, B (B.symm (confineDisc η w)) = confineDisc η w := fun w => B.right_inv (hball w)
  let τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i p =>
    tubeCoordinates (L.curve i) (L.framing i) (p.1, confineDisc η p.2)
  have hτf : ∀ i p, τ i p = f i (Circle.exp (2 * π * p.1), B.symm (confineDisc η p.2)) :=
    fun i p => by
      rw [hfv i (p.1, B.symm (confineDisc η p.2))]
      show _ = tubeCoordinates _ _ (p.1, B (B.symm (confineDisc η p.2)))
      rw [hB]
  have hτ : L.toLink.IsOpenTubeFamily τ :=
    { smooth := fun i => (contDiff_tubeCoordinates (L.smooth i) (L.isFraming i).smooth).comp
        (contDiff_fst.prodMk ((contDiff_confineDisc η).comp contDiff_snd))
      periodic := fun i t z => by
        rw [hτf, hτf]
        simp [mul_add, Circle.exp_add]
      deriv_bijective := fun i p => by
        have hsurj : Function.Surjective (fderiv ℝ (τ i) p) := by
          obtain ⟨g, hg₁, hg₂, hg₃⟩ := hg i
          set T := tubeCoordinates (L.curve i) (L.framing i)
          have hT : Differentiable ℝ T :=
            (contDiff_tubeCoordinates (L.smooth i) (L.isFraming i).smooth).differentiable (by simp)
          set q : ℝ × ℂ := (p.1, B.symm (confineDisc η p.2))
          have hgT : g = T ∘ fun a : ℝ × ℂ => (a.1, B a.2) :=
            funext fun a => (hg₂ a).symm.trans (hfv i a)
          have hBd : DifferentiableAt ℝ (fun a : ℝ × ℂ => (a.1, B a.2)) q :=
            differentiableAt_fst.prodMk
              (((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable (by simp) _).comp
                q differentiableAt_snd)
          have hT' : Function.Surjective (fderiv ℝ T (p.1, confineDisc η p.2)) := by
            have h := (hg₃ q).2
            rw [hgT, fderiv_comp q (hT _) hBd, ContinuousLinearMap.coe_comp] at h
            have h' := h.of_comp
            rwa [show (q.1, B q.2) = (p.1, confineDisc η p.2) from Prod.ext rfl (hB _)] at h'
          have hR : HasFDerivAt (fun a : ℝ × ℂ => (a.1, confineDisc η a.2))
              ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
                ((fderiv ℝ (confineDisc η) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
            hasFDerivAt_fst.prodMk
              ((((contDiff_confineDisc η).differentiable (by simp) _).hasFDerivAt).comp p
                hasFDerivAt_snd)
          rw [show τ i = T ∘ fun a : ℝ × ℂ => (a.1, confineDisc η a.2) from rfl,
            ((hT _).hasFDerivAt.comp p hR).fderiv]
          rw [ContinuousLinearMap.coe_comp]
          refine hT'.comp fun z => ?_
          obtain ⟨w, hw⟩ := surjective_fderiv_confineDisc hη p.2 z.2
          exact ⟨(z.1, w), Prod.ext rfl hw⟩
        exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (fderiv ℝ (τ i) p).toLinearMap) (by simp [Complex.finrank_real_complex])).2 hsurj,
          hsurj⟩
      eq_imp := fun i j p q h => by
        rw [hτf, hτf] at h
        have hpq := hf.injective (a₁ := (i, Circle.exp (2 * π * p.1), B.symm (confineDisc η p.2)))
          (a₂ := (j, Circle.exp (2 * π * q.1), B.symm (confineDisc η q.2))) h
        simp only [Prod.mk.injEq] at hpq
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hpq.2.1.symm
        refine ⟨hpq.1, injective_confineDisc hη ?_, k,
          mul_left_cancel₀ two_pi_pos.ne' (by linear_combination hk)⟩
        rw [← hB p.2, hpq.2.2, hB]
      core := fun i t => by
        have h := confineDisc_ofReal η (c := 0) (by simp)
        simp only [Complex.ofReal_zero, mul_zero] at h
        simp [τ, h, tubeCoordinates] }
  have hline : ∀ i t, ∀ x : ℝ, |x| ≤ 1 →
      τ i (t, (x : ℂ)) = L.curve i t + (x * η) • L.framing i t := fun i t x hx => by
    simp only [τ, tubeCoordinates, confineDisc_ofReal η hx]
    simp [mul_comm]
  have hvec : ∀ i t, Link.tubeVector τ i t = η • L.framing i t := fun i t => by
    have h1 : HasDerivAt (fun x : ℝ => τ i (t, (x : ℂ))) (Link.tubeVector τ i t) 0 :=
      ((hτ.smooth i).differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp) (by simp)
    have h2 : HasDerivAt (fun x : ℝ => τ i (t, (x : ℂ))) (η • L.framing i t) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const η).smul_const (L.framing i t)).const_add
        (L.curve i t)
      rw [one_mul] at this
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with x hx
      exact hline i t x (abs_le.2 hx)
    exact h1.unique h2
  have hder : ∀ i t (q : ℝ × ℂ), fderiv ℝ (τ i) (t, 0) q = q.1 • deriv (L.curve i) t +
      (q.2.re * η) • L.framing i t +
        (q.2.im * η) • normalVector (deriv (L.curve i) t) (L.framing i t) := fun i t q => by
    have hT := (hasStrictFDerivAt_tubeCoordinates (L.smooth i) (L.isFraming i).smooth t).hasFDerivAt
    have hnear : (fun a : ℝ × ℂ => (a.1, confineDisc η a.2)) =ᶠ[𝓝 (t, 0)]
        fun a => ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (η • ContinuousLinearMap.snd ℝ ℝ ℂ)) a := by
      have hc : ∀ᶠ a : ℝ × ℂ in 𝓝 (t, 0), |a.2.re| < 1 ∧ |a.2.im| < 1 :=
        ((isOpen_lt (Complex.continuous_re.comp continuous_snd).abs continuous_const).inter
          (isOpen_lt (Complex.continuous_im.comp continuous_snd).abs continuous_const)).mem_nhds
          ⟨by simp, by simp⟩
      filter_upwards [hc] with a ha
      refine Prod.ext rfl (Complex.ext ?_ ?_)
      · simp [confineDisc, confine_of_abs_le ha.1.le]
      · simp [confineDisc, confine_of_abs_le ha.2.le]
    have hR := ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (η • ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.congr_of_eventuallyEq hnear
    have hval : ((t, confineDisc η 0) : ℝ × ℂ) = (t, 0) :=
      Prod.ext rfl (by simpa using confineDisc_ofReal η (c := 0) (by simp))
    have hcomp := (hval ▸ hT).comp (t, (0 : ℂ))
      (g := tubeCoordinates (L.curve i) (L.framing i))
      (f := fun a : ℝ × ℂ => (a.1, confineDisc η a.2)) hR
    rw [show τ i = tubeCoordinates (L.curve i) (L.framing i) ∘
      fun a : ℝ × ℂ => (a.1, confineDisc η a.2) from rfl, hcomp.fderiv]
    simp [mul_comm]
  refine ⟨τ, η, hη, Link.hasTubeFramings_of_hasPushOffLinking hτ fun i => ?_,
    fun i s c hc => hline i s c (abs_le.2 ⟨by linarith [hc.1], hc.2⟩), hder⟩
  rw [show Link.tubeVector τ i = _ from funext (hvec i)]
  exact (L.hasPushOffLinking_framingNumber i).smul_pos hη

end Canon
