/-
A neighbourhood of two circles that cross once, as a neighbourhood of two circles of the torus.
-/
import Canon.Lemmas.FloerAnalysis.Stab.CrossChart.Basic
import Canon.Lemmas.FloerAnalysis.Stab.CrossFunction
import Canon.Lemmas.FloerAnalysis.Stab.CrossFunction.Basic
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Neighbourhoods of a cross

Two functions without zeros give a map to the torus of two angles, their arguments.  The two
angle functions of a cross give such a map that carries the two circles bijectively onto the two
coordinate circles and has positive Jacobian determinant along them, so it is an orientation
preserving diffeomorphism of a neighbourhood of the cross.  Hence two crosses on two surfaces
have neighbourhoods that are diffeomorphic as pairs of crossed circles, preserving orientation.

## Main results

* `FloerAnalysis.Stab.exists_crossChart`: the chart of a cross.
* `FloerAnalysis.Stab.exists_crossGerm`: the diffeomorphism between two crosses.
-/

open Set Filter Function Complex HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis.Stab

/-- The projection of the plane onto the torus of two angles has identity derivative and is
smooth. -/
theorem hasMFDerivAt_proj (z : ℂ) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ AngleTorus.proj z ∧
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) AngleTorus.proj z (ContinuousLinearMap.id ℝ ℂ) := by
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (AngleTorus.proj z) z (mem_chart_source ℂ _)
  have hev : (fun w => chartAt ℂ (AngleTorus.proj z) (AngleTorus.proj w)) =ᶠ[𝓝 z]
      fun w => w + c := hc
  refine ⟨?_, AngleTorus.continuous_proj.continuousAt, ?_⟩
  · rw [contMDiffAt_iff]
    refine ⟨AngleTorus.continuous_proj.continuousAt, ?_⟩
    simp only [mfld_simps, contDiffWithinAt_univ]
    exact (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hev
  · simp only [writtenInExtChartAt, mfld_simps]
    exact ((hasFDerivAt_id (𝕜 := ℝ) z).add_const c).congr_of_eventuallyEq hev
      |>.hasFDerivWithinAt

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The arguments of two complex functions, as a map to the torus of two angles. -/
def crossMap (F G : S → ℂ) (x : S) : AngleTorus :=
  AngleTorus.mk (Circle.exp (F x).arg) (Circle.exp (G x).arg)

/-- Near a non-zero number the argument is the imaginary part of a logarithm, up to turns. -/
theorem exp_arg_eq {z₀ z : ℂ} (h₀ : z₀ ≠ 0) (hz : z ≠ 0) :
    Circle.exp z.arg = Circle.exp (z₀.arg + (log (z / z₀)).im) := by
  rw [log_im, ← Real.Angle.toCircle_coe, ← Real.Angle.toCircle_coe, Real.Angle.coe_add,
    ← arg_mul_coe_angle h₀ (div_ne_zero hz h₀), mul_div_cancel₀ z h₀]

/-- The map of two functions without zeros to the torus is smooth, and its derivative has the
logarithmic derivatives as coordinates. -/
theorem contMDiffAt_crossMap {F G : S → ℂ} {x : S}
    (hF : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F x) (hG : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G x)
    (hF0 : F x ≠ 0) (hG0 : G x ≠ 0) {A B : ℂ →L[ℝ] ℂ}
    (hA : HasFDerivAt (F ∘ (chartAt ℂ x).symm) A (chartAt ℂ x x))
    (hB : HasFDerivAt (G ∘ (chartAt ℂ x).symm) B (chartAt ℂ x x)) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (crossMap F G) x ∧
      ∀ w : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (crossMap F G) x : ℂ →L[ℝ] ℂ) w =
        ((A w / F x).im : ℂ) + ((B w / G x).im : ℂ) * I := by
  set h : S → ℂ := fun y => (((F x).arg + (log (F y / F x)).im : ℝ) : ℂ) +
    (((G x).arg + (log (G y / G x)).im : ℝ) : ℂ) * I with hh
  have hlog : ∀ z₀ : ℂ, z₀ ≠ 0 → ContDiffAt ℝ ∞ (fun z : ℂ => (log (z / z₀)).im) z₀ := fun z₀ h₀ =>
    Complex.imCLM.contDiff.contDiffAt.comp z₀ ((((contDiffAt_log (x := z₀ / z₀)
      (by rw [div_self h₀]; exact one_mem_slitPlane)).comp (f := fun z : ℂ => z / z₀) z₀
        (contDiffAt_id.div_const z₀)).restrict_scalars ℝ))
  have hline : ContDiff ℝ ∞ fun p : ℝ => (p : ℂ) := Complex.ofRealCLM.contDiff
  have hhs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h x :=
    (((hline.contDiffAt.comp _ (contDiffAt_const.add (hlog _ hF0))).contMDiffAt).comp x hF).add
      ((((hline.contDiffAt.comp _ (contDiffAt_const.add (hlog _ hG0))).mul
        contDiffAt_const).contMDiffAt).comp x hG)
  have hev : crossMap F G =ᶠ[𝓝 x] AngleTorus.proj ∘ h := by
    filter_upwards [hF.continuousAt.eventually_ne hF0, hG.continuousAt.eventually_ne hG0]
      with y hy hy'
    simp only [comp_apply, hh, AngleTorus.proj_ofReal_add, crossMap, ← exp_arg_eq hF0 hy,
      ← exp_arg_eq hG0 hy']
  obtain ⟨hps, hpd⟩ := hasMFDerivAt_proj (h x)
  refine ⟨(hps.comp x hhs).congr_of_eventuallyEq hev, fun w => ?_⟩
  have hhd := hhs.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [hev.mfderiv_eq, (hpd.comp x hhd.hasMFDerivAt).mfderiv]
  show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x : ℂ →L[ℝ] ℂ) w = _
  set φ := chartAt ℂ x with hφ
  have hφx : φ.symm (φ x) = x := φ.left_inv (mem_chart_source ℂ x)
  have hd : ∀ {K : S → ℂ} {L : ℂ →L[ℝ] ℂ}, HasFDerivAt (K ∘ φ.symm) L (φ x) → K x ≠ 0 →
      HasFDerivAt (fun z => (K x).arg + (log (K (φ.symm z) / K x)).im)
        (imCLM.comp ((K x)⁻¹ • L)) (φ x) := by
    intro K L hK h0
    have h1 : HasFDerivAt (fun z => K (φ.symm z) / K x) ((K x)⁻¹ • L) (φ x) := by
      simp only [div_eq_mul_inv]
      exact hK.mul_const (K x)⁻¹
    have hval : K (φ.symm (φ x)) / K x = 1 := by rw [hφx, div_self h0]
    have h2 := (hasStrictFDerivAt_log_real (x := K (φ.symm (φ x)) / K x)
      (by rw [hval]; exact one_mem_slitPlane)).hasFDerivAt.comp
        (f := fun z => K (φ.symm z) / K x) (φ x) h1
    rw [hval, inv_one, one_smul, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at h2
    exact (imCLM.hasFDerivAt.comp (φ x) h2).const_add _
  have hh' : HasFDerivAt (h ∘ φ.symm)
      (ofRealCLM.comp (imCLM.comp ((F x)⁻¹ • A)) +
        I • ofRealCLM.comp (imCLM.comp ((G x)⁻¹ • B))) (φ x) :=
    (ofRealCLM.hasFDerivAt.comp (φ x) (hd hA hF0)).add
      ((ofRealCLM.hasFDerivAt.comp (φ x) (hd hB hG0)).mul_const I)
  have e : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x : ℂ →L[ℝ] ℂ) = _ :=
    (hh'.unique (hasFDerivAt_comp_chartAt_symm hhd)).symm
  have key : (ofRealCLM.comp (imCLM.comp ((F x)⁻¹ • A)) +
      I • ofRealCLM.comp (imCLM.comp ((G x)⁻¹ • B))) w =
        ((A w / F x).im : ℂ) + ((B w / G x).im : ℂ) * I := by
    simp [div_eq_inv_mul, mul_comm I]
  exact (congrArg (fun T : ℂ →L[ℝ] ℂ => T w) e).trans key

variable [RiemannSurface S]

/-- The derivative of the point `exp (i φ) / exp (i θ₀)` of the circle in the angle `φ`. -/
theorem hasDerivAt_exp_div (θ₀ θ : ℝ) :
    HasDerivAt (fun φ : ℝ => ((Circle.exp φ / Circle.exp θ₀ : Circle) : ℂ))
      (I * ((Circle.exp θ / Circle.exp θ₀ : Circle) : ℂ)) θ := by
  simp only [← Circle.exp_sub, Circle.coe_exp]
  exact (((HasDerivAt.ofReal_comp ((hasDerivAt_id θ).sub_const θ₀)).mul_const I).cexp).congr_deriv
    (by simp [mul_comm])

/-- **The chart of a cross.**  Two smoothly embedded circles of a compact Riemann surface that
meet in one point, and cross there, have a neighbourhood with an orientation preserving
diffeomorphism onto an open set of the torus that carries them onto the two coordinate
circles. -/
theorem exists_crossChart [CompactSpace S] {a b : Circle → S}
    (ha : IsCurveFamily fun _ : Fin 1 => a) (hb : IsCurveFamily fun _ : Fin 1 => b)
    (has : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a (Circle.exp θ))
    (hbs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b (Circle.exp θ))
    {sa tb : Circle} (hc : a sa = b tb) (hone : range a ∩ range b = {a sa})
    (hcross : (conj (velocity a sa) * velocity b tb).im ≠ 0) :
    ∃ Φ : OpenPartialHomeomorph S AngleTorus, range a ∪ range b ⊆ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ.symm Φ.target ∧
      (∀ x ∈ Φ.source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ y ∈ Φ.target, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm y : ℂ →L[ℝ] ℂ).det) ∧
      Φ '' range a = {q | q.2 = 1} ∧ Φ '' range b = {q | q.1 = 1} := by
  have : Nonempty S := ⟨a 1⟩
  set κ := (conj (velocity a sa) * velocity b tb).im with hκ
  have hκ' : (conj (velocity b tb) * velocity a sa).im = -κ := by
    rw [hκ]; simp [Complex.mul_im]; ring
  obtain ⟨F, hF, hFb, hFa, hFpos⟩ := exists_crossFunction hb ha hbs has hc.symm
    (by rw [inter_comm, hone, hc]) (k := -κ)
    (by rw [hκ', neg_mul_neg]; exact mul_self_pos.2 hcross)
  obtain ⟨G₀, hG₀, hG₀a, hG₀b, hG₀pos⟩ := exists_crossFunction ha hb has hbs hc hone (k := κ)
    (mul_self_pos.2 hcross)
  -- turn the second function so that it increases to the left of the first circle
  obtain ⟨T, σ, hT1, hTpos, hTu, hσ, hTI⟩ : ∃ (T : ℂ →L[ℝ] ℂ) (σ : Circle → Circle), T 1 = 1 ∧
      (∀ z : ℂ, 0 < κ * z.im → 0 < (T z).im) ∧ (∀ u : Circle, T (u : ℂ) = σ u) ∧
      Bijective σ ∧ ∀ u : Circle, 0 < κ * (T (I * (u : ℂ)) / T (u : ℂ)).im := by
    rcases lt_or_gt_of_ne hcross with hlt | hgt
    · refine ⟨conjCLE.toContinuousLinearMap, fun u => u⁻¹, map_one conj,
        fun z hz => neg_pos.2 ?_, fun u => (Circle.coe_inv_eq_conj u).symm,
        inv_involutive.bijective, fun u => ?_⟩
      · by_contra h
        nlinarith
      · show 0 < κ * (conj (I * (u : ℂ)) / conj (u : ℂ)).im
        rw [map_mul, Complex.conj_I, mul_div_assoc,
          div_self (by simp [Circle.coe_ne_zero u])]
        simp [hlt]
    · exact ⟨.id ℝ ℂ, id, rfl, fun z hz => (pos_iff_pos_of_mul_pos hz).1 hgt, fun u => rfl,
        bijective_id, fun u => by simp [hgt]⟩
  obtain ⟨G, hG_def⟩ : ∃ G : S → ℂ, G = T ∘ G₀ := ⟨_, rfl⟩
  have hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G := hG_def ▸ T.contMDiff.comp hG₀
  have hGa : ∀ s, G (a s) = 1 := fun s => by rw [hG_def, comp_apply, hG₀a, hT1]
  have hGb : ∀ t, G (b t) = σ (t / tb) := fun t => by rw [hG_def, comp_apply, hG₀b, hTu]
  have hΦa : ∀ s, crossMap F G (a s) = AngleTorus.mk (s / sa) 1 := fun s => by
    rw [crossMap, hFa, hGa, Circle.exp_arg, Complex.arg_one, Circle.exp_zero]
  have hΦb : ∀ t, crossMap F G (b t) = AngleTorus.mk 1 (σ (t / tb)) := fun t => by
    rw [crossMap, hFb, hGb, Complex.arg_one, Circle.exp_zero, Circle.exp_arg]
  have hne : ∀ x ∈ range a ∪ range b, F x ≠ 0 ∧ G x ≠ 0 := by
    rintro x (⟨s, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨by rw [hFa]; exact Circle.coe_ne_zero _, by rw [hGa]; exact one_ne_zero⟩
    · exact ⟨by rw [hFb]; exact one_ne_zero, by rw [hGb]; exact Circle.coe_ne_zero _⟩
  have hGd : ∀ x (w : ℂ), (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G x : ℂ →L[ℝ] ℂ) w =
      T ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G₀ x : ℂ →L[ℝ] ℂ) w) := fun x w => by
    rw [hG_def, (T.hasFDerivAt.hasMFDerivAt.comp x
      (hG₀.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv]
    rfl
  -- the determinant is positive on the cross
  have harea : ∀ v : ℂ, (conj v * (I * v)).im = normSq v := fun v => by
    simp [Complex.mul_im, Complex.normSq_apply]
  have hdet : ∀ x ∈ range a ∪ range b,
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (crossMap F G) x : ℂ →L[ℝ] ℂ).det := by
    intro x hx
    obtain ⟨DF, hDF⟩ : ∃ D : ℂ →L[ℝ] ℂ, D = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x := ⟨_, rfl⟩
    obtain ⟨DG, hDG⟩ : ∃ D : ℂ →L[ℝ] ℂ, D = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G x := ⟨_, rfl⟩
    obtain ⟨-, hd⟩ := contMDiffAt_crossMap (hF x) (hG x) (hne x hx).1 (hne x hx).2
      (A := DF) (B := DG)
      (hDF ▸ hasFDerivAt_comp_chartAt_symm (hF.mdifferentiable (by simp) x))
      (hDG ▸ hasFDerivAt_comp_chartAt_symm (hG.mdifferentiable (by simp) x))
    obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (crossMap F G) x := ⟨_, rfl⟩
    rw [← hL] at hd ⊢
    replace hd : ∀ w : ℂ, L w = ((DF w / F x).im : ℂ) + ((DG w / G x).im : ℂ) * I := hd
    obtain ⟨φa, hφa⟩ := Circle.exp_surjective sa
    obtain ⟨φb, hφb⟩ := Circle.exp_surjective tb
    rcases hx with ⟨s, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
      obtain ⟨v, hv⟩ : ∃ v : ℂ, v = velocity a (Circle.exp θ) := ⟨_, rfl⟩
      have hdF : DF v = I * F (a (Circle.exp θ)) := by
        rw [hDF, hv]
        refine mfderiv_apply_velocity (ha.contMDiff 0) (hF.mdifferentiable (by simp) _) ?_
        simp only [hFa, ← hφa]
        exact hasDerivAt_exp_div φa θ
      have hdG : DG v = 0 := by
        rw [hDG, hv]
        refine mfderiv_apply_velocity (ha.contMDiff 0) (hG.mdifferentiable (by simp) _) ?_
        simp only [hGa]
        exact hasDerivAt_const θ 1
      have hX : 0 < (DG (I * v)).im := by
        rw [hDG, hv]
        exact lt_of_lt_of_eq (hTpos _ (hG₀pos (Circle.exp θ)))
          (congrArg Complex.im (hGd _ (I * velocity a (Circle.exp θ)))).symm
      have h1 : L v = 1 := by
        rw [hd, hdF, hdG, mul_div_assoc, div_self (hne _ (Or.inl ⟨_, rfl⟩)).1]
        simp
      have h2 : 0 < (L (I * v)).im := by
        rw [hd, hGa]
        simpa using hX
      have h3 := im_conj_map_mul_map L v (I * v)
      rw [h1, harea, map_one, one_mul] at h3
      exact pos_of_mul_pos_left (h3 ▸ h2) (normSq_nonneg _)
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
      obtain ⟨v, hv⟩ : ∃ v : ℂ, v = velocity b (Circle.exp θ) := ⟨_, rfl⟩
      set u : Circle := Circle.exp θ / tb with hu
      have hdF : DF v = 0 := by
        rw [hDF, hv]
        refine mfderiv_apply_velocity (hb.contMDiff 0) (hF.mdifferentiable (by simp) _) ?_
        simp only [hFb]
        exact hasDerivAt_const θ 1
      have hdG : DG v = T (I * (u : ℂ)) := by
        rw [hDG, hv]
        refine mfderiv_apply_velocity (hb.contMDiff 0) (hG.mdifferentiable (by simp) _) ?_
        simp only [hG_def, comp_apply, hG₀b, hu, ← hφb]
        exact T.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_exp_div φb θ)
      have hY : 0 < -κ * (DF (I * v)).im := by
        rw [hDF, hv]
        exact hFpos (Circle.exp θ)
      set ε := (T (I * (u : ℂ)) / T (u : ℂ)).im
      have hGu : G (b (Circle.exp θ)) = T (u : ℂ) := by rw [hGb, hTu]
      have h1 : L v = (ε : ℂ) * I := by
        rw [hd, hdF, hdG, hGu, zero_div]
        simp [ε]
      have hX : 0 < -κ * (L (I * v)).re := by
        rw [hd, hFb]
        simpa using hY
      have h3 := im_conj_map_mul_map L v (I * v)
      rw [h1, harea] at h3
      have h4 : (conj ((ε : ℂ) * I) * L (I * v)).im = -(ε * (L (I * v)).re) := by
        simp [Complex.mul_im]
      rw [h4] at h3
      have h5 : 0 < κ * κ * (L.det * normSq v) := by
        have h6 : κ * κ * (L.det * normSq v) = κ * ε * (-κ * (L (I * v)).re) := by
          rw [← h3]; ring
        rw [h6]
        exact mul_pos (hTI u) hX
      exact pos_of_mul_pos_left (pos_of_mul_pos_right h5 (mul_self_nonneg κ)) (normSq_nonneg _)
  -- injective on the cross
  have hinj : InjOn (crossMap F G) (range a ∪ range b) := by
    have hab : ∀ s t, crossMap F G (a s) = crossMap F G (b t) → a s = b t := by
      intro s t h
      rw [hΦa, hΦb] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have hs : s = sa := div_eq_one.1 h1
      have ht : σ (t / tb) = σ 1 := by
        refine Eq.trans h2.symm (Subtype.ext ?_)
        show ((1 : Circle) : ℂ) = _
        rw [← hTu 1, Circle.coe_one, hT1]
      rw [hs, div_eq_one.1 (hσ.1 ht), hc]
    rintro _ (⟨s, rfl⟩ | ⟨t, rfl⟩) _ (⟨s', rfl⟩ | ⟨t', rfl⟩) h
    · rw [hΦa, hΦa] at h
      rw [div_left_inj.1 (Prod.ext_iff.1 h).1]
    · exact hab s t' h
    · exact (hab s' t h.symm).symm
    · rw [hΦb, hΦb] at h
      rw [div_left_inj.1 (hσ.1 (Prod.ext_iff.1 h).2)]
  -- and so near it
  set O : Set S := {x | F x ≠ 0 ∧ G x ≠ 0} with hO_def
  have hO : IsOpen O :=
    (isOpen_ne.preimage hF.continuous).inter (isOpen_ne.preimage hG.continuous)
  have hsm : ∀ x ∈ O, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (crossMap F G) x := fun x hx =>
    (contMDiffAt_crossMap (hF x) (hG x) hx.1 hx.2
      (hasFDerivAt_comp_chartAt_symm (hF.mdifferentiable (by simp) x))
      (hasFDerivAt_comp_chartAt_symm (hG.mdifferentiable (by simp) x))).1
  obtain ⟨N, hN, hNinj⟩ : ∃ N ∈ 𝓝ˢ (range a ∪ range b), InjOn (crossMap F G) N := by
    refine hinj.exists_mem_nhdsSet
      ((isCompact_range (ha.continuous 0)).union (isCompact_range (hb.continuous 0)))
      (fun x hx => (hsm x (hne x hx)).continuousAt) fun x hx => ?_
    exact IsLocalDiffeomorphAt.exists_injOn (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
      (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hO.mem_nhds (hne x hx)) hsm)
      ((fun (L : ℂ →L[ℝ] ℂ) (h : L.det ≠ 0) =>
        (L.toContinuousLinearEquivOfDetNeZero h).bijective) _ (hdet x hx).ne'))
  set U : Set S := interior (N ∩ O ∩
    {x | 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (crossMap F G) x : ℂ →L[ℝ] ℂ).det}) with hU_def
  have hcrossU : range a ∪ range b ⊆ U := fun x hx => by
    rw [hU_def, mem_interior_iff_mem_nhds]
    refine inter_mem (inter_mem (nhds_le_nhdsSet hx hN) (hO.mem_nhds (hne x hx))) ?_
    exact eventually_det_mfderiv_pos (eventually_of_mem (hO.mem_nhds (hne x hx)) hsm) (hdet x hx)
  have hUsub : U ⊆ N ∩ O ∩
      {x | 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (crossMap F G) x : ℂ →L[ℝ] ℂ).det} := interior_subset
  obtain ⟨Φ, hsrc, hcoe, hsymm, hdsymm⟩ := exists_openPartialHomeomorph_of_det_pos
    (U := U) isOpen_interior (fun x hx => (hsm x (hUsub hx).1.2).contMDiffWithinAt)
    (hNinj.mono fun x hx => (hUsub hx).1.1) fun x hx => (hUsub hx).2
  refine ⟨Φ, hsrc ▸ hcrossU, ?_, hsymm, ?_, hdsymm, ?_, ?_⟩
  · rw [hsrc, hcoe]
    exact fun x hx => (hsm x (hUsub hx).1.2).contMDiffWithinAt
  · rw [hsrc, hcoe]
    exact fun x hx => (hUsub hx).2
  · rw [hcoe, ← range_comp]
    ext q
    simp only [mem_range, comp_apply, hΦa, mem_ofPred_eq]
    exact ⟨by rintro ⟨s, rfl⟩; rfl, fun h => ⟨q.1 * sa, Prod.ext (mul_div_cancel_right q.1 sa)
      h.symm⟩⟩
  · rw [hcoe, ← range_comp]
    ext q
    simp only [mem_range, comp_apply, hΦb, mem_ofPred_eq]
    refine ⟨by rintro ⟨s, rfl⟩; rfl, fun h => ?_⟩
    obtain ⟨u, hu⟩ := hσ.2 q.2
    exact ⟨u * tb, Prod.ext h.symm (by rw [mul_div_cancel_right]; exact hu)⟩

/-- **Two crosses have diffeomorphic neighbourhoods.**  For two crosses on two compact Riemann
surfaces, an orientation preserving diffeomorphism of open neighbourhoods carries the one pair of
circles onto the other. -/
theorem exists_crossGerm [CompactSpace S] {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] [CompactSpace S'] {a b : Circle → S} {a' b' : Circle → S'}
    (ha : IsCurveFamily fun _ : Fin 1 => a) (hb : IsCurveFamily fun _ : Fin 1 => b)
    (has : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a (Circle.exp θ))
    (hbs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b (Circle.exp θ))
    {sa tb : Circle} (hc : a sa = b tb) (hone : range a ∩ range b = {a sa})
    (hcross : (conj (velocity a sa) * velocity b tb).im ≠ 0)
    (ha' : IsCurveFamily fun _ : Fin 1 => a') (hb' : IsCurveFamily fun _ : Fin 1 => b')
    (has' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a' (Circle.exp θ))
    (hbs' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b' (Circle.exp θ))
    {sa' tb' : Circle} (hc' : a' sa' = b' tb') (hone' : range a' ∩ range b' = {a' sa'})
    (hcross' : (conj (velocity a' sa') * velocity b' tb').im ≠ 0) :
    ∃ e : OpenPartialHomeomorph S S', range a ∪ range b ⊆ e.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target ∧
      (∀ x ∈ e.source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧
      e '' range a = range a' ∧ e '' range b = range b' := by
  obtain ⟨Φ, hΦs, hΦ, hΦ', hΦd, -, hΦa, hΦb⟩ := exists_crossChart ha hb has hbs hc hone hcross
  obtain ⟨Ψ, hΨs, hΨ, hΨ', -, hΨd, hΨa, hΨb⟩ :=
    exists_crossChart ha' hb' has' hbs' hc' hone' hcross'
  have hback : ∀ A : Set S', A ⊆ Ψ.source → ∀ Q, Ψ '' A = Q → Q ⊆ Ψ.target ∧ Ψ.symm '' Q = A := by
    rintro A hA Q rfl
    refine ⟨image_subset_iff.2 fun x hx => Ψ.map_source (hA hx), ?_⟩
    rw [image_image]
    exact (image_congr fun x hx => Ψ.left_inv (hA hx)).trans (image_id A)
  obtain ⟨hta, hsa'⟩ := hback _ (fun x hx => hΨs (Or.inl hx)) _ hΨa
  obtain ⟨htb, hsb'⟩ := hback _ (fun x hx => hΨs (Or.inr hx)) _ hΨb
  refine ⟨Φ ≫ₕ Ψ.symm, fun x hx => ⟨hΦs hx, ?_⟩, ?_, ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases hx with hx | hx
    · exact hta (hΦa ▸ mem_image_of_mem Φ hx)
    · exact htb (hΦb ▸ mem_image_of_mem Φ hx)
  · exact hΨ'.comp (hΦ.mono fun x hx => hx.1) fun x hx => hx.2
  · exact hΦ'.comp (hΨ.mono fun x hx => hx.1) fun x hx => hx.2
  · show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Ψ.symm ∘ Φ) x : ℂ →L[ℝ] ℂ).det
    rw [det_mfderiv_comp (g := Ψ.symm) (f := Φ) (x := x)
      ((hΨ'.contMDiffAt (Ψ.open_target.mem_nhds hx.2)).mdifferentiableAt (by simp))
      ((hΦ.contMDiffAt (Φ.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp))]
    exact mul_pos (hΨd _ hx.2) (hΦd _ hx.1)
  · rw [OpenPartialHomeomorph.coe_trans, image_comp, hΦa, hsa']
  · rw [OpenPartialHomeomorph.coe_trans, image_comp, hΦb, hsb']

end FloerAnalysis.Stab
