/-
Subharmonic functions along the curves of the adapted hyperboloid structure.
-/
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Chart
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Identity

/-!
# Subharmonic functions along curves

Along a holomorphic curve for the adapted structure the height `a` is subharmonic, and so is the
square of `F = η (2 + η² - ξ²)`, in the weak sense of `IsSubharmonicChartwise`.

## Main results

* `EmbeddedContact.Hyperboloid.laplacian_chartHeight`.
* `EmbeddedContact.Hyperboloid.isSubharmonicChartwise_height`,
  `isSubharmonicChartwise_potential_sq`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 Manifold3.RadialForm FloerAnalysis

noncomputable section

namespace EmbeddedContact.Hyperboloid

/-- The form as a field of linear functionals. -/
def formFunctional (p : Space3) : Space3 →L[ℝ] ℝ :=
  coeff 0 p • EuclideanSpace.proj (0 : Fin 3) + coeff 1 p • EuclideanSpace.proj (1 : Fin 3) +
    coeff 2 p • EuclideanSpace.proj (2 : Fin 3)

theorem formFunctional_apply (p v : Space3) : formFunctional p v = form p (fun _ => v) := by
  rw [form_eq]
  simp [formFunctional]

theorem contDiff_formFunctional : ContDiff ℝ ∞ formFunctional :=
  (((contDiff_coeff 0).smul contDiff_const).add ((contDiff_coeff 1).smul contDiff_const)).add
    ((contDiff_coeff 2).smul contDiff_const)

/-- The exterior derivative as the antisymmetrised differential of the functional. -/
theorem fderiv_formFunctional_sub (p u v : Space3) :
    fderiv ℝ formFunctional p u v - fderiv ℝ formFunctional p v u =
      Manifold.extDeriv (𝓡 3) form p ![u, v] := by
  have hd : Manifold.extDeriv (𝓡 3) form p ![u, v] =
      _root_.extDeriv (RadialForm.form coeff) p ![u, v] :=
    congrArg (fun η : Space3 [⋀^Fin 2]→L[ℝ] ℝ => η ![u, v])
      (congrFun (Manifold.extDeriv_self (E := Space3) (V := ℝ) (k := 1)
        (RadialForm.form coeff)) p)
  have hc : ∀ i, HasFDerivAt (coeff i) (fderiv ℝ (coeff i) p) p := fun i =>
    ((contDiff_coeff i).differentiable (by simp) p).hasFDerivAt
  have h : HasFDerivAt (RadialForm.form coeff) _ p :=
    ((((hc 0).smul_const (dx 0)).fun_add ((hc 1).smul_const (dx 1))).fun_add
      ((hc 2).smul_const (dx 2))).congr_of_eventuallyEq (Eventually.of_forall fun q => by
      simp [RadialForm.form, Fin.sum_univ_three])
  have h' : HasFDerivAt formFunctional _ p :=
    ((((hc 0).smul_const (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ)).fun_add
      ((hc 1).smul_const (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ))).fun_add
      ((hc 2).smul_const (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ)))
  rw [hd, ← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ, h.fderiv,
    h'.fderiv]
  simp [dx_apply]

/-- The potential `η (2 + η² - ξ²)` of a point. -/
def potentialFun (p : Space3) : ℝ := Identity.potential (p 2) (level₃ p)

theorem contDiff_level₃ : ContDiff ℝ ∞ level₃ := by
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : Space3 => p j := fun j =>
    (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).contDiff
  have hu : ContDiff ℝ ∞ radiusSq := ((hp 0).pow 2).add ((hp 1).pow 2)
  exact ((contDiff_root.comp (hp 2)).mul (contDiff_const.sub hu)).div (contDiff_const.add hu)
    fun p => (one_add_radiusSq_pos p).ne'

theorem contDiff_potentialFun : ContDiff ℝ ∞ potentialFun := by
  have hp : ContDiff ℝ ∞ fun p : Space3 => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ).contDiff
  exact hp.mul ((contDiff_const.add (hp.pow 2)).sub (contDiff_level₃.pow 2))

variable {u : Parametrisation Space3} (hu : u.IsCurve form adaptedStructure) {z₀ : u.Domain}
include hu

theorem isOpen_chartDomain_of_isCurve (z₀ : u.Domain) : IsOpen (chartDomain u z₀) := by
  have := hu.2.1
  exact isOpen_chartDomain u z₀

theorem contDiffOn_chartHeight : ContDiffOn ℝ ∞ (chartHeight u z₀) (chartDomain u z₀) :=
  fun _ hw => (hasFDerivAt_chart hu hw).1.contDiffWithinAt

theorem contDiffOn_chartPoint : ContDiffOn ℝ ∞ (chartPoint u z₀) (chartDomain u z₀) :=
  fun _ hw => (hasFDerivAt_chart hu hw).2.1.contDiffWithinAt

/-- The derivatives of the height are continuous. -/
theorem continuousAt_dirDeriv_chartHeight {w : ℂ} (hw : w ∈ chartDomain u z₀) (e : ℂ) :
    ContinuousAt (dirDeriv e (chartHeight u z₀)) w :=
  (contDiffAt_dirDeriv (m := 0) (hasFDerivAt_chart hu hw).1 (by norm_cast)).continuousAt

/-- The Laplacian of the height. -/
theorem laplacian_chartHeight {w : ℂ} (hw : w ∈ chartDomain u z₀) :
    complexLaplacian (chartHeight u z₀) w = 2 * stretch (chartPoint u z₀ w) *
      (frameCoord₁ (chartPoint u z₀ w) (dirDeriv 1 (chartPoint u z₀) w) ^ 2 +
        frameCoord₂ (chartPoint u z₀ w) (dirDeriv 1 (chartPoint u z₀) w) ^ 2) := by
  obtain ⟨-, hf, -⟩ := hasFDerivAt_chart hu hw
  obtain ⟨-, -, e₁, e₂⟩ := chartEquations hu hw
  set f := chartPoint u z₀
  have hO : chartDomain u z₀ ∈ 𝓝 w := (isOpen_chartDomain_of_isCurve hu z₀).mem_nhds hw
  have hx : dirDeriv 1 (chartHeight u z₀) =ᶠ[𝓝 w]
      fun v => formFunctional (f v) (dirDeriv Complex.I f v) := by
    filter_upwards [hO] with v hv
    rw [formFunctional_apply]
    exact (chartEquations hu hv).1
  have hy : dirDeriv Complex.I (chartHeight u z₀) =ᶠ[𝓝 w]
      fun v => -formFunctional (f v) (dirDeriv 1 f v) := by
    filter_upwards [hO] with v hv
    rw [formFunctional_apply]
    exact (chartEquations hu hv).2.1
  have hfd : DifferentiableAt ℝ f w := hf.differentiableAt (by simp)
  have hf2 : ContDiffAt ℝ 2 f w := hf.of_le (by norm_cast)
  have hΦd : DifferentiableAt ℝ (fun v => formFunctional (f v)) w :=
    (contDiff_formFunctional.differentiable (by simp) (f w)).comp w hfd
  have hd : ∀ e, DifferentiableAt ℝ (dirDeriv e f) w := fun e =>
    (contDiffAt_dirDeriv (m := 1) hf2 (by norm_num)).differentiableAt (by norm_num)
  rw [complexLaplacian, (dirDeriv_congr hx).eq_of_nhds, (dirDeriv_congr hy).eq_of_nhds,
    dirDeriv_neg, dirDeriv_clm_apply hΦd (hd _), dirDeriv_clm_apply hΦd (hd _),
    dirDeriv_comp (contDiff_formFunctional.differentiable (by simp) _) hfd,
    dirDeriv_comp (contDiff_formFunctional.differentiable (by simp) _) hfd, dirDeriv_comm hf2]
  have h := fderiv_formFunctional_sub (f w) (dirDeriv 1 f w) (dirDeriv Complex.I f w)
  rw [extDeriv_form_frame, e₁, e₂] at h
  linarith

omit hu in
/-- The vertical part and the derivative of `ξ` of a vector, from its parts. -/
theorem two_and_levelDeriv (p w : Space3) :
    w 2 = form p (fun _ => w) * level₃ p +
        stretch p * (zetaRe p * frameCoord₂ p w - zetaIm p * frameCoord₁ p w) ∧
      levelDeriv p w = form p (fun _ => w) * p 2 +
        (zetaRe p * frameCoord₁ p w + zetaIm p * frameCoord₂ p w) +
        2 * p 2 * level₃ p * (zetaRe p * frameCoord₂ p w - zetaIm p * frameCoord₁ p w) := by
  constructor
  · conv_lhs => rw [eq_frame_sum p w]
    simp [reeb_two_eq, adaptedFrame₁_two, adaptedFrame₂_two]
    ring
  · conv_lhs => rw [eq_frame_sum p w]
    simp [levelDeriv_reeb, levelDeriv_adaptedFrame₁, levelDeriv_adaptedFrame₂]
    ring

/-- The coordinate `η` in a chart. -/
private abbrev chartEta (u : Parametrisation Space3) (z₀ : u.Domain) : ℂ → ℝ :=
  fun w => chartPoint u z₀ w 2

/-- The coordinate `ξ` in a chart. -/
private abbrev chartXi (u : Parametrisation Space3) (z₀ : u.Domain) : ℂ → ℝ :=
  fun w => level₃ (chartPoint u z₀ w)

/-- The coordinates `η` and `ξ` are smooth in a chart. -/
theorem contDiffAt_height_level {w : ℂ} (hw : w ∈ chartDomain u z₀) :
    ContDiffAt ℝ ∞ (chartEta u z₀) w ∧ ContDiffAt ℝ ∞ (chartXi u z₀) w :=
  ⟨(EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ).contDiff.contDiffAt.comp w
    (hasFDerivAt_chart hu hw).2.1,
    contDiff_level₃.contDiffAt.comp w (hasFDerivAt_chart hu hw).2.1⟩

/-- The derivatives of the two coordinates. -/
theorem dirDeriv_height_level {w : ℂ} (hw : w ∈ chartDomain u z₀) (e : ℂ) :
    dirDeriv e (chartEta u z₀) w = dirDeriv e (chartPoint u z₀) w 2 ∧
      dirDeriv e (chartXi u z₀) w =
        levelDeriv (chartPoint u z₀ w) (dirDeriv e (chartPoint u z₀) w) := by
  have hfd : DifferentiableAt ℝ (chartPoint u z₀) w :=
    (hasFDerivAt_chart hu hw).2.1.differentiableAt (by simp)
  refine ⟨dirDeriv_clm (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ) hfd, ?_⟩
  rw [dirDeriv_comp (hasFDerivAt_level₃ (chartPoint u z₀ w)).differentiableAt hfd,
    (hasFDerivAt_level₃ (chartPoint u z₀ w)).fderiv]

/-- The first order system of `η`, `ξ` and the height. -/
theorem firstOrder {r : ℂ} (hr : r ∈ chartDomain u z₀) :
    (1 + 2 * chartEta u z₀ r ^ 2) * dirDeriv 1 (chartXi u z₀) r -
      (-dirDeriv Complex.I (chartHeight u z₀) r *
      (chartEta u z₀ r + 2 * chartEta u z₀ r ^ 3 - 2 * chartEta u z₀ r * chartXi u z₀ r ^ 2) +
        dirDeriv Complex.I (chartEta u z₀) r -
      dirDeriv 1 (chartHeight u z₀) r * chartXi u z₀ r + 2 * (chartEta u z₀ r * chartXi u z₀ r) *
        dirDeriv 1 (chartEta u z₀) r) = 0 ∧
    (1 + 2 * chartEta u z₀ r ^ 2) * dirDeriv Complex.I (chartXi u z₀) r -
      (dirDeriv 1 (chartHeight u z₀) r *
      (chartEta u z₀ r + 2 * chartEta u z₀ r ^ 3 - 2 * chartEta u z₀ r * chartXi u z₀ r ^ 2) -
        dirDeriv 1 (chartEta u z₀) r -
      dirDeriv Complex.I (chartHeight u z₀) r * chartXi u z₀ r + 2 *
        (chartEta u z₀ r * chartXi u z₀ r) * dirDeriv Complex.I (chartEta u z₀) r) = 0 := by
  obtain ⟨a1, a2, q1, q2⟩ := chartEquations hu hr
  set f := chartPoint u z₀
  obtain ⟨c1, c2⟩ := two_and_levelDeriv (f r) (dirDeriv 1 f r)
  obtain ⟨c3, c4⟩ := two_and_levelDeriv (f r) (dirDeriv Complex.I f r)
  rw [(dirDeriv_height_level hu hr 1).1, (dirDeriv_height_level hu hr 1).2,
    (dirDeriv_height_level hu hr Complex.I).1, (dirDeriv_height_level hu hr Complex.I).2,
    c1, c2, c3, c4, q1, q2, a1, a2]
  simp only [stretch]
  constructor <;> ring

/-- The first order system differentiated once. -/
theorem secondOrder {v : ℂ} (hv : v ∈ chartDomain u z₀) (e : ℂ) :
    (4 * chartEta u z₀ v * dirDeriv e (chartEta u z₀) v * dirDeriv 1 (chartXi u z₀) v +
      (1 + 2 * chartEta u z₀ v ^ 2) * fderiv ℝ (dirDeriv 1 (chartXi u z₀)) v e =
        -fderiv ℝ (dirDeriv Complex.I (chartHeight u z₀)) v e *
          (chartEta u z₀ v + 2 * chartEta u z₀ v ^ 3 - 2 * chartEta u z₀ v * chartXi u z₀ v ^ 2) +
        -dirDeriv Complex.I (chartHeight u z₀) v *
          ((1 + 6 * chartEta u z₀ v ^ 2 - 2 * chartXi u z₀ v ^ 2) * dirDeriv e (chartEta u z₀) v -
          4 * chartEta u z₀ v * chartXi u z₀ v * dirDeriv e (chartXi u z₀) v) +
            fderiv ℝ (dirDeriv Complex.I (chartEta u z₀)) v e -
        fderiv ℝ (dirDeriv 1 (chartHeight u z₀)) v e * chartXi u z₀ v -
          dirDeriv 1 (chartHeight u z₀) v * dirDeriv e (chartXi u z₀) v +
        2 * (dirDeriv e (chartEta u z₀) v * chartXi u z₀ v + chartEta u z₀ v *
          dirDeriv e (chartXi u z₀) v) * dirDeriv 1 (chartEta u z₀) v +
        2 * chartEta u z₀ v * chartXi u z₀ v * fderiv ℝ (dirDeriv 1 (chartEta u z₀)) v e) ∧
    (4 * chartEta u z₀ v * dirDeriv e (chartEta u z₀) v * dirDeriv Complex.I (chartXi u z₀) v +
      (1 + 2 * chartEta u z₀ v ^ 2) * fderiv ℝ (dirDeriv Complex.I (chartXi u z₀)) v e =
        fderiv ℝ (dirDeriv 1 (chartHeight u z₀)) v e *
          (chartEta u z₀ v + 2 * chartEta u z₀ v ^ 3 - 2 * chartEta u z₀ v * chartXi u z₀ v ^ 2) +
        dirDeriv 1 (chartHeight u z₀) v *
          ((1 + 6 * chartEta u z₀ v ^ 2 - 2 * chartXi u z₀ v ^ 2) * dirDeriv e (chartEta u z₀) v -
          4 * chartEta u z₀ v * chartXi u z₀ v * dirDeriv e (chartXi u z₀) v) -
            fderiv ℝ (dirDeriv 1 (chartEta u z₀)) v e -
        fderiv ℝ (dirDeriv Complex.I (chartHeight u z₀)) v e * chartXi u z₀ v -
          dirDeriv Complex.I (chartHeight u z₀) v * dirDeriv e (chartXi u z₀) v +
        2 * (dirDeriv e (chartEta u z₀) v * chartXi u z₀ v + chartEta u z₀ v *
          dirDeriv e (chartXi u z₀) v) * dirDeriv Complex.I (chartEta u z₀) v +
        2 * chartEta u z₀ v * chartXi u z₀ v *
          fderiv ℝ (dirDeriv Complex.I (chartEta u z₀)) v e) := by
  have hO : chartDomain u z₀ ∈ 𝓝 v := (isOpen_chartDomain_of_isCurve hu z₀).mem_nhds hv
  obtain ⟨hH, hX⟩ := contDiffAt_height_level hu hv
  have hA : ContDiffAt ℝ ∞ (chartHeight u z₀) v := (hasFDerivAt_chart hu hv).1
  have d2 : ∀ {g : ℂ → ℝ}, ContDiffAt ℝ ∞ g v → ∀ e,
      HasFDerivAt (dirDeriv e g) (fderiv ℝ (dirDeriv e g) v) v := fun hg e =>
    ((contDiffAt_dirDeriv (m := 1) hg (by norm_cast)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hH1 := (hH.differentiableAt (by simp)).hasFDerivAt
  have hX1 := (hX.differentiableAt (by simp)).hasFDerivAt
  have hP1 := (hH1.fun_add ((hH1.pow 3).const_mul 2)).fun_sub
    ((hH1.const_mul 2).mul (hX1.pow 2))
  have hK1 := ((hH1.pow 2).const_mul 2).const_add 1
  have hHX := (hH1.mul hX1).const_mul 2
  have g₁ := (hK1.mul (d2 hX 1)).fun_sub (((((d2 hA Complex.I).neg.mul hP1).fun_add
    (d2 hH Complex.I)).fun_sub ((d2 hA 1).mul hX1)).fun_add (hHX.mul (d2 hH 1)))
  have g₂ := (hK1.mul (d2 hX Complex.I)).fun_sub (((((d2 hA 1).mul hP1).fun_sub
    (d2 hH 1)).fun_sub ((d2 hA Complex.I).mul hX1)).fun_add (hHX.mul (d2 hH Complex.I)))
  have z₁ := (g₁.congr_of_eventuallyEq (f₁ := fun _ : ℂ => (0 : ℝ))
    (mem_of_superset hO fun r hr => (firstOrder hu hr).1.symm)).unique (hasFDerivAt_const 0 v)
  have z₂ := (g₂.congr_of_eventuallyEq (f₁ := fun _ : ℂ => (0 : ℝ))
    (mem_of_superset hO fun r hr => (firstOrder hu hr).2.symm)).unique (hasFDerivAt_const 0 v)
  have k₁ := congrArg (fun L : ℂ →L[ℝ] ℝ => L e) z₁
  have k₂ := congrArg (fun L : ℂ →L[ℝ] ℝ => L e) z₂
  simp at k₁ k₂
  simp only [dirDeriv] at k₁ k₂ ⊢
  constructor
  · linear_combination k₁
  · linear_combination k₂

/-- The Laplacian inequality for the potential at a point of the chart. -/
theorem potential_inequality {v : ℂ} (hv : v ∈ chartDomain u z₀) :
    Identity.potential (chartEta u z₀ v) (chartXi u z₀ v) *
        (Identity.driftCoeff (chartEta u z₀ v) (chartXi u z₀ v)
          (-dirDeriv Complex.I (chartHeight u z₀) v) (dirDeriv 1 (chartHeight u z₀) v)
            (Identity.potentialDeriv (chartEta u z₀ v) (chartXi u z₀ v)
              (dirDeriv 1 (chartEta u z₀) v) (dirDeriv 1 (chartXi u z₀) v)) *
          Identity.potentialDeriv (chartEta u z₀ v) (chartXi u z₀ v) (dirDeriv 1 (chartEta u z₀) v)
            (dirDeriv 1 (chartXi u z₀) v) +
        Identity.driftCoeff (chartEta u z₀ v) (chartXi u z₀ v) (dirDeriv 1 (chartHeight u z₀) v)
          (- -dirDeriv Complex.I (chartHeight u z₀) v)
            (Identity.potentialDeriv (chartEta u z₀ v) (chartXi u z₀ v)
              (dirDeriv Complex.I (chartEta u z₀) v)
              (dirDeriv Complex.I (chartXi u z₀) v)) *
          Identity.potentialDeriv (chartEta u z₀ v) (chartXi u z₀ v)
            (dirDeriv Complex.I (chartEta u z₀) v)
            (dirDeriv Complex.I (chartXi u z₀) v)) ≤
      Identity.potential (chartEta u z₀ v) (chartXi u z₀ v) *
        (Identity.potentialDeriv₂ (chartEta u z₀ v) (chartXi u z₀ v) (dirDeriv 1 (chartEta u z₀) v)
          (dirDeriv 1 (chartXi u z₀) v)
            (fderiv ℝ (dirDeriv 1 (chartEta u z₀)) v 1) (fderiv ℝ (dirDeriv 1 (chartXi u z₀)) v 1) +
          Identity.potentialDeriv₂ (chartEta u z₀ v) (chartXi u z₀ v)
            (dirDeriv Complex.I (chartEta u z₀) v) (dirDeriv Complex.I (chartXi u z₀) v)
            (fderiv ℝ (dirDeriv Complex.I (chartEta u z₀)) v Complex.I)
            (fderiv ℝ (dirDeriv Complex.I (chartXi u z₀)) v Complex.I)) := by
  obtain ⟨ax, ay, s₁, s₂⟩ := chartEquations hu hv
  obtain ⟨hH, hX⟩ := contDiffAt_height_level hu hv
  have hA : ContDiffAt ℝ ∞ (chartHeight u z₀) v := (hasFDerivAt_chart hu hv).1
  have symm : ∀ {g : ℂ → ℝ}, ContDiffAt ℝ ∞ g v →
      fderiv ℝ (dirDeriv 1 g) v Complex.I = fderiv ℝ (dirDeriv Complex.I g) v 1 :=
    fun hg => dirDeriv_comm (hg.of_le (by norm_cast))
  obtain ⟨d₁x, d₂x⟩ := secondOrder hu hv 1
  obtain ⟨d₁y, d₂y⟩ := secondOrder hu hv Complex.I
  rw [symm hA, symm hH, symm hX] at d₁y
  rw [symm hA, symm hH] at d₂y
  have hlap := laplacian_chartHeight hu hv
  simp only [complexLaplacian] at hlap
  set f := chartPoint u z₀
  obtain ⟨c1, c2⟩ := two_and_levelDeriv (f v) (dirDeriv 1 f v)
  obtain ⟨c3, c4⟩ := two_and_levelDeriv (f v) (dirDeriv Complex.I f v)
  rw [← (dirDeriv_height_level hu hv 1).1] at c1
  rw [← (dirDeriv_height_level hu hv 1).2] at c2
  rw [← (dirDeriv_height_level hu hv Complex.I).1, s₁, s₂] at c3
  rw [← (dirDeriv_height_level hu hv Complex.I).2, s₁, s₂] at c4
  simp only [stretch] at c1 c3 hlap
  exact Identity.mul_le_mul_laplacian_potential
    (T1 := zetaRe (f v) * frameCoord₁ (f v) (dirDeriv 1 f v) +
      zetaIm (f v) * frameCoord₂ (f v) (dirDeriv 1 f v))
    (T2 := zetaRe (f v) * frameCoord₂ (f v) (dirDeriv 1 f v) -
      zetaIm (f v) * frameCoord₁ (f v) (dirDeriv 1 f v))
    (S := frameCoord₁ (f v) (dirDeriv 1 f v) ^ 2 + frameCoord₂ (f v) (dirDeriv 1 f v) ^ 2)
    (bx := -fderiv ℝ (dirDeriv Complex.I (chartHeight u z₀)) v 1)
    (by' := -fderiv ℝ (dirDeriv Complex.I (chartHeight u z₀)) v Complex.I)
    (cx := fderiv ℝ (dirDeriv 1 (chartHeight u z₀)) v 1)
      (cy := fderiv ℝ (dirDeriv Complex.I (chartHeight u z₀)) v 1)
    (hxy := fderiv ℝ (dirDeriv Complex.I (chartEta u z₀)) v 1)
      (xxy := fderiv ℝ (dirDeriv Complex.I (chartXi u z₀)) v 1)
    (level₃_sq_le (f v)) (by positivity)
    (by linear_combination (frameCoord₁ (f v) (dirDeriv 1 f v) ^ 2 +
      frameCoord₂ (f v) (dirDeriv 1 f v) ^ 2) * sq_zeta (f v))
    (by rw [c1, ay]; ring) (by rw [c3, ax]; ring) (by rw [c2, ay]; ring) (by rw [c4, ax]; ring)
    (by simp only [dirDeriv] at hlap ⊢; linarith) (by ring)
    (by linear_combination d₁y) (by linear_combination d₂x) (by linear_combination d₁x)
    (by linear_combination d₂y)

/-- The derivatives of the potential. -/
theorem hasFDerivAt_potential {r : ℂ} (hr : r ∈ chartDomain u z₀) :
    HasFDerivAt (fun w => potentialFun (chartPoint u z₀ w))
      ((2 + 3 * chartEta u z₀ r ^ 2 - chartXi u z₀ r ^ 2) • fderiv ℝ (chartEta u z₀) r +
        (-(2 * chartEta u z₀ r * chartXi u z₀ r)) • fderiv ℝ (chartXi u z₀) r) r := by
  obtain ⟨hH, hX⟩ := contDiffAt_height_level hu hr
  have h1 := (hH.differentiableAt (by simp)).hasFDerivAt
  have h2 := (hX.differentiableAt (by simp)).hasFDerivAt
  refine (h1.mul (((h1.pow 2).const_add 2).fun_sub (h2.pow 2))).congr_fderiv ?_
  ext y
  simp
  ring

/-- The first derivatives of the square of the potential. -/
theorem dirDeriv_potential_sq {r : ℂ} (hr : r ∈ chartDomain u z₀) (e : ℂ) :
    dirDeriv e (fun w => potentialFun (chartPoint u z₀ w) ^ 2) r =
      2 * potentialFun (chartPoint u z₀ r) *
        Identity.potentialDeriv (chartEta u z₀ r) (chartXi u z₀ r) (dirDeriv e (chartEta u z₀) r)
          (dirDeriv e (chartXi u z₀) r) := by
  show fderiv ℝ (fun w => potentialFun (chartPoint u z₀ w) ^ 2) r e = _
  rw [((hasFDerivAt_potential hu hr).pow 2).fderiv]
  simp [Identity.potentialDeriv, dirDeriv]
  ring

/-- The second derivatives of the square of the potential. -/
theorem dirDeriv_dirDeriv_potential_sq {v : ℂ} (hv : v ∈ chartDomain u z₀) (e : ℂ) :
    dirDeriv e (dirDeriv e fun w => potentialFun (chartPoint u z₀ w) ^ 2) v =
      2 * Identity.potentialDeriv (chartEta u z₀ v) (chartXi u z₀ v) (dirDeriv e (chartEta u z₀) v)
        (dirDeriv e (chartXi u z₀) v) ^ 2 +
        2 * potentialFun (chartPoint u z₀ v) *
          Identity.potentialDeriv₂ (chartEta u z₀ v) (chartXi u z₀ v)
          (dirDeriv e (chartEta u z₀) v) (dirDeriv e (chartXi u z₀) v)
            (fderiv ℝ (dirDeriv e (chartEta u z₀)) v e)
          (fderiv ℝ (dirDeriv e (chartXi u z₀)) v e) := by
  obtain ⟨hH, hX⟩ := contDiffAt_height_level hu hv
  have d2 : ∀ {g : ℂ → ℝ}, ContDiffAt ℝ ∞ g v →
      HasFDerivAt (dirDeriv e g) (fderiv ℝ (dirDeriv e g) v) v := fun hg =>
    ((contDiffAt_dirDeriv (m := 1) hg (by norm_cast)).differentiableAt
      (by norm_num)).hasFDerivAt
  have h1 := (hH.differentiableAt (by simp)).hasFDerivAt
  have h2 := (hX.differentiableAt (by simp)).hasFDerivAt
  have h := ((hasFDerivAt_potential hu hv).const_mul 2).mul
    ((((((h1.pow 2).const_mul 3).const_add 2).fun_sub (h2.pow 2)).mul (d2 hH)).fun_sub
      (((h1.const_mul 2).mul h2).mul (d2 hX)))
  have h' := h.congr_of_eventuallyEq
    (f₁ := dirDeriv e fun w => potentialFun (chartPoint u z₀ w) ^ 2)
    (mem_of_superset ((isOpen_chartDomain_of_isCurve hu z₀).mem_nhds hv)
      fun r hr => dirDeriv_potential_sq hu hr e)
  show fderiv ℝ (dirDeriv e fun w => potentialFun (chartPoint u z₀ w) ^ 2) v e = _
  rw [h'.fderiv]
  simp [Identity.potentialDeriv, Identity.potentialDeriv₂, dirDeriv]
  ring

/-- The drift in one direction is continuous. -/
theorem continuousAt_drift {w : ℂ} (hw : w ∈ chartDomain u z₀) {b c : ℂ → ℝ}
    (hb : ContinuousAt b w) (hc : ContinuousAt c w) (e : ℂ) :
    ContinuousAt (fun v => Identity.driftCoeff (chartEta u z₀ v) (chartXi u z₀ v) (b v) (c v)
      (Identity.potentialDeriv (chartEta u z₀ v) (chartXi u z₀ v) (dirDeriv e (chartEta u z₀) v)
        (dirDeriv e (chartXi u z₀) v))) w := by
  obtain ⟨hH, hX⟩ := contDiffAt_height_level hu hw
  have cH := hH.continuousAt
  have cX := hX.continuousAt
  have cH' := (contDiffAt_dirDeriv (e := e) (m := 0) hH (by norm_cast)).continuousAt
  have cX' := (contDiffAt_dirDeriv (e := e) (m := 0) hX (by norm_cast)).continuousAt
  have hle : chartXi u z₀ w ^ 2 ≤ 1 + chartEta u z₀ w ^ 2 := level₃_sq_le (chartPoint u z₀ w)
  have hD := (Identity.denom_pos hle).ne'
  have hQ := mul_ne_zero (Identity.total_pos hle).ne' hD
  have hK : (1 + 2 * chartEta u z₀ w ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [Identity.driftCoeff, Identity.potentialDeriv, Identity.coeffBU, Identity.coeffBV,
    Identity.coeffUU, Identity.rest, Identity.denom, Identity.slope, Identity.total] at hD hQ ⊢
  fun_prop (disch := assumption)

/-- **The square of the potential has a Laplacian bounded below by its differential.** -/
theorem isSubharmonicOn_potential_sq :
    IsSubharmonicOn (fun w => potentialFun (chartPoint u z₀ w) ^ 2) (chartDomain u z₀) := by
  refine ⟨((contDiff_potentialFun.comp_contDiffOn (contDiffOn_chartPoint hu)).pow 2).of_le
      (by norm_cast), fun w hw =>
    ⟨_, _, continuousAt_drift hu hw (continuousAt_dirDeriv_chartHeight hu hw Complex.I).neg
        (continuousAt_dirDeriv_chartHeight hu hw 1) 1,
      continuousAt_drift hu hw (continuousAt_dirDeriv_chartHeight hu hw 1)
        (continuousAt_dirDeriv_chartHeight hu hw Complex.I).neg.neg Complex.I, ?_⟩⟩
  filter_upwards [(isOpen_chartDomain_of_isCurve hu z₀).mem_nhds hw] with v hv
  simp only [complexLaplacian]
  rw [dirDeriv_potential_sq hu hv, dirDeriv_potential_sq hu hv,
    dirDeriv_dirDeriv_potential_sq hu hv, dirDeriv_dirDeriv_potential_sq hu hv]
  have key := potential_inequality hu hv
  simp only [Pi.neg_apply] at key ⊢
  have e : potentialFun (chartPoint u z₀ v) =
    Identity.potential (chartEta u z₀ v) (chartXi u z₀ v) := rfl
  rw [e]
  nlinarith [sq_nonneg (Identity.potentialDeriv (chartEta u z₀ v) (chartXi u z₀ v)
    (dirDeriv 1 (chartEta u z₀) v) (dirDeriv 1 (chartXi u z₀) v)),
    sq_nonneg (Identity.potentialDeriv (chartEta u z₀ v) (chartXi u z₀ v)
      (dirDeriv Complex.I (chartEta u z₀) v)
      (dirDeriv Complex.I (chartXi u z₀) v))]

/-- The height is subharmonic along the curve. -/
theorem isSubharmonicChartwise_height :
    IsSubharmonicChartwise (fun z => (u.map z).1) u.interior := fun z₀ =>
  ⟨(contDiffOn_chartHeight hu).of_le (by norm_cast), fun w hw =>
    ⟨fun _ => 0, fun _ => 0, continuousAt_const, continuousAt_const, by
      filter_upwards [(isOpen_chartDomain_of_isCurve hu z₀).mem_nhds hw] with v hv
      rw [zero_mul, zero_mul, add_zero]
      refine le_of_le_of_eq ?_ (laplacian_chartHeight hu hv).symm
      have := stretch_pos (chartPoint u z₀ v)
      positivity⟩⟩

/-- The square of the potential is subharmonic along the curve. -/
theorem isSubharmonicChartwise_potential_sq :
    IsSubharmonicChartwise (fun z => potentialFun (u.map z).2 ^ 2) u.interior := fun _ =>
  isSubharmonicOn_potential_sq hu

end EmbeddedContact.Hyperboloid

end
