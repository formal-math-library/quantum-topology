/-
Smooth paths of almost complex structures and their coefficients in charts.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# Smooth paths of almost complex structures in charts

A family `J_s` of endomorphisms of the tangent spaces is a smooth path of almost complex
structures exactly when every `J_s`, `0 ≤ s ≤ 1`, squares to `-1` and its coefficients in every
chart are smooth on `[0, 1]` times the chart.  For a diffeomorphism `Φ` that carries `J` to `J'`,
the coefficients of `J` are those of `J'` at the image point, conjugated by the derivative of
`Φ` read in the charts.

## Main results

* `FloerAnalysis.isAlmostComplexPath_iff_contDiffOn_coefficients`: the characterisation.
* `FloerAnalysis.coefficients_of_intertwines`: the coefficients under a diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A family with square `-1` on `[0, 1]` whose coefficients in every chart are smooth is a smooth
path of almost complex structures. -/
theorem isAlmostComplexPath_of_contDiffOn_coefficients
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J s x (J s x v) = -v)
    (h : ∀ x₀, ContDiffOn ℝ ∞ (coefficients J x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) :
    IsAlmostComplexPath 𝓘(ℝ, E) J := by
  refine ⟨hsq, ?_⟩
  have hfam := contMDiffOn_of_coefficients (P := ℝ) (U := univ) (J := fun _ => J) fun x₀ =>
    ((h x₀).comp contDiff_snd.contDiffOn fun a ha => ha.2)
  exact hfam.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id).contMDiffOn
    fun a ha => ⟨mem_univ _, ha⟩

/-- A smooth path of almost complex structures is a family with square `-1` whose coefficients in
every chart are smooth on `[0, 1]` times the chart. -/
theorem isAlmostComplexPath_iff_contDiffOn_coefficients [FiniteDimensional ℝ E]
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} :
    IsAlmostComplexPath 𝓘(ℝ, E) J ↔
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J s x (J s x v) = -v) ∧
        ∀ x₀, ContDiffOn ℝ ∞ (coefficients J x₀)
          (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) :=
  ⟨fun hJ => ⟨hJ.1, contDiffOn_coefficients hJ.2⟩,
    fun h => isAlmostComplexPath_of_contDiffOn_coefficients h.1 h.2⟩

variable {X' : Type*} [TopologicalSpace X'] [ChartedSpace E X'] [IsManifold 𝓘(ℝ, E) ∞ X']

/-- The map between the charts at `x₀` and `x₁` given by a map `Φ`. -/
noncomputable def chartMap (Φ : X → X') (x₀ : X) (x₁ : X') : E → E :=
  extChartAt 𝓘(ℝ, E) x₁ ∘ Φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm

/-- The coordinates, in the chart at `x₀`, of the points that `Φ` sends into the chart at `x₁`. -/
def chartMapDomain (Φ : X → X') (x₀ : X) (x₁ : X') : Set E :=
  (extChartAt 𝓘(ℝ, E) x₀).target ∩
    (Φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) ⁻¹' (chartAt E x₁).source

omit [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, E) ∞ X'] in
/-- The domain of a map between charts is open when the map is continuous. -/
theorem isOpen_chartMapDomain {Φ : X → X'} (hΦ : Continuous Φ) (x₀ : X) (x₁ : X') :
    IsOpen (chartMapDomain (E := E) Φ x₀ x₁) :=
  ((hΦ.comp_continuousOn (continuousOn_extChartAt_symm x₀)).isOpen_inter_preimage
    (isOpen_extChartAt_target x₀) (chartAt E x₁).open_source)

/-- A smooth map is smooth between charts. -/
theorem contDiffOn_chartMap {Φ : X → X'} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (x₀ : X)
    (x₁ : X') : ContDiffOn ℝ ∞ (chartMap (E := E) Φ x₀ x₁) (chartMapDomain (E := E) Φ x₀ x₁) :=
  contMDiffOn_iff_contDiffOn.1 <| contMDiffOn_extChartAt.comp
    (hΦ.comp_contMDiffOn ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left))
    fun _ hy => hy.2

/-- The derivative of a map between charts is the derivative of the map, carried by those of the
charts. -/
theorem fderiv_chartMap_apply {Φ : X → X'} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) {x₀ : X}
    {x₁ : X'} {y : E} (hy : y ∈ chartMapDomain (E := E) Φ x₀ x₁) (v : E) :
    fderiv ℝ (chartMap Φ x₀ x₁) y v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (Φ ((extChartAt 𝓘(ℝ, E) x₀).symm y))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ ((extChartAt 𝓘(ℝ, E) x₀).symm y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y v)) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold 𝓘(ℝ, E) 1 X' := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy.1)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ ((extChartAt 𝓘(ℝ, E) x₀).symm y) :=
    (hΦ _).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁)
      (Φ ((extChartAt 𝓘(ℝ, E) x₀).symm y)) := mdifferentiableAt_extChartAt hy.2
  rw [← mfderiv_eq_fderiv, chartMap, mfderiv_comp y h3 (h2.comp y h1), mfderiv_comp y h2 h1]
  rfl

/-- For a diffeomorphism `Φ` that carries `J` to `J'`, the derivative of `Φ` read in the charts
carries the coefficients of `J` to those of `J'` at the image point. -/
theorem coefficients_intertwine {Φ : X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X'}
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {J' : ℝ → ∀ x : X', TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (h : Intertwines Φ J J') {x₀ : X} {x₁ : X'} {y : E}
    (hy : y ∈ chartMapDomain (E := E) Φ x₀ x₁) (s : ℝ) (v : E) :
    fderiv ℝ (chartMap Φ x₀ x₁) y (coefficients J x₀ (s, y) v) =
      coefficients J' x₁ (s, chartMap Φ x₀ x₁ y) (fderiv ℝ (chartMap Φ x₀ x₁) y v) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold 𝓘(ℝ, E) 1 X' := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  rw [fderiv_chartMap_apply Φ.contMDiff hy, fderiv_chartMap_apply Φ.contMDiff hy]
  set x := (extChartAt 𝓘(ℝ, E) x₀).symm y with hx
  have hx₁ : Φ x ∈ (extChartAt 𝓘(ℝ, E) x₁).source := by
    rw [extChartAt_source]
    exact hy.2
  have e₁ : (extChartAt 𝓘(ℝ, E) x₁).symm (chartMap Φ x₀ x₁ y) = Φ x :=
    (extChartAt 𝓘(ℝ, E) x₁).left_inv hx₁
  have hA := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) hy.1
  have hB := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E)) hx₁
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hA hB
  set w : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y v with hw
  have hBA := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, E)) hy.1
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ, ← hx] at hBA
  have h₀ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y
      (coefficients J x₀ (s, y) v) = J s x w :=
    ContinuousLinearMap.ext_iff.1 hBA (J s x w)
  have h₁ : coefficients J' x₁ (s, chartMap Φ x₀ x₁ y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (Φ x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (Φ x)
        (J' s (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w)) := by
    have key : ∀ (a : X') (_ : a = Φ x),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) a (J' s a
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁).symm (chartMap Φ x₀ x₁ y)
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (Φ x)
                (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w)))) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (Φ x)
            (J' s (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w)) := by
      rintro a rfl
      exact congrArg (fun u => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (Φ x)
        (J' s (Φ x) u))
        (ContinuousLinearMap.ext_iff.1 hB (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w))
    exact key _ e₁
  rw [h₁, h₀, h]

/-- The coefficients of `J`, for a diffeomorphism `Φ` that carries `J` to `J'`, are those of `J'`
at the image point, conjugated by the derivative of `Φ` read in the charts. -/
theorem coefficients_of_intertwines {Φ : X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X'}
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {J' : ℝ → ∀ x : X', TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (h : Intertwines Φ J J') {x₀ : X} {x₁ : X'} {y : E}
    (hy : y ∈ chartMapDomain (E := E) Φ x₀ x₁) (s : ℝ) :
    coefficients J x₀ (s, y) = (fderiv ℝ (chartMap Φ.symm x₁ x₀) (chartMap Φ x₀ x₁ y)).comp
      ((coefficients J' x₁ (s, chartMap Φ x₀ x₁ y)).comp (fderiv ℝ (chartMap Φ x₀ x₁) y)) := by
  have hleft : Φ.symm ((extChartAt 𝓘(ℝ, E) x₁).symm (chartMap Φ x₀ x₁ y)) =
      (extChartAt 𝓘(ℝ, E) x₀).symm y := by
    rw [chartMap, Function.comp_apply, Function.comp_apply,
      (extChartAt 𝓘(ℝ, E) x₁).left_inv (by rw [extChartAt_source]; exact hy.2),
      Φ.symm_apply_apply]
  have hy' : chartMap Φ x₀ x₁ y ∈ chartMapDomain (E := E) Φ.symm x₁ x₀ := by
    refine ⟨(extChartAt 𝓘(ℝ, E) x₁).map_source (by rw [extChartAt_source]; exact hy.2), ?_⟩
    rw [mem_preimage, Function.comp_apply, hleft, ← extChartAt_source 𝓘(ℝ, E) x₀]
    exact (extChartAt 𝓘(ℝ, E) x₀).map_target hy.1
  have hid : (fderiv ℝ (chartMap Φ.symm x₁ x₀) (chartMap Φ x₀ x₁ y)).comp
      (fderiv ℝ (chartMap Φ x₀ x₁) y) = ContinuousLinearMap.id ℝ E := by
    have hcont : IsOpen (chartMapDomain (E := E) Φ x₀ x₁) :=
      isOpen_chartMapDomain Φ.continuous x₀ x₁
    have heq : chartMap Φ.symm x₁ x₀ ∘ chartMap Φ x₀ x₁ =ᶠ[𝓝 y] id := by
      filter_upwards [hcont.mem_nhds hy] with z hz
      simp only [chartMap, Function.comp_apply, id,
        (extChartAt 𝓘(ℝ, E) x₁).left_inv
          (by rw [extChartAt_source]; exact hz.2 :
            Φ ((extChartAt 𝓘(ℝ, E) x₀).symm z) ∈ (extChartAt 𝓘(ℝ, E) x₁).source),
        Φ.symm_apply_apply, (extChartAt 𝓘(ℝ, E) x₀).right_inv hz.1]
    have hd : DifferentiableAt ℝ (chartMap (E := E) Φ x₀ x₁) y :=
      ((contDiffOn_chartMap Φ.contMDiff x₀ x₁).contDiffAt (hcont.mem_nhds hy)).differentiableAt
        (by simp)
    have hd' : DifferentiableAt ℝ (chartMap (E := E) Φ.symm x₁ x₀) (chartMap Φ x₀ x₁ y) :=
      ((contDiffOn_chartMap Φ.symm.contMDiff x₁ x₀).contDiffAt
        ((isOpen_chartMapDomain Φ.symm.continuous x₁ x₀).mem_nhds hy')).differentiableAt
        (by simp)
    rw [← fderiv_comp y hd' hd, heq.fderiv_eq, fderiv_id]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, ← coefficients_intertwine h hy s v]
  exact (ContinuousLinearMap.ext_iff.1 hid _).symm

end FloerAnalysis
