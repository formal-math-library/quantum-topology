/-
Rings of discs in the coordinates of the angle from a cut and the radius.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentExistence
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Charted

/-!
# Rings in twisted polar coordinates

A ring of a disc inside the surface, cut along a curve from circle to circle, is read in the
coordinates of the angle from the cut and the radius.

## Main definitions

* `DefectTQFT.FRS.band r R`: the open interval of angles times the closed interval of radii.
* `DefectTQFT.FRS.annulusMap f W τ`: the twisted polar coordinates, followed by a map `f`.

## Main results

* `DefectTQFT.FRS.isDrawingMap_annulusMap`, `DefectTQFT.FRS.exists_angle_lift`.
-/

open Set Metric Filter Real
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane Disc polar dir upper)

/-- The angles in `(0, 2π)` and the radii in `[r, R]`. -/
def band (r R : ℝ) : Set Plane :=
  {z | z 0 ∈ Ioo 0 (2 * π) ∧ z 1 ∈ Icc r R}

theorem convex_band (r R : ℝ) : Convex ℝ (band r R) :=
  ((convex_Ioo _ _).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap).inter
    ((convex_Icc _ _).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap)

theorem nonempty_interior_band {r R : ℝ} (h : r < R) : (interior (band r R)).Nonempty := by
  refine ⟨!₂[π, (r + R) / 2], mem_interior_iff_mem_nhds.2 ?_⟩
  filter_upwards [(EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (show (EuclideanSpace.proj (0 : Fin 2)) (!₂[π, (r + R) / 2] : Plane) ∈
        Ioo 0 (2 * π) from by simp [pi_pos])),
    (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (show (EuclideanSpace.proj (1 : Fin 2)) (!₂[π, (r + R) / 2] : Plane) ∈
        Ioo r R from by constructor <;> simp <;> linarith))] with z h₀ h₁
  exact ⟨h₀, Ioo_subset_Icc_self h₁⟩

/-- Angles which never differ by a multiple of `2π` from the cut lift to one period. -/
theorem exists_angle_lift {f : ℝ → ℝ} {r R : ℝ} (hrR : r ≤ R) (hf : ContinuousOn f (Icc r R))
    (hne : ∀ ρ ∈ Icc r R, ∀ m : ℤ, f ρ ≠ m * (2 * π)) :
    ∃ m : ℤ, ∀ ρ ∈ Icc r R, f ρ + m * (2 * π) ∈ Ioo 0 (2 * π) := by
  have hpi : 0 < 2 * π := by positivity
  set q := ⌊f r / (2 * π)⌋ with hq
  have hlo : q * (2 * π) < f r := by
    refine lt_of_le_of_ne ?_ (hne r (left_mem_Icc.2 hrR) q).symm
    exact (le_div_iff₀ hpi).1 (Int.floor_le _)
  have hhi : f r < (q + 1 : ℤ) * (2 * π) := by
    push_cast
    exact (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one _)
  refine ⟨-q, fun ρ hρ => ?_⟩
  push_cast
  constructor
  · by_contra! hle
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hρ.1 (hf.mono (Icc_subset_Icc_right hρ.2))
      (show (q : ℝ) * (2 * π) ∈ Icc (f ρ) (f r) from ⟨by linarith, hlo.le⟩)
    exact hne u ⟨hu.1, hu.2.trans hρ.2⟩ q he
  · by_contra! hle
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc hρ.1 (hf.mono (Icc_subset_Icc_right hρ.2))
      (show ((q + 1 : ℤ) : ℝ) * (2 * π) ∈ Icc (f r) (f ρ) from ⟨hhi.le, by push_cast; linarith⟩)
    exact hne u ⟨hu.1, hu.2.trans hρ.2⟩ _ he

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The point at an angle from the cut and a radius, moved by `f`. -/
def annulusMap (f : X → X) (W : Disc X) (τ : ℝ → ℝ) (z : Plane) : X :=
  f (W.coord.symm (polar W.centre (z 1) (z 0 + τ (z 1))))

variable {W : Disc X} {τ : ℝ → ℝ} {r R : ℝ}

theorem polar_mem_disc (hin : W.radius < W.centre 0) (hr : 0 ≤ r) (hR : R ≤ W.radius)
    {ρ : ℝ} (hρ : ρ ∈ Icc r R) (φ : ℝ) :
    polar W.centre ρ φ ∈ closedBall W.centre W.radius ∩ upper := by
  have hd : dist (polar W.centre ρ φ) W.centre ≤ W.radius := by
    rw [Net.dist_polar, abs_of_nonneg (hr.trans hρ.1)]
    exact hρ.2.trans hR
  refine ⟨mem_closedBall.2 hd, ?_⟩
  have h1 : |polar W.centre ρ φ 0 - W.centre 0| ≤ dist (polar W.centre ρ φ) W.centre := by
    rw [← Real.dist_eq]
    exact PiLp.dist_apply_le (p := 2) _ _ 0
  show 0 ≤ polar W.centre ρ φ 0
  linarith [(abs_le.1 (h1.trans hd)).1]

/-- The coordinates of a point given in twisted polar coordinates. -/
theorem coord_symm_polar (hin : W.radius < W.centre 0) (hr : 0 ≤ r) (hR : R ≤ W.radius)
    {ρ : ℝ} (hρ : ρ ∈ Icc r R) (φ : ℝ) :
    W.coord (W.coord.symm (polar W.centre ρ φ)) = polar W.centre ρ φ :=
  W.coord.right_inv (W.subset_target (polar_mem_disc hin hr hR hρ φ))

/-- **Twisted polar coordinates are a drawing map.** -/
theorem isDrawingMap_annulusMap [IsManifold (𝓡∂ 2) ∞ X] {f : X → X}
    (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hfi : Function.Injective f)
    (hfd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x))
    (hin : W.radius < W.centre 0) (hr : 0 < r) (hrR : r < R) (hR : R ≤ W.radius)
    (hτ : ContDiffOn ℝ ∞ τ (Icc r R)) : IsDrawingMap (annulusMap f W τ) (band r R) := by
  set g : Plane → Plane := fun z => polar W.centre (z 1) (z 0 + τ (z 1)) with hg
  have hmaps : MapsTo g (band r R) (closedBall W.centre W.radius ∩ upper) :=
    fun z hz => polar_mem_disc hin hr.le hR hz.2 _
  have hτ' : ContDiffOn ℝ ∞ (fun z : Plane => τ (z 1)) (band r R) :=
    hτ.comp (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contDiffOn fun z hz => hz.2
  have hgs : ContDiffOn ℝ ∞ g (band r R) :=
    contDiffOn_const.add (((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contDiffOn).smul
      (Net.contDiff_dir.comp_contDiffOn
        ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contDiffOn.add hτ')))
  have hh : ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ (W.coord.symm ∘ g) (band r R) :=
    (contMDiffOn_extend_symm W.chart_mem).comp hgs.contMDiffOn fun z hz => by
      have h := W.subset_target (hmaps hz)
      rwa [W.chart.extend_target, ← (𝓡∂ 2).image_eq] at h
  refine ⟨convex_band r R, nonempty_interior_band hrR, hf.comp_contMDiffOn hh,
    fun z hz z' hz' e => ?_, fun z hz => ?_⟩
  · have e' := congrArg W.coord (hfi e)
    rw [coord_symm_polar hin hr.le hR hz.2, coord_symm_polar hin hr.le hR hz'.2] at e'
    have h1 : z 1 = z' 1 := by
      have := congrArg (dist · W.centre) e'
      simpa [Net.dist_polar, abs_of_pos (hr.trans_le hz.2.1),
        abs_of_pos (hr.trans_le hz'.2.1)] using this
    rw [h1] at e'
    obtain ⟨m, hm⟩ := Net.dir_eq_dir_iff.1
      (smul_right_injective Plane (hr.trans_le hz'.2.1).ne' (add_left_cancel e'))
    have hm0 : m = 0 := by
      have hpi : 0 < 2 * π := by positivity
      have h2 : -1 < (m : ℝ) := by nlinarith [hz.1.1, hz.1.2, hz'.1.1, hz'.1.2]
      have h3 : (m : ℝ) < 1 := by nlinarith [hz.1.1, hz.1.2, hz'.1.1, hz'.1.2]
      have : -1 < m ∧ m < 1 := ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
      omega
    subst hm0
    ext i
    fin_cases i
    · simp at hm ⊢
      linarith
    · simpa using h1
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, Plane) (band r R) z :=
      (uniqueDiffOn_convex (convex_band r R) (nonempty_interior_band hrR) z hz).uniqueMDiffWithinAt
    have hd1 := ((hh z hz).mdifferentiableWithinAt (by simp))
    have hd2 := (hf.mdifferentiableAt (x := (W.coord.symm ∘ g) z) (by simp)).hasMFDerivAt
      |>.comp_hasMFDerivWithinAt z hd1.hasMFDerivWithinAt
    rw [show annulusMap f W τ = f ∘ (W.coord.symm ∘ g) from rfl, hd2.mfderivWithin hu]
    refine (hfd _).comp ?_
    -- the coordinates undo the chart
    have hsrc : (W.coord.symm ∘ g) z ∈ W.chart.source :=
      W.coord_source ▸ W.coord.map_target (W.subset_target (hmaps hz))
    have hd3 := ((W.chart.contMDiffAt_extend W.chart_mem hsrc).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt z hd1.hasMFDerivWithinAt
    have hgd : HasFDerivWithinAt g (fderivWithin ℝ g (band r R) z) (band r R) z :=
      (hgs.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have heq := hu.eq hd3 (hgd.hasMFDerivWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun w hw => W.coord.right_inv (W.subset_target (hmaps hw)))
      (W.coord.right_inv (W.subset_target (hmaps hz))))
    have hker : ∀ w, fderivWithin ℝ g (band r R) z w = 0 → w = 0 := by
      intro w hw
      set p₀ : Plane →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
      set p₁ : Plane →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
      have hA : HasFDerivWithinAt (fun z => z 0 + τ (z 1))
          (p₀ + derivWithin τ (Icc r R) (z 1) • p₁) (band r R) z := by
        refine p₀.hasFDerivWithinAt.add ?_
        exact ((hτ.differentiableOn (by simp) _ hz.2).hasDerivWithinAt).comp_hasFDerivWithinAt z
          p₁.hasFDerivWithinAt fun w hw => hw.2
      have hB : HasFDerivWithinAt g (z 1 • (p₀ + derivWithin τ (Icc r R) (z 1) • p₁).smulRight
          (dir (z 0 + τ (z 1) + π / 2)) + p₁.smulRight (dir (z 0 + τ (z 1)))) (band r R) z := by
        have hdir : HasFDerivWithinAt (fun z => dir (z 0 + τ (z 1)))
            ((p₀ + derivWithin τ (Icc r R) (z 1) • p₁).smulRight
              (dir (z 0 + τ (z 1) + π / 2))) (band r R) z := by
          have hd := (Net.hasDerivAt_dir_comp (hasDerivAt_id (z 0 + τ (z 1)))).hasFDerivAt
            |>.comp_hasFDerivWithinAt z hA
          simp only [Function.comp_def, id] at hd
          refine hd.congr_fderiv ?_
          ext w i
          simp [add_mul, mul_assoc]
        exact (p₁.hasFDerivWithinAt.smul hdir).const_add W.centre
      rw [hB.fderivWithin (uniqueDiffOn_convex (convex_band r R) (nonempty_interior_band hrR) z hz)]
        at hw
      have h0 := congrArg (fun v : Plane => v 0) hw
      have h1 := congrArg (fun v : Plane => v 1) hw
      simp [p₀, p₁, cos_add_pi_div_two, sin_add_pi_div_two] at h0 h1
      set φ := z 0 + τ (z 1)
      have hb : w 1 = 0 := by
        linear_combination cos φ * h0 + sin φ * h1 - w 1 * sin_sq_add_cos_sq φ
      have ha : z 1 * w 0 = 0 := by
        linear_combination (-sin φ) * h0 + cos φ * h1 -
          (z 1 * w 0 + z 1 * derivWithin τ (Icc r R) (z 1) * w 1) * sin_sq_add_cos_sq φ -
          z 1 * derivWithin τ (Icc r R) (z 1) * hb
      have ha' : w 0 = 0 := (mul_eq_zero.1 ha).resolve_left (hr.trans_le hz.2.1).ne'
      ext i
      fin_cases i <;> simp [ha', hb]
    intro a b hab
    have h := congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) W.coord ((W.coord.symm ∘ g) z)) hab
    have hcomp := fun w => congrArg (fun L : Plane →L[ℝ] Plane => L w) heq
    have h' : fderivWithin ℝ g (band r R) z a = fderivWithin ℝ g (band r R) z b :=
      (hcomp a).symm.trans (h.trans (hcomp b))
    exact sub_eq_zero.1 (hker (show Plane from a - b)
      ((map_sub (fderivWithin ℝ g (band r R) z) (show Plane from a) b).trans (sub_eq_zero.2 h')))

end DefectTQFT.FRS

end
