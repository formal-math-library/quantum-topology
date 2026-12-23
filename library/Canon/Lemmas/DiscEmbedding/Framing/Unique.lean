import Canon.Lemmas.DiscEmbedding.Framing.Boundary
import Canon.TopManifold.FlatDisc
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Basic

/-!
# The framing of an immersed disc

Any two normal thickenings of a generically immersed disc induce the same framing on the boundary
curve: the change from one normal plane to the other extends over the disc. So a flat disc which
agrees with one normal thickening near the boundary curve has the framed boundary of the disc.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {f : Plane → M} {F F' : Plane × Plane → M}

/-- The differential of a thickening at a point of the core. -/
def coreDifferential (F : Plane × Plane → M) (x : Plane) : Plane × Plane →L[ℝ] FourSpace :=
  mfderivWithin 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) F (unitDisc ×ˢ univ) (x, 0)

/-- The map carrying the differential of one thickening to that of another. -/
def coreChange (F F' : Plane × Plane → M) (x : Plane) : Plane × Plane →L[ℝ] Plane × Plane :=
  (coreDifferential F x).inverse.comp (coreDifferential F' x)

/-- The normal part of the change of thickening. -/
def normalChange (F F' : Plane × Plane → M) (x : Plane) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ Plane Plane).comp
    ((coreChange F F' x).comp (ContinuousLinearMap.inr ℝ Plane Plane))

/-- Applying one differential to the change gives the other. -/
theorem coreDifferential_coreChange (hF : Manifold.IsNormalThickening f F) {x : Plane}
    (hx : x ∈ unitDisc)
    (z : Plane × Plane) :
    coreDifferential F x (coreChange F F' x z) = coreDifferential F' x z := by
  have hbij : Bijective (coreDifferential F x) :=
    bijective_of_isNormalThickening hF (p := (x, 0)) ⟨hx, mem_univ _⟩
  set e : (Plane × Plane) ≃L[ℝ] FourSpace :=
    (LinearEquiv.ofBijective (coreDifferential F x : Plane × Plane →ₗ[ℝ] FourSpace)
      hbij).toContinuousLinearEquiv
  have he : (e : Plane × Plane →L[ℝ] FourSpace) = coreDifferential F x :=
      ContinuousLinearMap.ext fun z => rfl
  rw [coreChange, ContinuousLinearMap.comp_apply, ← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply _

/-- In a chart the change carries one differential to the other. -/
theorem fderivWithin_chart_coreChange (hF : Manifold.IsNormalThickening f F)
    (hF' : Manifold.IsNormalThickening f F') {x : Plane} (hx : x ∈ unitDisc) {y : M}
    (hy : f x ∈ (extChartAt (𝓡∂ 4) y).source) (z : Plane × Plane) :
    fderivWithin ℝ (fun q => extChartAt (𝓡∂ 4) y (F' q)) (unitDisc ×ˢ univ) (x, 0) z =
      fderivWithin ℝ (fun q => extChartAt (𝓡∂ 4) y (F q)) (unitDisc ×ˢ univ) (x, 0)
        (coreChange F F' x z) := by
  have hm : (x, (0 : Plane)) ∈ unitDisc ×ˢ (univ : Set Plane) := ⟨hx, mem_univ _⟩
  rw [fderivWithin_extChartAt_eq (contMDiffOn_of_isNormalThickening hF') uniqueDiffOn_disc_prod hm
      (by rwa [hF'.apply_zero x hx]) z,
    fderivWithin_extChartAt_eq (contMDiffOn_of_isNormalThickening hF) uniqueDiffOn_disc_prod hm
      (by rwa [hF.apply_zero x hx])]
  rw [hF.apply_zero x hx, hF'.apply_zero x hx]
  exact congrArg _ (coreDifferential_coreChange hF hx z).symm

/-- The change of thickening fixes the tangent planes of the disc. -/
theorem coreChange_tangent (hF : Manifold.IsNormalThickening f F)
    (hF' : Manifold.IsNormalThickening f F') {x : Plane} (hx : x ∈ unitDisc) (a : Plane) :
    coreChange F F' x (a, 0) = (a, 0) := by
  have hm : (x, (0 : Plane)) ∈ unitDisc ×ˢ (univ : Set Plane) := ⟨hx, mem_univ _⟩
  have hy := mem_extChartAt_source (I := 𝓡∂ 4) (f x)
  have hyF : F (x, 0) ∈ (extChartAt (𝓡∂ 4) (f x)).source := by rwa [hF.apply_zero x hx]
  have hyF' : F' (x, 0) ∈ (extChartAt (𝓡∂ 4) (f x)).source := by rwa [hF'.apply_zero x hx]
  obtain ⟨h1, -⟩ := hasFDerivWithinAt_partial hx (((contDiffWithinAt_fderivWithin_extChartAt
    (contMDiffOn_of_isNormalThickening hF) uniqueDiffOn_disc_prod hm hyF).1.differentiableWithinAt
      (by simp)).hasFDerivWithinAt)
  obtain ⟨h1', -⟩ := hasFDerivWithinAt_partial hx (((contDiffWithinAt_fderivWithin_extChartAt
    (contMDiffOn_of_isNormalThickening hF') uniqueDiffOn_disc_prod hm hyF').1.differentiableWithinAt
      (by simp)).hasFDerivWithinAt)
  have hu : UniqueDiffWithinAt ℝ unitDisc x := uniqueDiffOn_convex (convex_closedBall 0 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩) x hx
  have h := hu.eq h1' (h1.congr (fun z hz => by simp only [hF'.apply_zero z hz, hF.apply_zero z hz])
    (by simp only [hF'.apply_zero x hx, hF.apply_zero x hx]))
  refine (bijective_fderivWithin_chart hF hm hyF).1 ?_
  rw [← fderivWithin_chart_coreChange hF hF' hx hy]
  exact congrArg (fun T : Plane →L[ℝ] FourSpace => T a) h

/-- The normal change is injective. -/
theorem injective_normalChange (hF : Manifold.IsNormalThickening f F)
    (hF' : Manifold.IsNormalThickening f F') {x : Plane} (hx : x ∈ unitDisc) :
    Injective (normalChange F F' x) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hinj : Injective (coreChange F F' x) := fun z w h =>
    (bijective_of_isNormalThickening hF' (p := (x, 0)) ⟨hx, mem_univ _⟩).1
      ((coreDifferential_coreChange hF hx z).symm.trans
        ((congrArg (coreDifferential F x) h).trans (coreDifferential_coreChange hF hx w)))
  set q := coreChange F F' x (0, u) with hq
  have h : q = coreChange F F' x (q.1, 0) := by
    rw [coreChange_tangent hF hF' hx]
    exact Prod.ext rfl hu
  exact congrArg Prod.snd (hinj h)

/-- The change of thickening depends continuously on the point of the disc. -/
theorem continuousOn_coreChange (hF : Manifold.IsNormalThickening f F)
    (hF' : Manifold.IsNormalThickening f F') : ContinuousOn (coreChange F F') unitDisc := by
  intro x₀ hx₀
  have hm : (x₀, (0 : Plane)) ∈ unitDisc ×ˢ (univ : Set Plane) := ⟨hx₀, mem_univ _⟩
  have hy := mem_extChartAt_source (I := 𝓡∂ 4) (f x₀)
  have hyF : F (x₀, 0) ∈ (extChartAt (𝓡∂ 4) (f x₀)).source := by rwa [hF.apply_zero x₀ hx₀]
  have hyF' : F' (x₀, 0) ∈ (extChartAt (𝓡∂ 4) (f x₀)).source := by rwa [hF'.apply_zero x₀ hx₀]
  obtain ⟨-, hd⟩ := contDiffWithinAt_fderivWithin_extChartAt
    (contMDiffOn_of_isNormalThickening hF) uniqueDiffOn_disc_prod hm hyF
  obtain ⟨-, hd'⟩ := contDiffWithinAt_fderivWithin_extChartAt
    (contMDiffOn_of_isNormalThickening hF') uniqueDiffOn_disc_prod hm hyF'
  set Λ := fun x : Plane => fderivWithin ℝ (fun q => extChartAt (𝓡∂ 4) (f x₀) (F q))
    (unitDisc ×ˢ univ) (x, (0 : Plane))
  set Λ' := fun x : Plane => fderivWithin ℝ (fun q => extChartAt (𝓡∂ 4) (f x₀) (F' q))
    (unitDisc ×ˢ univ) (x, (0 : Plane))
  have hι : ContinuousWithinAt (fun x : Plane => (x, (0 : Plane))) unitDisc x₀ :=
    (continuous_id.prodMk continuous_const).continuousWithinAt
  have hmaps : MapsTo (fun x : Plane => (x, (0 : Plane))) unitDisc (unitDisc ×ˢ univ) := fun z hz =>
      ⟨hz, mem_univ _⟩
  have hΛ : ContinuousWithinAt Λ unitDisc x₀ :=
    ContinuousWithinAt.comp (f := fun x : Plane => (x, (0 : Plane))) hd.continuousWithinAt hι hmaps
  have hΛ' : ContinuousWithinAt Λ' unitDisc x₀ :=
    ContinuousWithinAt.comp (f := fun x : Plane => (x, (0 : Plane))) hd'.continuousWithinAt hι hmaps
  set e : (Plane × Plane) ≃L[ℝ] FourSpace :=
      (LinearEquiv.ofBijective (Λ x₀ : Plane × Plane →ₗ[ℝ] FourSpace)
    (bijective_fderivWithin_chart hF hm hyF)).toContinuousLinearEquiv
  have he : Λ x₀ = e := ContinuousLinearMap.ext fun z => rfl
  have hinv : ContinuousWithinAt (fun x => (Λ x).inverse) unitDisc x₀ := by
    have h := (contDiffAt_map_inverse (n := ∞) e).continuousAt
    rw [← he] at h
    exact h.comp_continuousWithinAt hΛ
  refine (hinv.clm_comp hΛ').congr_of_eventuallyEq_of_mem ?_ hx₀
  filter_upwards [self_mem_nhdsWithin,
    hΛ.preimage_mem_nhdsWithin (he ▸ ContinuousLinearEquiv.nhds e),
    (hι.tendsto_nhdsWithin hmaps).eventually
      (((contMDiffOn_of_isNormalThickening hF).continuousOn _ hm).preimage_mem_nhdsWithin
        ((isOpen_extChartAt_source (f x₀)).mem_nhds hyF))] with x hx hxe hxs
  obtain ⟨e', he'⟩ := hxe
  have hxs' : f x ∈ (extChartAt (𝓡∂ 4) (f x₀)).source := hF.apply_zero x hx ▸ hxs
  refine ContinuousLinearMap.ext fun z => ?_
  show coreChange F F' x z = (Λ x).inverse (Λ' x z)
  rw [show Λ' x z = Λ x (coreChange F F' x z) from
    fderivWithin_chart_coreChange hF hF' hx hxs' z, ← he', ContinuousLinearMap.inverse_equiv]
  exact (e'.symm_apply_apply _).symm

/-- The normal change depends continuously on the point of the disc. -/
theorem continuousOn_normalChange (hF : Manifold.IsNormalThickening f F)
    (hF' : Manifold.IsNormalThickening f F') : ContinuousOn (normalChange F F') unitDisc :=
  continuousOn_const.clm_comp ((continuousOn_coreChange hF hF').clm_comp continuousOn_const)

/-- Near the boundary curve the second tube lifts through the first, with fibre coordinate close
to the normal change. -/
theorem eventually_exists_lift (hF : Manifold.IsNormalThickening f F)
    (hF' : Manifold.IsNormalThickening f F') (s₀ : unitCircle) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (s₀, (0 : Plane)), w.2 ≠ 0 → ∃ z : unitCircle × Plane, ‖z.2‖ < ε ∧
      boundaryTube F z = boundaryTube F' w ∧ ‖(z.1 : Plane) - w.1‖ < 1 ∧
        ‖z.2 - normalChange F F' w.1 w.2‖ < ‖normalChange F F' w.1 w.2‖ := by
  have hs : (s₀ : Plane) ∈ unitDisc := sphere_subset_closedBall s₀.2
  have hp : ((s₀ : Plane), (0 : Plane)) ∈ unitDisc ×ˢ (univ : Set Plane) := ⟨hs, mem_univ _⟩
  set y := f s₀ with hy
  have hyF : F ((s₀ : Plane), 0) ∈ (extChartAt (𝓡∂ 4) y).source := by
    rw [hF.apply_zero _ hs]; exact mem_extChartAt_source y
  have hyF' : F' ((s₀ : Plane), 0) ∈ (extChartAt (𝓡∂ 4) y).source := by
    rw [hF'.apply_zero _ hs]; exact mem_extChartAt_source y
  set Λ := fderivWithin ℝ (fun q => extChartAt (𝓡∂ 4) y (F q)) (unitDisc ×ˢ univ) ((s₀ : Plane), 0)
  set Λ' := fderivWithin ℝ (fun q => extChartAt (𝓡∂ 4) y (F' q)) (unitDisc ×ˢ univ)
      ((s₀ : Plane), 0)
  set e : (Plane × Plane) ≃L[ℝ] FourSpace :=
      (LinearEquiv.ofBijective (Λ : Plane × Plane →ₗ[ℝ] FourSpace)
    (bijective_fderivWithin_chart hF hp hyF)).toContinuousLinearEquiv
  set B := normalChange F F' s₀ with hB
  set b : Plane ≃L[ℝ] Plane := (LinearEquiv.ofInjectiveEndo (B : Plane →ₗ[ℝ] Plane)
    (injective_normalChange hF hF' hs)).toContinuousLinearEquiv
  set m := ‖(b.symm : Plane →L[ℝ] Plane)‖ + 1 with hm
  have hm0 : 0 < m := by positivity
  have hlow : ∀ v, ‖v‖ ≤ m * ‖B v‖ := fun v =>
    calc ‖v‖ = ‖(b.symm : Plane →L[ℝ] Plane) (B v)‖ := by rw [show B v = b v from rfl]; simp
      _ ≤ ‖(b.symm : Plane →L[ℝ] Plane)‖ * ‖B v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ m * ‖B v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  set C := ‖(e.symm : FourSpace →L[ℝ] Plane × Plane)‖ + 1 with hC
  set τ := ‖coreChange F F' s₀‖ + 1 with hτ
  set η := 1 / (8 * m * C * τ + 2 * C) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : C * η ≤ 1 / 2 := by
    rw [hη, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos (mul_pos hm0 (show 0 < C by positivity)) (show 0 < τ by positivity)]
  have hη2 : 2 * C * η * τ ≤ 1 / (4 * m) := by
    rw [hη, mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (mul_pos hm0 (show 0 < C by positivity)) (show 0 < τ by positivity),
      show 0 < C by positivity]
  obtain ⟨r, hr, hest⟩ := exists_norm_chart_sub_le hF hp hyF hη0
  obtain ⟨r', hr', hest'⟩ := exists_norm_chart_sub_le hF' hp hyF' hη0
  set ρ := min (min r r') (min ε (1 / 2))
  have hρ : 0 < ρ := lt_min (lt_min hr hr') (lt_min hε (by norm_num))
  -- lifts exist close by
  have hlift : ∀ᶠ w in 𝓝 (s₀, (0 : Plane)),
      boundaryTube F' w ∈ boundaryTube F '' ball (s₀, (0 : Plane)) ρ := by
    have h1 := image_boundaryTube_mem_nhdsWithin hF (s₀, 0) (ball_mem_nhds _ hρ)
    rw [boundaryTube_zero hF, ← boundaryTube_zero hF'] at h1
    exact (tendsto_nhdsWithin_iff.2 ⟨(continuous_boundaryTube hF').continuousAt,
      Eventually.of_forall (boundaryTube_mem_boundary hF')⟩).eventually h1
  have hBnear : ∀ᶠ w in 𝓝 (s₀, (0 : Plane)),
      ‖normalChange F F' w.1 - B‖ < 1 / (4 * m) := by
    have h : Continuous fun w : unitCircle × Plane => normalChange F F' w.1 :=
      (continuousOn_normalChange hF hF').comp_continuous
        (continuous_subtype_val.comp continuous_fst) fun w => sphere_subset_closedBall w.1.2
    filter_upwards [h.continuousAt.preimage_mem_nhds (ball_mem_nhds _
      (by positivity : 0 < 1 / (4 * m)))] with w hw
    rwa [mem_preimage, mem_ball, dist_eq_norm] at hw
  filter_upwards [hlift, hBnear, ball_mem_nhds _ hρ] with w hwl hwB hwρ hw0
  obtain ⟨z, hzρ, hzw⟩ := hwl
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hzρ hwρ
  have hd1 : ‖(z.1 : Plane) - w.1‖ < 1 := by
    have h1 : dist (z.1 : Plane) s₀ < 1 / 2 :=
      hzρ.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : dist (w.1 : Plane) s₀ < 1 / 2 :=
      hwρ.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (z.1 : Plane) w.1 s₀]
  have hz2 : ‖z.2‖ < ε := by
    rw [← dist_zero_right]
    exact hzρ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨z, hz2, hzw, hd1, ?_⟩
  set ζ : Plane × Plane := ((z.1 : Plane), z.2) with hζ
  set υ : Plane × Plane := ((w.1 : Plane), w.2) with hυ
  set o : Plane × Plane := ((w.1 : Plane), 0) with ho
  have hmem : ∀ (p : unitCircle × Plane) {R : ℝ}, ρ ≤ R → dist p.1 s₀ < ρ → dist p.2 0 < ρ →
      (((p.1 : Plane), p.2) : Plane × Plane) ∈ unitDisc ×ˢ univ ∩ ball ((s₀ : Plane), (0 : Plane)) R
        :=
    fun p R hR h1 h2 => ⟨⟨sphere_subset_closedBall p.1.2, mem_univ _⟩, by
      rw [mem_ball, Prod.dist_eq]; exact (max_lt h1 h2).trans_le hR⟩
  have hρr : ρ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hρr' : ρ ≤ r' := (min_le_left _ _).trans (min_le_right _ _)
  have e1 := (hest ζ (hmem z hρr hzρ.1 hzρ.2)).2 o
    (hmem (w.1, 0) hρr hwρ.1 (by simpa using hρ))
  have e2 := (hest' υ (hmem w hρr' hwρ.1 hwρ.2)).2 o
    (hmem (w.1, 0) hρr' hwρ.1 (by simpa using hρ))
  have hsame : F ζ = F' υ := hzw
  have ho' : F o = F' o := by
    rw [ho, hF.apply_zero _ (sphere_subset_closedBall w.1.2),
      hF'.apply_zero _ (sphere_subset_closedBall w.1.2)]
  rw [hsame, ho'] at e1
  have hΛ' : Λ' (υ - o) = Λ (coreChange F F' s₀ (υ - o)) :=
    fderivWithin_chart_coreChange hF hF' hs (mem_extChartAt_source y) _
  rw [hΛ'] at e2
  set d := ζ - o - coreChange F F' s₀ (υ - o) with hd
  have hΛd : ‖Λ d‖ ≤ η * (‖ζ - o‖ + ‖υ - o‖) := by
    have h := norm_sub_le_of_le e2 e1
    rw [sub_sub_sub_cancel_left, ← map_sub] at h
    rw [hd, mul_add]
    linarith
  have hυo : υ - o = (0, w.2) := by simp [hυ, ho]
  have hnυ : ‖υ - o‖ = ‖w.2‖ := by simp [hυo, Prod.norm_def]
  have hζo : ‖ζ - o‖ + ‖υ - o‖ ≤ ‖d‖ + τ * ‖w.2‖ := by
    have h1 : ‖ζ - o‖ ≤ ‖d‖ + ‖coreChange F F' s₀ (υ - o)‖ := by
      rw [hd]; exact norm_le_norm_sub_add _ _
    have h2 := (coreChange F F' s₀).le_opNorm (υ - o)
    rw [hnυ] at h2 ⊢
    rw [hτ, add_mul, one_mul]
    linarith
  have hdle : ‖d‖ ≤ C * η * (‖d‖ + τ * ‖w.2‖) := by
    calc ‖d‖ = ‖(e.symm : FourSpace →L[ℝ] Plane × Plane) (Λ d)‖ := by
          rw [show Λ d = e d from rfl]
          simp
      _ ≤ ‖(e.symm : FourSpace →L[ℝ] Plane × Plane)‖ * ‖Λ d‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * (η * (‖ζ - o‖ + ‖υ - o‖)) :=
        mul_le_mul (by linarith) hΛd (norm_nonneg _) (by positivity)
      _ ≤ C * (η * (‖d‖ + τ * ‖w.2‖)) := by gcongr
      _ = _ := by ring
  have hd2 : ‖d‖ ≤ 1 / (4 * m) * ‖w.2‖ :=
    calc ‖d‖ ≤ 2 * C * η * τ * ‖w.2‖ := by nlinarith [norm_nonneg d]
      _ ≤ _ := mul_le_mul_of_nonneg_right hη2 (norm_nonneg _)
  have hu : ‖z.2 - B w.2‖ ≤ ‖d‖ := by
    have : d.2 = z.2 - B w.2 := by
      rw [hd, hυo]
      simp [hζ, ho, hB, normalChange]
    rw [← this]
    exact norm_snd_le d
  have hdiff : ‖B w.2 - normalChange F F' w.1 w.2‖ ≤ 1 / (4 * m) * ‖w.2‖ := by
    rw [norm_sub_rev]
    exact (le_of_eq (by rw [sub_apply])).trans (((normalChange F F' w.1 - B).le_opNorm w.2).trans
      (mul_le_mul_of_nonneg_right hwB.le (norm_nonneg _)))
  have hw : 0 < ‖w.2‖ := norm_pos_iff.2 hw0
  calc ‖z.2 - normalChange F F' w.1 w.2‖
      ≤ ‖z.2 - B w.2‖ + ‖B w.2 - normalChange F F' w.1 w.2‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ 1 / (2 * m) * ‖w.2‖ := by
      rw [show 1 / (2 * m) = 1 / (4 * m) + 1 / (4 * m) by field_simp; norm_num]
      linarith [hu.trans hd2]
    _ < ‖normalChange F F' w.1 w.2‖ := by
      have h1 := hlow w.2
      have h2 : ‖B w.2‖ ≤ ‖normalChange F F' w.1 w.2‖ + 1 / (4 * m) * ‖w.2‖ := by
        linarith [norm_le_norm_add_norm_sub' (B w.2) (normalChange F F' w.1 w.2)]
      have h3 : 1 / m * ‖w.2‖ ≤ ‖B w.2‖ := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm0]; linarith
      have h4 : 1 / m * ‖w.2‖ = 4 * (1 / (4 * m) * ‖w.2‖) := by field_simp
      have h5 : 1 / (2 * m) * ‖w.2‖ = 2 * (1 / (4 * m) * ‖w.2‖) := by field_simp; norm_num
      have h6 : 0 < 1 / (4 * m) * ‖w.2‖ := by positivity
      linarith

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- The punctured ball is path connected. -/
theorem exists_path_punctured_ball {ε : ℝ} (hε : 0 < ε) {a b : Plane}
    (ha : a ∈ ball (0 : Plane) ε \ {0}) (hb : b ∈ ball (0 : Plane) ε \ {0}) :
    ∃ γ : unitInterval → Plane, Continuous γ ∧ γ 0 = a ∧ γ 1 = b ∧
      ∀ t, γ t ∈ ball (0 : Plane) ε \ {0} := by
  set β := OpenPartialHomeomorph.univBall (0 : Plane) ε
  have ht : β.target = ball 0 ε := OpenPartialHomeomorph.univBall_target _ hε
  have h0 : β 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hne : ∀ c ∈ ball (0 : Plane) ε \ {0}, β.symm c ∈ ({0} : Set Plane)ᶜ := fun c hc h => hc.2 (by
    rw [mem_singleton_iff] at h ⊢
    exact (β.right_inv (ht ▸ hc.1)).symm.trans ((congrArg β h).trans h0))
  have hpc := isPathConnected_compl_singleton_of_one_lt_rank
    (E := Plane) (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
  set p := (hpc.joinedIn _ (hne a ha) _ (hne b hb)).somePath
  have hp : ∀ t, p t ∈ ({0} : Set Plane)ᶜ :=
    (hpc.joinedIn _ (hne a ha) _ (hne b hb)).somePath_mem
  refine ⟨fun t => β (p t), OpenPartialHomeomorph.continuous_univBall _ _ |>.comp p.continuous,
    by simp [p.source, β.right_inv (ht ▸ ha.1)], by simp [p.target, β.right_inv (ht ▸ hb.1)],
    fun t => ⟨ht ▸ β.map_source (by simp [β]), fun h => hp t ?_⟩⟩
  rw [mem_singleton_iff] at h ⊢
  exact β.injOn (by simp [β]) (by simp [β]) (h.trans h0.symm)

/-- A lift of the second tube through the first, close to the normal change, is deformed to the
trivial pushoff in the complement of the core. -/
theorem exists_homotopy_to_pushoff {X : Type*} [TopologicalSpace X] {ε : ℝ} (hε : 0 < ε)
    (J : C(unitCircle × ↥(ball (0 : Plane) ε \ {0}), X)) {B : Plane → Plane →L[ℝ] Plane}
      (hB : ContinuousOn B unitDisc)
    {v : Plane} (hv : v ∈ ball (0 : Plane) ε \ {0})
    (hBv : ∀ x ∈ unitDisc, B x v ∈ ball (0 : Plane) ε \ {0}) {z : unitCircle → unitCircle × Plane}
      (hz : Continuous z)
    (hzb : ∀ s, (z s).2 ∈ ball (0 : Plane) ε) (hz1 : ∀ s, ‖((z s).1 : Plane) - s‖ < 1)
    (hz2 : ∀ s : unitCircle, ‖(z s).2 - B s v‖ < ‖B s v‖) :
    ∃ H : C(unitCircle × unitInterval, X), (∀ s, H (s, 0) = J (s, ⟨v, hv⟩)) ∧
      ∀ s hs, H (s, 1) = J ((z s).1, ⟨(z s).2, hs⟩) := by
  have hsn : ∀ s : unitCircle, ‖(s : Plane)‖ = 1 := fun s => mem_sphere_zero_iff_norm.1 s.2
  have hBS : Continuous fun s : unitCircle => B s v :=
    ((hB.comp_continuous continuous_subtype_val fun s => sphere_subset_closedBall s.2).clm_apply
      continuous_const)
  have hzne : ∀ s, (z s).2 ≠ 0 := fun s h => by
    have := hz2 s
    rw [h, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  let m0 : C(unitCircle, unitCircle × ↥(ball (0 : Plane) ε \ {0})) :=
    ⟨fun s => ((z s).1, ⟨(z s).2, hzb s, hzne s⟩),
      hz.fst.prodMk (hz.snd.subtype_mk _)⟩
  let m1 : C(unitCircle, unitCircle × ↥(ball (0 : Plane) ε \ {0})) :=
    ⟨fun s => (s, ⟨(z s).2, hzb s, hzne s⟩), continuous_id.prodMk (hz.snd.subtype_mk _)⟩
  let m2 : C(unitCircle, unitCircle × ↥(ball (0 : Plane) ε \ {0})) :=
    ⟨fun s => (s, ⟨B s v, hBv _ (sphere_subset_closedBall s.2)⟩),
      continuous_id.prodMk (hBS.subtype_mk _)⟩
  let m3 : C(unitCircle, unitCircle × ↥(ball (0 : Plane) ε \ {0})) :=
    ⟨fun s => (s, ⟨B 0 v, hBv 0 (mem_closedBall_self zero_le_one)⟩),
      continuous_id.prodMk continuous_const⟩
  let m4 : C(unitCircle, unitCircle × ↥(ball (0 : Plane) ε \ {0})) :=
    ⟨fun s => (s, ⟨v, hv⟩), continuous_id.prodMk continuous_const⟩
  -- slide along the circle
  have h01 : m0.Homotopic m1 := by
    set q : unitInterval × unitCircle → Plane := fun p =>
      (1 - (p.1 : ℝ)) • ((z p.2).1 : Plane) + (p.1 : ℝ) • (p.2 : Plane) with hq
    have hqne : ∀ p, q p ≠ 0 := fun p h => by
      have h1 : ‖q p - p.2‖ < 1 := by
        rw [show q p - p.2 = (1 - (p.1 : ℝ)) • (((z p.2).1 : Plane) - p.2) by
            simp only [hq]; module,
          norm_smul, Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by linarith [p.1.2.1]))
          (hz1 p.2)
      rw [h, zero_sub, norm_neg, hsn] at h1
      exact lt_irrefl _ h1
    have hqc : Continuous q := by fun_prop
    have hqS : ∀ p, ‖q p‖⁻¹ • q p ∈ unitCircle := fun p =>
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hqne p))
    refine ⟨{ toFun := fun p => (⟨‖q p‖⁻¹ • q p, hqS p⟩, ⟨(z p.2).2, hzb _, hzne _⟩)
              continuous_toFun := ?_
              map_zero_left := fun s => ?_
              map_one_left := fun s => ?_ }⟩
    · exact (((hqc.norm.inv₀ fun p => norm_ne_zero_iff.2 (hqne p)).smul hqc).subtype_mk _).prodMk
        ((hz.snd.comp continuous_snd).subtype_mk _)
    · refine Prod.ext (Subtype.ext ?_) rfl
      simp [m0, hq, hsn]
    · refine Prod.ext (Subtype.ext ?_) rfl
      simp [m1, hq, hsn]
  -- along segments in the fibres
  have h12 : m1.Homotopic m2 := by
    set q : unitInterval × unitCircle → Plane := fun p =>
      (1 - (p.1 : ℝ)) • (z p.2).2 + (p.1 : ℝ) • B p.2 v with hq
    have hqm : ∀ p, q p ∈ ball (0 : Plane) ε \ {0} := fun p => by
      refine ⟨convex_ball 0 ε (hzb p.2) (hBv _ (sphere_subset_closedBall p.2.2)).1
        (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 _), fun h => ?_⟩
      have h1 : ‖q p - B p.2 v‖ ≤ ‖(z p.2).2 - B p.2 v‖ := by
        rw [show q p - B p.2 v = (1 - (p.1 : ℝ)) • ((z p.2).2 - B p.2 v) by simp only [hq]; module,
          norm_smul, Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [p.1.2.1])
      rw [mem_singleton_iff] at h
      rw [h, zero_sub, norm_neg] at h1
      exact (h1.trans_lt (hz2 p.2)).false
    have hqc : Continuous q :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hz.snd.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul (hBS.comp continuous_snd))
    exact ⟨{ toFun := fun p => (p.2, ⟨q p, hqm p⟩)
             continuous_toFun := continuous_snd.prodMk (hqc.subtype_mk _)
             map_zero_left := fun s => by simp [m1, hq]
             map_one_left := fun s => by simp [m2, hq] }⟩
  -- through the disc
  have h23 : m2.Homotopic m3 := by
    have hmem : ∀ p : unitInterval × unitCircle, (1 - (p.1 : ℝ)) • (p.2 : Plane) ∈ unitDisc :=
      fun p => by
      rw [mem_closedBall_zero_iff, norm_smul, hsn, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)]
      linarith [p.1.2.1]
    have hc : Continuous fun p : unitInterval × unitCircle =>
      B ((1 - (p.1 : ℝ)) • (p.2 : Plane)) v :=
      (hB.comp_continuous (by fun_prop) hmem).clm_apply continuous_const
    exact ⟨{ toFun := fun p => (p.2, ⟨B ((1 - (p.1 : ℝ)) • (p.2 : Plane)) v, hBv _ (hmem p)⟩)
             continuous_toFun := continuous_snd.prodMk (hc.subtype_mk _)
             map_zero_left := fun s => by simp [m2]
             map_one_left := fun s => by simp [m3] }⟩
  have h34 : m3.Homotopic m4 := by
    obtain ⟨γ, hγ, hγ0, hγ1, hγm⟩ :=
      exists_path_punctured_ball hε (hBv 0 (mem_closedBall_self zero_le_one)) hv
    exact ⟨{ toFun := fun p => (p.2, ⟨γ p.1, hγm _⟩)
             continuous_toFun := continuous_snd.prodMk ((hγ.comp continuous_fst).subtype_mk _)
             map_zero_left := fun s => by simp [m3, hγ0]
             map_one_left := fun s => by simp [m4, hγ1] }⟩
  obtain ⟨K⟩ := (((h01.trans h12).trans h23).trans h34).symm
  refine ⟨⟨fun p => J (K (p.2, p.1)), by fun_prop⟩, fun s => ?_, fun s hs => ?_⟩
  · exact congrArg J (K.apply_zero s)
  · exact congrArg J (K.apply_one s)

variable [T2Space M]

/-- A lift through a boundary tube into a compact tube on which it is injective is continuous. -/
theorem continuous_of_boundaryTube_comp (hF : Manifold.IsNormalThickening f F) {ε : ℝ}
    (hinj : InjOn (boundaryTube F) (univ ×ˢ closedBall (0 : Plane) ε)) {Y : Type*}
    [TopologicalSpace Y] {z : Y → unitCircle × Plane} (hz : ∀ y, (z y).2 ∈ closedBall (0 : Plane) ε)
    (hc : Continuous fun y => boundaryTube F (z y)) : Continuous z := by
  have : CompactSpace ↥((univ : Set unitCircle) ×ˢ closedBall (0 : Plane) ε) :=
    isCompact_iff_compactSpace.1 (isCompact_univ.prod (isCompact_closedBall _ _))
  have hcl : Topology.IsClosedEmbedding
      (fun p : ↥((univ : Set unitCircle) ×ˢ closedBall (0 : Plane) ε) => boundaryTube F p.1) :=
    ((continuous_boundaryTube hF).comp continuous_subtype_val).isClosedEmbedding
      fun p q h => Subtype.ext (hinj p.2 q.2 h)
  exact continuous_subtype_val.comp
    (hcl.isInducing.continuous_iff (f := fun y =>
      (⟨z y, mem_univ _, hz y⟩ : ↥((univ : Set unitCircle) ×ˢ closedBall (0 : Plane) ε))) |>.2 hc)

omit [T2Space M] in
/-- A punctured tube on which the boundary tube is injective maps into the boundary off the core. -/
theorem boundaryTube_mem_diff (hF : Manifold.IsNormalThickening f F) {ε ε₁ : ℝ}
    (hinj : InjOn (boundaryTube F) (univ ×ˢ closedBall (0 : Plane) ε₁)) (hε : ε ≤ ε₁) {U : Set M}
    (hU : ∀ q : unitCircle × Plane, ‖q.2‖ < ε → boundaryTube F q ∈ U)
    (p : unitCircle × ↥(ball (0 : Plane) ε \ {0})) :
    boundaryTube F (p.1, p.2) ∈ (U ∩ (𝓡∂ 4).boundary M) \ range fun s : unitCircle => F (s, 0) := by
  have hp : ‖(p.2 : Plane)‖ < ε := mem_ball_zero_iff.1 p.2.2.1
  refine ⟨⟨hU (p.1, p.2) hp, boundaryTube_mem_boundary hF _⟩, ?_⟩
  rintro ⟨s, hs⟩
  have hm₀ : ((s, 0) : unitCircle × Plane) ∈ (univ : Set unitCircle) ×ˢ closedBall (0 : Plane) ε₁ :=
    ⟨mem_univ _, mem_closedBall_self ((norm_nonneg _).trans (hp.le.trans hε))⟩
  have hm₁ : ((p.1, (p.2 : Plane)) : unitCircle × Plane) ∈ (univ : Set unitCircle) ×ˢ closedBall
      (0 : Plane) ε₁ :=
    ⟨mem_univ _, mem_closedBall_zero_iff.2 (hp.le.trans hε)⟩
  exact p.2.2.2 (congrArg Prod.snd (hinj hm₀ hm₁ hs)).symm

/-- **Two normal thickenings of an immersed disc induce the same framing.** -/
theorem induceSameFramingIn_of_isNormalThickening (hf : InjOn f unitCircle)
    (hF : Manifold.IsNormalThickening f F) (hF' : Manifold.IsNormalThickening f F') :
    TopManifold.InduceSameFramingIn ((𝓡∂ 4).boundary M)
      (fun (s : unitCircle) v => F (s, v)) (fun (s : unitCircle) v => F' (s, v)) := by
  unfold TopManifold.InduceSameFramingIn
  refine ⟨fun s => ?_, fun U hU hcore => ?_⟩
  · show F ((s : Plane), 0) = F' ((s : Plane), 0)
    rw [hF.apply_zero _ (sphere_subset_closedBall s.2),
      hF'.apply_zero _ (sphere_subset_closedBall s.2)]
  obtain ⟨ε₁, hε₁, hinj⟩ := exists_injOn_boundaryTube hf hF
  obtain ⟨ε₁', hε₁', hinj'⟩ := exists_injOn_boundaryTube hf hF'
  obtain ⟨V, W, -, hW, hV, hW0, hVW⟩ := generalized_tube_lemma (isCompact_univ (X := unitCircle))
    (isCompact_singleton (x := (0 : Plane))) (hU.preimage (continuous_boundaryTube hF))
    (fun p hp => hcore ⟨p.1, by rw [show p = (p.1, (0 : Plane)) from Prod.ext rfl hp.2]; rfl⟩)
  obtain ⟨ε₂, hε₂, hεW⟩ := nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds (hW0 rfl))
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨β, hβ⟩ := (isCompact_closedBall (0 : Plane) 1).exists_bound_of_continuousOn
    (continuousOn_normalChange hF hF')
  have hlift : ∀ᶠ v in 𝓝 (0 : Plane), ∀ s ∈ (univ : Set unitCircle), v ≠ 0 → ∃ z :
      unitCircle × Plane, ‖z.2‖ < ε ∧
      boundaryTube F z = boundaryTube F' (s, v) ∧ ‖(z.1 : Plane) - s‖ < 1 ∧
        ‖z.2 - normalChange F F' s v‖ < ‖normalChange F F' s v‖ :=
    isCompact_univ.eventually_forall_of_forall_eventually fun s _ =>
      (continuous_swap.tendsto ((0 : Plane), s)).eventually (eventually_exists_lift hF hF' s hε)
  filter_upwards [nhdsWithin_le_nhds hlift, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds (0 : Plane) (lt_min hε hε₁')),
    nhdsWithin_le_nhds (ball_mem_nhds (0 : Plane) (by positivity : 0 < ε / (|β| + 1)))]
    with v hv hv0 hvb hvβ
  rw [mem_compl_iff, mem_singleton_iff] at hv0
  rw [mem_ball_zero_iff] at hvb hvβ
  choose z hzε hzeq hz1 hz2 using fun s : unitCircle => hv s (mem_univ _) hv0
  have hzc : Continuous z := by
    refine continuous_of_boundaryTube_comp hF (hinj.mono
      (prod_mono subset_rfl (closedBall_subset_closedBall (min_le_left _ _))))
      (fun s => mem_closedBall_zero_iff.2 (hzε s).le) ?_
    simp only [hzeq]
    exact (continuous_boundaryTube hF').comp (continuous_id.prodMk continuous_const)
  have hBv : ∀ x ∈ unitDisc, normalChange F F' x v ∈ ball (0 : Plane) ε \ {0} := fun x hx => by
    refine ⟨?_, fun h => hv0 (injective_normalChange hF hF' hx (h.trans (map_zero _).symm))⟩
    rw [mem_ball_zero_iff]
    rw [lt_div_iff₀ (by positivity)] at hvβ
    calc ‖normalChange F F' x v‖ ≤ ‖normalChange F F' x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (|β| + 1) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (((hβ x hx).trans (le_abs_self β)).trans (by linarith))
          (norm_nonneg _)
      _ < ε := by linarith
  have hJmem : ∀ p : unitCircle × ↥(ball (0 : Plane) ε \ {0}), boundaryTube F (p.1, p.2) ∈
      (U ∩ (𝓡∂ 4).boundary M) \ range fun s : unitCircle => F (s, 0) := fun p =>
    boundaryTube_mem_diff hF hinj (min_le_left _ _) (fun q hq => hVW
      ⟨hV (mem_univ _), hεW (mem_closedBall_zero_iff.2 (hq.le.trans (min_le_right _ _)))⟩) p
  obtain ⟨H, hH0, hH1⟩ := exists_homotopy_to_pushoff hε
    ⟨fun p => (⟨boundaryTube F (p.1, p.2), hJmem p⟩ :
        ↥((U ∩ (𝓡∂ 4).boundary M) \ range fun s : unitCircle => F (s, 0))),
      ((continuous_boundaryTube hF).comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    (continuousOn_normalChange hF hF') (v := v)
    ⟨mem_ball_zero_iff.2 (hvb.trans_le (min_le_left _ _)), hv0⟩ hBv hzc
    (fun s => mem_ball_zero_iff.2 (hzε s)) hz1 hz2
  refine ⟨⟨fun p => (H p : M), continuous_subtype_val.comp H.continuous⟩, fun s => ⟨?_, ?_⟩,
    fun p => (H p).2⟩
  · exact congrArg Subtype.val (hH0 s)
  · have hne : (z s).2 ∈ ball (0 : Plane) ε \ {0} := ⟨mem_ball_zero_iff.2 (hzε s), fun h => by
      have h' := hz2 s
      rw [mem_singleton_iff.1 h, zero_sub, norm_neg] at h'
      exact h'.false⟩
    exact (congrArg Subtype.val (hH1 s hne)).trans (hzeq s)

/-- A flat disc which near the boundary curve is a normal thickening of an immersed disc with the
fibres rescaled radially has the framed boundary of the immersed disc. -/
theorem hasFramedBoundaryOf_of_eq_rescaled (hf : InjOn f unitCircle)
    (hF : Manifold.IsNormalThickening f F) {e : ↥unitDisc × Plane → M} {c : Plane → ℝ}
      (hc : ∀ v, 0 < c v)
    (hc0 : Tendsto (fun v => c v • v) (𝓝 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε)
    (he : ∀ (s : unitCircle) (v : Plane), ‖v‖ < ε →
      e (⟨s, sphere_subset_closedBall s.2⟩, v) = F (s, c v • v)) :
    TopManifold.HasFramedBoundaryOf e f := by
  have he0 : ∀ s : unitCircle, e (⟨s, sphere_subset_closedBall s.2⟩, 0) = f s := fun s => by
    rw [he s 0 (by simpa using hε), smul_zero, hF.apply_zero _ (sphere_subset_closedBall s.2)]
  refine ⟨he0, ⟨F, hF⟩, fun F' hF' => ⟨fun s => ?_, fun U hU hcore => ?_⟩⟩
  · show F' ((s : Plane), 0) = e (⟨s, sphere_subset_closedBall s.2⟩, 0)
    rw [he0]
    exact hF'.apply_zero _ (sphere_subset_closedBall s.2)
  obtain ⟨ε₁, hε₁, hinj⟩ := exists_injOn_boundaryTube hf hF
  obtain ⟨V, W, -, hW, hV, hW0, hVW⟩ := generalized_tube_lemma (isCompact_univ (X := unitCircle))
    (isCompact_singleton (x := (0 : Plane))) (hU.preimage (continuous_boundaryTube hF))
    (fun p hp => hcore ⟨p.1, by
      obtain ⟨s, u⟩ := p
      obtain rfl : u = 0 := hp.2
      exact (hF'.apply_zero _ (sphere_subset_closedBall s.2)).trans (boundaryTube_zero hF s).symm⟩)
  obtain ⟨ε₂, hε₂, hεW⟩ := nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds (hW0 rfl))
  filter_upwards [(induceSameFramingIn_of_isNormalThickening hf hF' hF).2 U hU hcore,
    self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds (0 : Plane) (lt_min hε (lt_min hε₁ hε₂))),
    nhdsWithin_le_nhds (hc0.eventually (ball_mem_nhds (0 : Plane) (lt_min hε₁ hε₂)))]
    with v hv hv0 hvε hcv
  rw [mem_compl_iff, mem_singleton_iff] at hv0
  rw [mem_ball_zero_iff, lt_min_iff] at hvε
  rw [dist_zero_right] at hcv
  obtain ⟨H, hH, hHmem⟩ := hv
  -- slide radially inside the tube
  set q : unitInterval → Plane := fun t => ((1 - (t : ℝ)) + (t : ℝ) * c v) • v with hq
  have hqc : Continuous q := by fun_prop
  have hqn : ∀ t, q t ≠ 0 := fun t => smul_ne_zero
    (by rcases t.2.1.eq_or_lt with h | h
        · rw [← h]; norm_num
        · nlinarith [mul_pos h (hc v), t.2.2]) hv0
  have hqb : ∀ t, ‖q t‖ < min ε₁ ε₂ := fun t => by
    have h : q t ∈ segment ℝ v (c v • v) :=
      ⟨1 - (t : ℝ), t, sub_nonneg.2 t.2.2, t.2.1, sub_add_cancel 1 _, by simp only [hq]; module⟩
    exact mem_ball_zero_iff.1 ((convex_ball (0 : Plane) (min ε₁ ε₂)).segment_subset
      (mem_ball_zero_iff.2 hvε.2) (mem_ball_zero_iff.2 hcv) h)
  have hmem : ∀ (s : unitCircle) (t : unitInterval), boundaryTube F (s, q t) ∈
      (U ∩ (𝓡∂ 4).boundary M) \ range fun s : unitCircle => F' (s, 0) := fun s t => by
    have h := boundaryTube_mem_diff hF hinj (min_le_left _ ε₂) (U := U) (fun r hr => hVW
      ⟨hV (mem_univ _), hεW (mem_closedBall_zero_iff.2 (hr.le.trans (min_le_right _ _)))⟩)
      (s, ⟨q t, mem_ball_zero_iff.2 (hqb t), hqn t⟩)
    rwa [show (fun r : unitCircle => F' (r, 0)) = fun r : unitCircle => F (r, 0) from funext fun r
      =>
      (hF'.apply_zero _ (sphere_subset_closedBall r.2)).trans
        (hF.apply_zero _ (sphere_subset_closedBall r.2)).symm]
  let X : Set M := (U ∩ (𝓡∂ 4).boundary M) \ range fun s : unitCircle => F' (s, 0)
  let a : C(unitCircle, X) := ⟨fun s => ⟨H (s, 0), hHmem _⟩, by fun_prop⟩
  let b : C(unitCircle, X) := ⟨fun s => ⟨H (s, 1), hHmem _⟩, by fun_prop⟩
  let d : C(unitCircle, X) := ⟨fun s => ⟨boundaryTube F (s, q 1), hmem s 1⟩,
    ((continuous_boundaryTube hF).comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have hab : a.Homotopic b :=
    ⟨{ toFun := fun p => ⟨H (p.2, p.1), hHmem _⟩
       map_zero_left := fun s => rfl
       map_one_left := fun s => rfl }⟩
  have hbd : b.Homotopic d :=
    ⟨{ toFun := fun p => ⟨boundaryTube F (p.2, q p.1), hmem _ _⟩
       continuous_toFun := ((continuous_boundaryTube hF).comp
         (continuous_snd.prodMk (hqc.comp continuous_fst))).subtype_mk _
       map_zero_left := fun s => Subtype.ext (by
         show boundaryTube F (s, q 0) = H (s, 1)
         rw [(hH s).2]
         simp [hq, boundaryTube])
       map_one_left := fun s => rfl }⟩
  obtain ⟨K⟩ := hab.trans hbd
  refine ⟨⟨fun p => (K (p.2, p.1) : M), by fun_prop⟩, fun s => ⟨?_, ?_⟩, fun p => (K (p.2, p.1)).2⟩
  · exact (congrArg Subtype.val (K.apply_zero s)).trans (hH s).1
  · refine (congrArg Subtype.val (K.apply_one s)).trans ?_
    show F ((s : Plane), q 1) = _
    rw [he s v hvε.1]
    simp [hq]

/-- A flat disc which agrees with a normal thickening of an immersed disc near the boundary curve
has the framed boundary of the immersed disc. -/
theorem hasFramedBoundaryOf_of_eq_thickening (hf : InjOn f unitCircle)
    (hF : Manifold.IsNormalThickening f F) {e : ↥unitDisc × Plane → M} {ε : ℝ} (hε : 0 < ε)
    (he : ∀ (s : unitCircle) (v : Plane), ‖v‖ < ε → e (⟨s, sphere_subset_closedBall s.2⟩, v) = F
      (s, v)) :
    TopManifold.HasFramedBoundaryOf e f :=
  hasFramedBoundaryOf_of_eq_rescaled hf hF (c := fun _ => 1) (fun _ => one_pos)
    (by simp only [one_smul]; exact tendsto_id) hε (by simpa using he)

end DiscEmbedding
