/-
A polygon of a surface near a general point of its rim.
-/
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Orient

/-!
# A polygon near a general point of its rim

Read in a positive chart, a polygon that keeps the orientation is one affine map of positive
determinant near some point of each interval of its rim.

## Main results

* `BordismPresentation.StringNets.exists_rim_germ`: the affine map near a point of the rim.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- Near some point of an interval of the rim a polygon is one affine map, the square being on the
left of the rim. -/
theorem exists_rim_germ {g : ℂ → S} (hg : PL.IsPLMap 𝓘(ℝ, ℂ) (unitSquare.domRestrict g))
    (hpos : ∀ z ∈ openUnitSquare, σ.IsPositiveAt g z) {e : OpenPartialHomeomorph S ℂ}
    (he : e ∈ σ.charts) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hsrc : ∀ t ∈ Ioo a b, g (rim t) ∈ e.source) :
    ∃ x ∈ Ioo a b, ∃ r > 0, ∃ R T : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det R.linear ∧
      0 < LinearMap.det T.linear ∧ (∀ t : ℝ, |t - x| < r → t ∈ Ioo a b ∧ R t = rim t) ∧
      ∀ z : ℂ, ‖z - x‖ < r → 0 ≤ z.im → R z ∈ unitSquare ∧ (0 < z.im → R z ∈ openUnitSquare) ∧
        g (R z) ∈ e.source ∧ e (g (R z)) = T z := by
  classical
  have hc : ContinuousOn g unitSquare := continuousOn_iff_continuous_domRestrict.2 hg.1
  obtain ⟨a', b', ha', hab', hb', R, hR, hRrim, hRsq, hRopen⟩ := exists_rim_eq_affine ha hab hb
  have hRc : Continuous R := AffineMap.continuous_of_finiteDimensional R
  set x₀ := (a' + b') / 2 with hx₀
  have hx₀m : x₀ ∈ Icc a' b' := ⟨by linarith, by linarith⟩
  have hx₀i : x₀ ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hs₀ : R x₀ ∈ unitSquare := hRsq _ ⟨by simpa using hx₀m, by simp⟩
  have hg₀ : g (R x₀) ∈ e.source := by rw [hRrim x₀ hx₀m]; exact hsrc x₀ hx₀i
  obtain ⟨W, hW, A, hA⟩ := exists_selection_near hg (σ.subset_maximalAtlas he) hs₀ hg₀
  obtain ⟨c, hc0, hcball⟩ := Metric.eventually_nhds_iff.1 (hRc.continuousAt.eventually hW)
  obtain ⟨c', hc', hc8, hcc, hcl⟩ : ∃ c' > 0, c' ≤ 1 / 8 ∧ 2 * c' < c ∧ c' ≤ (b' - a') / 2 :=
    ⟨min (min (1 / 8) (c / 3)) ((b' - a') / 2),
      lt_min (lt_min (by norm_num) (by linarith)) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _),
      by linarith [(min_le_left (min (1 / 8) (c / 3)) ((b' - a') / 2)).trans (min_le_right _ _)],
      min_le_right _ _⟩
  have hK : ∀ z ∈ Icc (x₀ - c') (x₀ + c') ×ℂ Icc 0 c', R z ∈ W ∩ unitSquare := by
    rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨hcball ?_, hRsq z ⟨⟨by linarith, by linarith⟩, h3, by linarith⟩⟩
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h5 : |(z - x₀).re| ≤ c' := abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    have h6 : |(z - x₀).im| ≤ c' := abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    linarith
  have hKo : ∀ z ∈ Ioo (x₀ - c') (x₀ + c') ×ℂ Ioo 0 c', R z ∈ openUnitSquare := by
    rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    exact hRopen z ⟨⟨by linarith, by linarith⟩, h3, by linarith⟩
  obtain ⟨x, hx, ρ, hρ, T, hT, hfT⟩ := exists_halfBall_affine
    (f := fun z => e (g (R z))) (show x₀ - c' < x₀ + c' by linarith) hc'
    (e.continuousOn.comp (hc.comp hRc.continuousOn fun z hz => (hK z hz).2)
      fun z hz => (hA _ (hK z hz)).1)
    (A.image fun a => a.comp R)
    (fun z hz => by
      obtain ⟨a, ha, hfa⟩ := (hA _ (hK z hz)).2
      exact ⟨a.comp R, Finset.mem_image_of_mem _ ha, hfa⟩)
    (fun z hz => by
      obtain ⟨N₂, hN₂, B, hB, hBsel⟩ := hpos (R z) (hKo z hz) e he
        (hA _ (hK z ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩)).1
      refine ⟨R ⁻¹' N₂, hRc.continuousAt.preimage_mem_nhds hN₂,
        B.image fun a => a.comp R, fun a ha => ?_, fun z' hz' => ?_⟩
      · obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
        have := hB a ha'
        simp only [Units.val_one, Int.cast_one, one_mul] at this ⊢
        rw [AffineMap.comp_linear, LinearMap.det_comp]
        positivity
      · obtain ⟨a, ha', hfa⟩ := hBsel (R z') hz'
        exact ⟨a.comp R, Finset.mem_image_of_mem _ ha', hfa⟩)
  obtain ⟨r, hr, hr1, hr2, hr3, hr4⟩ : ∃ r > 0, r ≤ ρ ∧ r ≤ c' ∧ r ≤ x - (x₀ - c') ∧
      r ≤ x₀ + c' - x :=
    ⟨min (min ρ c') (min (x - (x₀ - c')) (x₀ + c' - x)),
      lt_min (lt_min hρ hc') (lt_min (by linarith [hx.1]) (by linarith [hx.2])),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hband : ∀ z : ℂ, ‖z - x‖ < r → z.re ∈ Ioo (x₀ - c') (x₀ + c') ∧ z.im < c' := fun z hz => by
    have h1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hz)
    have h2 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hz)
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  refine ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, r, hr, R, T, hR, hT, fun t ht => ?_,
    fun z hz hz0 => ?_⟩
  · have ht' := abs_lt.1 ht
    exact ⟨⟨by linarith, by linarith⟩, hRrim t ⟨by linarith, by linarith⟩⟩
  · obtain ⟨h1, h2⟩ := hband z hz
    have h3 := hK z ⟨Ioo_subset_Icc_self h1, hz0, h2.le⟩
    exact ⟨h3.2, fun h => hKo z ⟨h1, h, h2⟩, (hA _ h3).1, hfT z (hz.trans_le hr1) hz0⟩

end BordismPresentation.StringNets
