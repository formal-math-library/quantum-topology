/-
The curve that arises when the parts of a cut curve slide.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Cut
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Parabola

/-!
# The curve after sliding

When the two parts of a cut curve slide independently, turning points stay turning points and graphs
over the vertical axis stay such graphs.
-/

open Set Filter Function PlanarAlgebra PlanarAlgebraB TangleB IsotopyExtension
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- The image of a set near the image of one of its points: if the map agrees on the set with a map
that has an inverse, the image is described by the inverse. -/
theorem eventually_mem_image_iff {E : Type*} [TopologicalSpace E] {T : Set E} {p : E}
    {Ψ Ψ' f f' : E → E} (hΨ' : ContinuousAt Ψ' (Ψ p)) (hinv : LeftInverse Ψ' Ψ)
    (hf : ∀ᶠ z in 𝓝 p, z ∈ T → Ψ z = f z) (hp : Ψ p = f p) (hf' : ContinuousAt f' (f p))
    (h1 : LeftInverse f' f) (h2 : RightInverse f' f) :
    ∀ᶠ z in 𝓝 (Ψ p), z ∈ Ψ '' T ↔ f' z ∈ T := by
  rw [ContinuousAt, hinv p] at hΨ'
  rw [ContinuousAt, h1 p, ← hp] at hf'
  filter_upwards [hΨ'.eventually hf, hf'.eventually hf] with z h3 h4
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [hinv q] at h3
    rw [h3 hq, h1 q]
    exact hq
  · exact fun hz => ⟨f' z, hz, (h4 hz).trans (h2 z)⟩

variable {j k : ℕ} {T : Set ℂ} {c φ ψ : ℝ → ℝ} {H : ℝ → ℂ → ℂ} {p : ℂ}

/-- Near the new place of a point the new curve consists of the points that slide back to the curve.
-/
theorem IsCut.eventually_mem_image_iff (h : IsCut j k T c φ ψ)
    (hH : IsAmbientIsotopyRel (annulus j k) H) (hHT : ∀ p ∈ T, H 1 p = shift j k c φ ψ 1 p)
    (hp : p ∈ T) : ∃ e χ, (∀ y y', 0 < (c y' - e) / (c y - e)) ∧ IsIncrDiffeo χ ∧
      ((p.re < c p.im ∧ χ = φ) ∨ (c p.im < p.re ∧ χ = ψ) ∨ ∀ᶠ y in 𝓝 p.im, χ y = y) ∧
      H 1 p = slide c e χ 1 p ∧
      ∀ᶠ z in 𝓝 (H 1 p), z ∈ H 1 '' T ↔ slide c e (invFun χ) 1 z ∈ T := by
  obtain ⟨e, χ, hpos, hχ, hside, hev⟩ := h.exists_side hp
  have he := ne_of_scale_pos hpos
  obtain ⟨⟨K, hK, hl, -⟩, -⟩ := hH.2.2 1
  have hp1 : H 1 p = slide c e χ 1 p := (hHT p hp).trans (hev.self_of_nhds hp 1)
  have hslide : Continuous (slide c e (invFun χ) 1) :=
    ((contDiff_slide h.contDiff he hχ.invFun).comp
      (contDiff_const.prodMk contDiff_id)).continuous
  refine ⟨e, χ, hpos, hχ, hside, hp1, ComparisonTheorems.AnnularIsotopy.eventually_mem_image_iff
    hK.continuous.continuousAt hl ?_ hp1 hslide.continuousAt (slide_invFun_slide he hχ)
    (slide_slide_invFun he hχ)⟩
  filter_upwards [hev] with z hz hzT
  exact (hHT z hzT).trans (hz hzT 1)

/-- The inverse of a map that is a translation near a point is one near the image. -/
theorem eventually_invFun_eq {χ : ℝ → ℝ} (hχ : IsIncrDiffeo χ) {y : ℝ}
    (h : ∀ᶠ y' in 𝓝 y, χ y' = χ y + (y' - y)) :
    ∀ᶠ y' in 𝓝 (χ y), invFun χ y' = y + (y' - χ y) := by
  have h1 : ContinuousAt (fun y' => y + (y' - χ y)) (χ y) := by fun_prop
  rw [ContinuousAt, sub_self, add_zero] at h1
  filter_upwards [h1.eventually h] with y' hy'
  have h2 : χ (y + (y' - χ y)) = y' := by
    rw [hy']
    ring
  rw [← hχ.invFun_apply (y + (y' - χ y)), h2]

/-- A turning point is a turning point after sliding, if heights near it are translated. -/
theorem IsCut.exists_isParabolaAt (h : IsCut j k T c φ ψ)
    (hH : IsAmbientIsotopyRel (annulus j k) H) (hHT : ∀ p ∈ T, H 1 p = shift j k c φ ψ 1 p)
    {s : ℝ} {a : ℝ → ℝ} (ha : IsParabolaAt T p s a)
    (hφ : p.re < c p.im → ∀ᶠ y in 𝓝 p.im, φ y = φ p.im + (y - p.im))
    (hψ : c p.im < p.re → ∀ᶠ y in 𝓝 p.im, ψ y = ψ p.im + (y - p.im)) :
    ∃ a', IsParabolaAt (H 1 '' T) (H 1 p) s a' := by
  have hp : p ∈ T := ha.2.2.self_of_nhds.2 (by simp [ha.2.1])
  obtain ⟨e, χ, hpos, hχ, hside, hp1, hmem⟩ := h.eventually_mem_image_iff hH hHT hp
  have he := ne_of_scale_pos hpos
  have htr : ∀ᶠ y in 𝓝 p.im, χ y = χ p.im + (y - p.im) := by
    rcases hside with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | h1
    · exact hφ h1
    · exact hψ h1
    · filter_upwards [h1] with y hy
      rw [hy, h1.self_of_nhds]
      ring
  have him : (H 1 p).im = χ p.im := by
    rw [hp1]
    simp [slide]
  have hback : slide c e (invFun χ) 1 (H 1 p) = p := by rw [hp1, slide_invFun_slide he hχ]
  have hsl : ContDiff ℝ ∞ (slide c e (invFun χ) 1) :=
    (contDiff_slide h.contDiff he hχ.invFun).comp (contDiff_const.prodMk contDiff_id)
  have hβ : ContDiff ℝ ∞ fun z => a (slide c e (invFun χ) 1 z).re :=
    ha.1.contDiff.comp (Complex.reCLM.contDiff.comp hsl)
  refine exists_isParabolaAt_of_eventually hβ (by simp only [hback, ha.2.1]) ?_ ?_
  · -- the coordinate increases to the right
    set q := H 1 p
    set ρ := (c (invFun χ q.im) - e) / (c q.im - e)
    have h1 : HasDerivAt (fun t : ℝ => q + (t : ℂ)) 1 0 :=
      (Complex.ofRealCLM.hasDerivAt (x := 0)).const_add q
    have h2 : HasFDerivAt (fun z => a (slide c e (invFun χ) 1 z).re)
        (fderiv ℝ (fun z => a (slide c e (invFun χ) 1 z).re) q) (q + ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, add_zero]
      exact (hβ.differentiable (by simp) q).hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    have h4 : HasDerivAt (fun t : ℝ => a (e + (q.re + t - e) * ρ)) (deriv a p.re * ρ) 0 := by
      have h5 : HasDerivAt (fun t : ℝ => e + (q.re + t - e) * ρ) ρ 0 := by
        have h6 := (((hasDerivAt_id (0 : ℝ)).const_add q.re).sub_const e).mul_const ρ
        simpa using h6.const_add e
      have h6 : e + (q.re + 0 - e) * ρ = p.re := by
        have h7 := congrArg Complex.re hback
        simp only [slide, one_mul, add_sub_cancel] at h7
        rw [add_zero]
        exact h7
      have h7 : HasDerivAt a (deriv a p.re) (e + (q.re + 0 - e) * ρ) := h6 ▸ ha.1.hasDerivAt p.re
      exact h7.comp (0 : ℝ) h5
    have h5 : (fun z => a (slide c e (invFun χ) 1 z).re) ∘ (fun t : ℝ => q + (t : ℂ)) =
        fun t : ℝ => a (e + (q.re + t - e) * ρ) := by
      funext t
      simp [slide, ρ]
    rw [h5] at h3
    rw [h3.unique h4]
    exact mul_pos (ha.1.deriv_pos _) (hpos _ _)
  · have h1 := eventually_invFun_eq hχ htr
    rw [← him] at h1
    have h2 : Tendsto (slide c e (invFun χ) 1) (𝓝 (H 1 p)) (𝓝 p) := by
      have h3 := hsl.continuous.tendsto (H 1 p)
      rwa [hback] at h3
    filter_upwards [hmem, h2.eventually ha.2.2,
      Complex.continuous_im.continuousAt.eventually h1] with z h3 h4 h5
    have h6 : (slide c e (invFun χ) 1 z).im = p.im + (z.im - (H 1 p).im) := by
      rw [← h5]
      simp [slide]
    rw [h3, h4, h6]
    constructor <;> intro h7 <;> linarith

/-- Where the curve is a graph over the vertical axis it is one after sliding. -/
theorem IsCut.exists_graph (h : IsCut j k T c φ ψ) (hTA : T ⊆ annulus j k)
    (hT : T ∩ frontier (annulus j k) = annulusMarks j k)
    (hH : IsAmbientIsotopyRel (annulus j k) H) (hHT : ∀ p ∈ T, H 1 p = shift j k c φ ψ 1 p)
    (hp : p ∈ T) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgp : g p.im = p.re)
    (hgT : ∀ᶠ z in 𝓝 p, z ∈ T ↔ z ∈ annulus j k ∧ z.re = g z.im) :
    ∃ g' : ℝ → ℝ, ContDiff ℝ ∞ g' ∧ g' (H 1 p).im = (H 1 p).re ∧
      ∀ᶠ z in 𝓝 (H 1 p), z ∈ H 1 '' T ↔ z ∈ annulus j k ∧ z.re = g' z.im := by
  obtain ⟨e, χ, hpos, hχ, -, hp1, hmem⟩ := h.eventually_mem_image_iff hH hHT hp
  have he := ne_of_scale_pos hpos
  have hback : slide c e (invFun χ) 1 (H 1 p) = p := by rw [hp1, slide_invFun_slide he hχ]
  have hsl : ContDiff ℝ ∞ (slide c e (invFun χ) 1) :=
    (contDiff_slide h.contDiff he hχ.invFun).comp (contDiff_const.prodMk contDiff_id)
  have htend : Tendsto (slide c e (invFun χ) 1) (𝓝 (H 1 p)) (𝓝 p) := by
    have h3 := hsl.continuous.tendsto (H 1 p)
    rwa [hback] at h3
  let g' : ℝ → ℝ := fun y =>
    e + (g (invFun χ y) - e) * ((c y - e) / (c (invFun χ y) - e))
  have hg' : ContDiff ℝ ∞ g' := by
    have h1 := hχ.invFun.contDiff
    exact contDiff_const.add (((hg.comp h1).sub contDiff_const).mul
      ((h.contDiff.sub contDiff_const).div ((h.contDiff.comp h1).sub contDiff_const)
        fun y => sub_ne_zero.2 (he _)))
  -- the equations of the two graphs agree
  have heq : ∀ z, (slide c e (invFun χ) 1 z).re = g (slide c e (invFun χ) 1 z).im ↔
      z.re = g' z.im := fun z => by
    have h1 := sub_ne_zero.2 (he z.im)
    have h2 := sub_ne_zero.2 (he (invFun χ z.im))
    simp only [slide, one_mul, add_sub_cancel, g']
    constructor
    · intro h3
      rw [← h3]
      field_simp
      ring
    · intro h3
      rw [h3]
      field_simp
      ring
  refine ⟨g', hg', ?_, ?_⟩
  · rw [eq_comm, ← heq, hback, hgp]
  -- the annulus slides to itself near the point
  have hA : ∀ᶠ z in 𝓝 (H 1 p), slide c e (invFun χ) 1 z ∈ annulus j k ↔ z ∈ annulus j k := by
    obtain ⟨⟨K, hK, hl, hr⟩, hfix, hHA, -⟩ := hH.2.2 1
    have hint : ∀ {q : ℂ}, q ∈ annulus j k → q ∉ frontier (annulus j k) → annulus j k ∈ 𝓝 q := by
      intro q hq hqf
      rw [← mem_interior_iff_mem_nhds]
      by_contra hcon
      exact hqf ⟨subset_closure hq, hcon⟩
    by_cases hpf : p ∈ frontier (annulus j k)
    · have hpp : H 1 p = p := hfix p hpf
      obtain ⟨L, hL, hLA⟩ := eventually_mem_annulus_iff (hT ▸ ⟨hp, hpf⟩ : p ∈ annulusMarks j k)
      rw [hpp] at htend hback ⊢
      have him : invFun χ p.im = p.im := by
        have h1 := congrArg Complex.im hback
        simpa [slide] using h1
      have hmono := hχ.invFun.strictMono
      filter_upwards [hLA, htend.eventually hLA] with z h1 h2
      have h3 : (slide c e (invFun χ) 1 z).im = invFun χ z.im := by simp [slide]
      rw [h1, h2]
      rcases hL with rfl | rfl
      · have h4 : invFun χ p.im ≤ invFun χ z.im ↔ p.im ≤ z.im := hmono.le_iff_le
        rw [him, ← h3] at h4
        exact h4
      · have h4 : invFun χ z.im ≤ invFun χ p.im ↔ z.im ≤ p.im := hmono.le_iff_le
        rw [him, ← h3] at h4
        exact neg_le_neg_iff.trans (h4.trans neg_le_neg_iff.symm)
    · have hpf' : H 1 p ∉ frontier (annulus j k) := fun hf => by
        have h1 := hl.injective (hfix _ hf)
        exact hpf (h1 ▸ hf)
      filter_upwards [htend (hint (hTA hp) hpf), hint (hHA (hTA hp)) hpf'] with z h1 h2
      exact iff_of_true h1 h2
  filter_upwards [hmem, htend.eventually hgT, hA] with z h1 h2 h3
  rw [h1, h2, h3, heq]

end ComparisonTheorems.AnnularIsotopy
