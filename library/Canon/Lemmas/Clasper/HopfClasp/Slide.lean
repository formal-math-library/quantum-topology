/-
The slide: a diffeomorphism of `ℝ × ℂ` with compact support in the second coordinate which moves
the circle `v = 4` onto the circle `v = 0`.
-/
import Canon.Lemmas.Clasper.HopfClasp.Calculus
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# The slide

In the coordinates `Clasper.claspXi` around the first core of the clasp, in which the second
core is the circle `v = 4`, the surgery map is the slide `Clasper.claspSlide`:
`(s, X + i 𝔶) ↦ (s, slideRe X 𝔶 + i 𝔶)`, where `slideRe X 𝔶` is `X` for `|𝔶| ≥ 9/200` and the
profile `Clasper.slideEta X` for `|𝔶| ≤ 1/40`.  The profile is an increasing diffeomorphism of
the line, the identity outside `[-9/10, 5]` and the translation by `-4` near `4`.

* `Clasper.claspSlide_injective`, `Clasper.claspSlide_surjective`: the slide is a bijection;
* `Clasper.smoothPosAt_claspSlide`: it is smooth with positive Jacobian determinant;
* `Clasper.claspSlide_of_not_mem`, `Clasper.claspSlide_mem_slideBox`: it is the identity
  outside the rectangle `Clasper.slideBox`, which it preserves;
* `Clasper.claspSlide_four_add`: it maps `(s, 4 + z)` to `(s, z)` for small `z`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open SmoothReparam (step contDiff_step step_of_le step_of_ge step_nonneg step_le_one
  monotone_step)

noncomputable section

namespace Clasper

/-! ### The slide -/

/-- One stage of an ordered interpolation: `F` up to `a`, `G` from `b` on. -/
def slideStage (a b : ℝ) (F G : ℝ → ℝ) (X : ℝ) : ℝ := F X + step a b X * (G X - F X)

theorem slideStage_of_le {a b : ℝ} (hab : a < b) (F G : ℝ → ℝ) {X : ℝ} (h : X ≤ a) :
    slideStage a b F G X = F X := by
  rw [slideStage, step_of_le hab h, zero_mul, add_zero]

theorem slideStage_of_ge {a b : ℝ} (hab : a < b) (F G : ℝ → ℝ) {X : ℝ} (h : b ≤ X) :
    slideStage a b F G X = G X := by
  rw [slideStage, step_of_ge hab h]
  ring

theorem slideStage_strongMono {a b m : ℝ} (hab : a < b) {F G : ℝ → ℝ}
    (hF : ∀ x y, x ≤ y → m * (y - x) ≤ F y - F x) (hG : ∀ x y, x ≤ y → m * (y - x) ≤ G y - G x)
    (hle : ∀ x, a ≤ x → x ≤ b → F x ≤ G x) (x y : ℝ) (hxy : x ≤ y) :
    m * (y - x) ≤ slideStage a b F G y - slideStage a b F G x :=
  interp_strongMono (S := Set.univ) hab.le (Set.mem_univ b) (monotone_step hab)
    (step_nonneg a b) (step_le_one a b) (fun _ h => step_of_le hab h)
    (fun _ h => step_of_ge hab h) (fun x _ y _ h => hF x y h) (fun x _ y _ h => hG x y h)
    (fun x _ h1 h2 => hle x h1 h2) (Set.mem_univ x) (Set.mem_univ y) hxy

theorem contDiff_slideStage (a b : ℝ) {F G : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (slideStage a b F G) :=
  hF.add ((contDiff_step a b).mul (hG.sub hF))

/-- The profile of the slide: an increasing diffeomorphism of the line which is the identity
outside `[-9/10, 5]` and the translation by `-4` on `[19/5, 21/5]`. -/
def slideEta : ℝ → ℝ :=
  slideStage (24 / 5) 5
    (slideStage (21 / 5) (43 / 10)
      (slideStage (37 / 10) (19 / 5)
        (slideStage (-(9 / 10)) (-(3 / 4)) (fun X => X) fun X => (X - 37 / 10) / 10 - 3 / 10)
        fun X => X - 4)
      fun X => 6 * (X - 21 / 5) + 1 / 5)
    fun X => X

theorem contDiff_slideEta : ContDiff ℝ ∞ slideEta := by
  unfold slideEta
  refine contDiff_slideStage _ _ (contDiff_slideStage _ _ (contDiff_slideStage _ _
    (contDiff_slideStage _ _ contDiff_id ?_) ?_) ?_) contDiff_id
  · exact ((contDiff_id.sub contDiff_const).div_const _).sub contDiff_const
  · exact contDiff_id.sub contDiff_const
  · exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const

theorem slideEta_of_le {X : ℝ} (h : X ≤ -(9 / 10)) : slideEta X = X := by
  unfold slideEta
  rw [slideStage_of_le (by norm_num) _ _ (by linarith),
    slideStage_of_le (by norm_num) _ _ (by linarith),
    slideStage_of_le (by norm_num) _ _ (by linarith),
    slideStage_of_le (by norm_num) _ _ (by linarith)]

theorem slideEta_of_ge {X : ℝ} (h : 5 ≤ X) : slideEta X = X := by
  unfold slideEta
  rw [slideStage_of_ge (by norm_num) _ _ h]

theorem slideEta_of_mem {X : ℝ} (h1 : 19 / 5 ≤ X) (h2 : X ≤ 21 / 5) : slideEta X = X - 4 := by
  unfold slideEta
  rw [slideStage_of_le (by norm_num) _ _ (by linarith),
    slideStage_of_le (by norm_num) _ _ (by linarith),
    slideStage_of_ge (by norm_num) _ _ (by linarith)]

/-- The profile of the slide increases at rate at least `1/10`. -/
theorem slideEta_strongMono (x y : ℝ) (hxy : x ≤ y) :
    1 / 10 * (y - x) ≤ slideEta y - slideEta x := by
  have h1 : ∀ x y : ℝ, x ≤ y → 1 / 10 * (y - x) ≤
      slideStage (-(9 / 10)) (-(3 / 4)) (fun X => X) (fun X => (X - 37 / 10) / 10 - 3 / 10) y -
      slideStage (-(9 / 10)) (-(3 / 4)) (fun X => X) (fun X => (X - 37 / 10) / 10 - 3 / 10) x :=
    slideStage_strongMono (by norm_num) (fun x y h => by linarith) (fun x y h => by linarith)
      (fun x h1 h2 => by linarith)
  have h2 := slideStage_strongMono (a := 37 / 10) (b := 19 / 5) (by norm_num) h1
    (G := fun X => X - 4) (fun x y h => by linarith) (fun x h1 h2 => by
      rw [slideStage_of_ge (by norm_num) _ _ (by linarith)]
      linarith)
  have h3 := slideStage_strongMono (a := 21 / 5) (b := 43 / 10) (by norm_num) h2
    (G := fun X => 6 * (X - 21 / 5) + 1 / 5) (fun x y h => by linarith) (fun x h1 h2 => by
      rw [slideStage_of_ge (by norm_num) _ _ (by linarith)]
      linarith)
  exact slideStage_strongMono (a := 24 / 5) (b := 5) (by norm_num) h3 (G := fun X => X)
    (fun x y h => by linarith) (fun x h1 h2 => by
      rw [slideStage_of_ge (by norm_num) _ _ (by linarith)]
      linarith) x y hxy

/-- The weight of the slide: `1` for `|𝔶| ≤ 1/40`, `0` for `|𝔶| ≥ 9/200`. -/
def slideWeight (𝔶 : ℝ) : ℝ := 1 - step (1 / 1600) (81 / 40000) (𝔶 ^ 2)

theorem slideWeight_nonneg (𝔶 : ℝ) : 0 ≤ slideWeight 𝔶 := sub_nonneg.2 (step_le_one _ _ _)

theorem slideWeight_le_one (𝔶 : ℝ) : slideWeight 𝔶 ≤ 1 := by
  have := step_nonneg (1 / 1600) (81 / 40000) (𝔶 ^ 2)
  unfold slideWeight
  linarith

theorem slideWeight_of_le {𝔶 : ℝ} (h : 𝔶 ^ 2 ≤ 1 / 1600) : slideWeight 𝔶 = 1 := by
  rw [slideWeight, step_of_le (by norm_num) h, sub_zero]

theorem slideWeight_of_ge {𝔶 : ℝ} (h : 81 / 40000 ≤ 𝔶 ^ 2) : slideWeight 𝔶 = 0 := by
  rw [slideWeight, step_of_ge (by norm_num) h, sub_self]

/-- The real part of the image of `X + i 𝔶` under the slide. -/
def slideRe (X 𝔶 : ℝ) : ℝ := X + slideWeight 𝔶 * (slideEta X - X)

theorem slideRe_strongMono (𝔶 : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    1 / 10 * (y - x) ≤ slideRe y 𝔶 - slideRe x 𝔶 := by
  have h0 := slideWeight_nonneg 𝔶
  have h1 := slideWeight_le_one 𝔶
  have h2 := slideEta_strongMono x y hxy
  have e : slideRe y 𝔶 - slideRe x 𝔶 =
      (1 - slideWeight 𝔶) * (y - x) + slideWeight 𝔶 * (slideEta y - slideEta x) := by
    unfold slideRe
    ring
  rw [e]
  nlinarith

theorem slideRe_of_le {X : ℝ} (𝔶 : ℝ) (h : X ≤ -(9 / 10)) : slideRe X 𝔶 = X := by
  rw [slideRe, slideEta_of_le h, sub_self, mul_zero, add_zero]

theorem slideRe_of_ge {X : ℝ} (𝔶 : ℝ) (h : 5 ≤ X) : slideRe X 𝔶 = X := by
  rw [slideRe, slideEta_of_ge h, sub_self, mul_zero, add_zero]

theorem slideRe_of_sq_ge (X : ℝ) {𝔶 : ℝ} (h : 81 / 40000 ≤ 𝔶 ^ 2) : slideRe X 𝔶 = X := by
  rw [slideRe, slideWeight_of_ge h, zero_mul, add_zero]

theorem continuous_slideRe (𝔶 : ℝ) : Continuous fun X => slideRe X 𝔶 := by
  unfold slideRe
  exact continuous_id.add (continuous_const.mul (contDiff_slideEta.continuous.sub continuous_id))

/-- For each `𝔶` the slide is a bijection of the line `Im = 𝔶`. -/
theorem exists_slideRe_eq (y 𝔶 : ℝ) : ∃ X, slideRe X 𝔶 = y := by
  rcases le_or_gt y (-(9 / 10)) with h | h
  · exact ⟨y, slideRe_of_le 𝔶 h⟩
  rcases le_or_gt 5 y with h' | h'
  · exact ⟨y, slideRe_of_ge 𝔶 h'⟩
  have hivt := intermediate_value_Icc (show (-(9 / 10) : ℝ) ≤ 5 by norm_num)
    (continuous_slideRe 𝔶).continuousOn
  rw [slideRe_of_le 𝔶 le_rfl, slideRe_of_ge 𝔶 le_rfl] at hivt
  obtain ⟨X, -, hX⟩ := hivt ⟨h.le, h'.le⟩
  exact ⟨X, hX⟩

/-- The slide: a diffeomorphism of `ℝ × ℂ` that moves the points `(s, X + i 𝔶)` along the
lines on which `s` and `𝔶` are constant. -/
def claspSlide : ℝ × ℂ → ℝ × ℂ := updRe fun p => slideRe p.2.re p.2.im

/-- The closed rectangle that contains the support of the slide. -/
def slideBox : Set ℂ := {v | -(9 / 10) ≤ v.re ∧ v.re ≤ 5 ∧ |v.im| ≤ 9 / 200}

@[simp] theorem claspSlide_fst (p : ℝ × ℂ) : (claspSlide p).1 = p.1 := rfl

@[simp] theorem claspSlide_snd_im (p : ℝ × ℂ) : (claspSlide p).2.im = p.2.im :=
  updRe_snd_im _ _

theorem claspSlide_snd_re (p : ℝ × ℂ) : (claspSlide p).2.re = slideRe p.2.re p.2.im :=
  updRe_snd_re _ _

theorem claspSlide_of_not_mem {p : ℝ × ℂ} (h : p.2 ∉ slideBox) : claspSlide p = p := by
  refine prod_complex_ext rfl ?_ (claspSlide_snd_im p)
  rw [claspSlide_snd_re]
  by_cases h1 : -(9 / 10) ≤ p.2.re
  · by_cases h2 : p.2.re ≤ 5
    · have h3 : ¬|p.2.im| ≤ 9 / 200 := fun h3 => h ⟨h1, h2, h3⟩
      refine slideRe_of_sq_ge _ ?_
      have h4 := not_le.1 h3
      have : (9 / 200 : ℝ) ^ 2 ≤ |p.2.im| ^ 2 := pow_le_pow_left₀ (by norm_num) h4.le 2
      rw [sq_abs] at this
      linarith
    · exact slideRe_of_ge _ (le_of_lt (not_le.1 h2))
  · exact slideRe_of_le _ (le_of_lt (not_le.1 h1))

theorem claspSlide_mem_slideBox {p : ℝ × ℂ} (h : p.2 ∈ slideBox) : (claspSlide p).2 ∈ slideBox := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, by rwa [claspSlide_snd_im]⟩
  · rw [claspSlide_snd_re]
    have := slideRe_strongMono p.2.im h1
    rw [slideRe_of_le _ le_rfl] at this
    linarith
  · rw [claspSlide_snd_re]
    have := slideRe_strongMono p.2.im h2
    rw [slideRe_of_ge _ le_rfl] at this
    linarith

theorem claspSlide_injective : Function.Injective claspSlide := by
  intro p q h
  have h1 : p.1 = q.1 := by
    have := congrArg (fun z : ℝ × ℂ => z.1) h
    simpa using this
  have h3 : p.2.im = q.2.im := by
    have := congrArg (fun z : ℝ × ℂ => z.2.im) h
    simpa using this
  have h2 : slideRe p.2.re p.2.im = slideRe q.2.re p.2.im := by
    have := congrArg (fun z : ℝ × ℂ => z.2.re) h
    simp only [claspSlide_snd_re] at this
    rw [this, h3]
  refine prod_complex_ext h1 ?_ h3
  rcases le_total p.2.re q.2.re with hle | hle
  · have := slideRe_strongMono p.2.im hle
    linarith
  · have := slideRe_strongMono p.2.im hle
    linarith

theorem claspSlide_surjective : Function.Surjective claspSlide := by
  intro q
  obtain ⟨X, hX⟩ := exists_slideRe_eq q.2.re q.2.im
  refine ⟨(q.1, (X : ℂ) + (q.2.im : ℂ) * Complex.I), prod_complex_ext rfl ?_ ?_⟩
  · rw [claspSlide_snd_re, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I, hX]
  · rw [claspSlide_snd_im, im_ofReal_add_ofReal_mul_I]

/-- Near the point `4` the slide is the translation by `-4`. -/
theorem claspSlide_four_add (s : ℝ) {z : ℂ} (h1 : |z.re| ≤ 1 / 5) (h2 : z.im ^ 2 ≤ 1 / 1600) :
    claspSlide (s, 4 + z) = (s, z) := by
  have h1' := abs_le.1 h1
  have hre : ((4 : ℂ) + z).re = 4 + z.re := by simp
  have him : ((4 : ℂ) + z).im = z.im := by simp
  refine prod_complex_ext rfl ?_ ?_
  · rw [claspSlide_snd_re]
    show slideRe ((4 : ℂ) + z).re ((4 : ℂ) + z).im = z.re
    rw [hre, him, slideRe, slideWeight_of_le h2, slideEta_of_mem (by linarith) (by linarith)]
    ring
  · rw [claspSlide_snd_im]
    exact him

section Smooth

attribute [local fun_prop] contDiff_complex_re contDiff_complex_im contDiff_step
  contDiff_slideEta

theorem smoothPosAt_claspSlide (p : ℝ × ℂ) : SmoothPosAt claspSlide p := by
  refine smoothPosAt_updRe (m := 1 / 10) (by norm_num) ?_ ?_
  · unfold slideRe slideWeight
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have := slideRe_strongMono p.2.im (x := p.2.re) (y := p.2.re + a)
      (by linarith [Set.mem_Ioi.1 ha])
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    linarith

end Smooth

end Clasper
