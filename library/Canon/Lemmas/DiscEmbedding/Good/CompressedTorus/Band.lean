/-
The band of a compressed torus at its core and on its walls.
-/
import Canon.Lemmas.DiscEmbedding.Good.CompressedTorus.Profile

/-!
# The band of a compressed torus at its core and on its walls

On the walls the band only turns the fibre, so it matches a disc bounded by the parallel circle
with the turned framing.  Its core is the torus in the flat part and, beyond it, consists of the
turns of the points `(s + i t, d)` with `|d| ≤ e / 2`.

## Main results

* `DiscEmbedding.bandMap_of_wall`: the walls.
* `DiscEmbedding.bandMap_core_flat`, `bandMap_core_corner`: the core.
* `DiscEmbedding.bandPoint_mem`: the band stays over the middle of the slab.
-/

open Set Filter Complex
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace DiscEmbedding

variable {e h N : ℝ} {j : ℤ}

/-- Far from the circle the turn only turns the fibre. -/
theorem axisTurn_of_far (hh : 0 < h) {q : ℂ × ℂ} (hq : h ^ 2 ≤ q.1.im ^ 2 + normSq q.2) :
    axisTurn j (radialTilt h) q = (q.1, exp (-(turnAngle j q.1.re : ℝ) * I) * q.2) := by
  simp only [axisTurn, radialTilt_eq_pi_div_two hh hq, tiltedTurn, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [exp_re, exp_im] <;> ring

/-- Near the circle a point of the normal plane is turned in it. -/
theorem axisTurn_real_of_small {θ : ℝ → ℝ} {x t d : ℝ} (hθ : θ (t ^ 2 + d ^ 2) = 0) :
    axisTurn j θ (⟨x, t⟩, (d : ℂ)) =
      (⟨x, Real.cos (turnAngle j x) * t⟩, ⟨d, Real.sin (turnAngle j x) * t⟩) := by
  have hn : normSq (d : ℂ) = d ^ 2 := by rw [normSq_ofReal, sq]
  simp only [axisTurn, hn, hθ, tiltedTurn, Real.cos_zero, Real.sin_zero]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp

/-- Where the profile is straight the offset and the height are constant. -/
theorem bandOffset_bandHeight_of_straight (he1 : e < 1) {τ σ : ℝ}
    (hf : cornerArc e τ = σ * (1 / 2 - e / 4)) :
    bandOffset e τ = -(σ * (e / 4)) ∧ bandHeight e τ = 1 + σ / 2 := by
  have hM : (1 / 2 - e / 4 : ℝ) ≠ 0 := by linarith
  simp only [bandOffset, bandHeight, hf]
  generalize 1 / 2 - e / 4 = M at hM ⊢
  constructor <;> field_simp

/-- **The walls.** -/
theorem bandMap_of_wall (hh : 0 < h) (he : 0 < e) (he1 : e < 1) {ζ v : ℂ}
    (hζ : 1 / 2 - e / 4 < ζ.im) (hfar : h ≤ ζ.im - (1 / 2 - e / 2)) :
    bandMap j h N e (ζ, v) =
      (⟨ζ.re, 3 / 2 + (exp (-(turnAngle j ζ.re : ℝ) * I) * (-(e / 4 : ℝ) + I * v)).re⟩,
        ⟨N + (exp (-(turnAngle j ζ.re : ℝ) * I) * (-(e / 4 : ℝ) + I * v)).im,
          ζ.im - (1 / 2 - e / 2)⟩) := by
  have hM : (1 / 2 - e / 4 : ℝ) ≠ 0 := by linarith
  obtain ⟨hf, hg⟩ := cornerArc_of_le he he1 hζ.le
  have hev : ∀ᶠ t in 𝓝 ζ.im, 1 / 2 - e / 4 ≤ t := eventually_ge_nhds hζ
  have hdf : deriv (cornerArc e) ζ.im = 0 :=
    ((hasDerivAt_const ζ.im (1 / 2 - e / 4)).congr_of_eventuallyEq
      (hev.mono fun t ht => (cornerArc_of_le he he1 ht).1)).deriv
  have hdg : deriv (cornerRise e) ζ.im = 1 :=
    ((((hasDerivAt_id' ζ.im).sub_const (1 / 2 - e / 2))).congr_of_eventuallyEq
      (hev.mono fun t ht => (cornerArc_of_le he he1 ht).2)).deriv
  obtain ⟨hF, hy⟩ := bandOffset_bandHeight_of_straight he1 (σ := 1) (by rw [hf, one_mul])
  rw [one_mul] at hF
  norm_num at hy
  have hS : normalStrip (cornerRise e) (bandOffset e) (deriv (cornerArc e)) (ζ, v) =
      (⟨ζ.re, ζ.im - (1 / 2 - e / 2)⟩, -(e / 4 : ℝ) + I * v) := by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp [normalStrip, hg, hdf, hdg, hF]
    ring
  simp only [bandMap, hS, hy]
  rw [axisTurn_of_far hh]
  · rfl
  · show h ^ 2 ≤ (ζ.im - (1 / 2 - e / 2)) ^ 2 + normSq _
    nlinarith [normSq_nonneg (-((e / 4 : ℝ) : ℂ) + I * v)]

/-- The walls on the other side. -/
theorem bandMap_of_wall' (hh : 0 < h) (he : 0 < e) (he1 : e < 1) {ζ v : ℂ}
    (hζ : 1 / 2 - e / 4 < -ζ.im) (hfar : h ≤ -ζ.im - (1 / 2 - e / 2)) :
    bandMap j h N e (ζ, v) =
      (⟨ζ.re, 1 / 2 + (exp (-(turnAngle j ζ.re : ℝ) * I) * ((e / 4 : ℝ) + I * conj v)).re⟩,
        ⟨N + (exp (-(turnAngle j ζ.re : ℝ) * I) * ((e / 4 : ℝ) + I * conj v)).im,
          -ζ.im - (1 / 2 - e / 2)⟩) := by
  have hM : (1 / 2 - e / 4 : ℝ) ≠ 0 := by linarith
  have hev : ∀ᶠ t in 𝓝 ζ.im, 1 / 2 - e / 4 ≤ -t :=
    (continuous_neg.tendsto ζ.im).eventually (eventually_ge_nhds hζ)
  have hout : ∀ t : ℝ, 1 / 2 - e / 4 ≤ -t →
      cornerArc e t = -(1 / 2 - e / 4) ∧ cornerRise e t = -t - (1 / 2 - e / 2) := by
    intro t ht
    obtain ⟨ha, hr⟩ := cornerArc_of_le he he1 ht
    rw [cornerArc_neg] at ha
    rw [cornerRise_neg] at hr
    exact ⟨by linarith, hr⟩
  obtain ⟨hf, hg⟩ := hout _ hζ.le
  have hdf : deriv (cornerArc e) ζ.im = 0 :=
    ((hasDerivAt_const ζ.im (-(1 / 2 - e / 4))).congr_of_eventuallyEq
      (hev.mono fun t ht => (hout t ht).1)).deriv
  have hdg : deriv (cornerRise e) ζ.im = -1 :=
    (((((hasDerivAt_id' ζ.im).fun_neg).sub_const (1 / 2 - e / 2))).congr_of_eventuallyEq
      (hev.mono fun t ht => (hout t ht).2)).deriv
  obtain ⟨hF, hy⟩ := bandOffset_bandHeight_of_straight he1 (σ := -1) (by rw [hf]; ring)
  rw [neg_mul, one_mul, neg_neg] at hF
  norm_num at hy
  have hS : normalStrip (cornerRise e) (bandOffset e) (deriv (cornerArc e)) (ζ, v) =
      (⟨ζ.re, -ζ.im - (1 / 2 - e / 2)⟩, (e / 4 : ℝ) + I * conj v) := by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp [normalStrip, hg, hdf, hdg, hF]
  simp only [bandMap, hS, hy]
  rw [axisTurn_of_far hh]
  · rfl
  · show h ^ 2 ≤ (-ζ.im - (1 / 2 - e / 2)) ^ 2 + normSq _
    nlinarith [normSq_nonneg (((e / 4 : ℝ) : ℂ) + I * conj v)]

/-- A point of the band stays over the middle of the slab. -/
theorem bandPoint_mem {j : ℤ} {η₀ ε₀ N e s t d : ℝ} (hη₀ : 0 < η₀) (hηε : η₀ ≤ ε₀)
    (hε₀ : ε₀ ≤ 1 / 2) (he : e ≤ ε₀) (he1 : e < 1 / 2) (ht : t ∈ Icc 0 η₀)
    (hd : d ∈ Icc (-(e / 2)) (e / 2)) :
    let q := bandPlace (1 / 2) N (axisTurn j (radialTilt (η₀ / 2)) (⟨s, t⟩, (d : ℂ)))
    q.1.re = s ∧ |q.1.im - 1 / 2| < 1 / 4 ∧ |q.2.re - N| ≤ ε₀ ∧ q.2.im ∈ Icc (-ε₀) η₀ := by
  set T := axisTurn j (radialTilt (η₀ / 2)) (⟨s, t⟩, (d : ℂ)) with hT
  have hsum : T.1.im ^ 2 + normSq T.2 = t ^ 2 + d ^ 2 := by
    rw [hT, sq_add_normSq_axisTurn]
    simp [normSq_ofReal, sq]
  have hre : T.1.re = s := rfl
  have hd' : |d| ≤ e / 2 := abs_le.2 hd
  have hv : ∀ a : ℝ, t ^ 2 + d ^ 2 - T.1.im ^ 2 ≤ a ^ 2 → 0 ≤ a → ‖T.2‖ ≤ a := fun a h ha => by
    have : ‖T.2‖ ^ 2 ≤ a ^ 2 := by rw [← normSq_eq_norm_sq]; linarith
    exact (abs_le_of_sq_le_sq' this ha).2
  have hbound : (|T.2.re| < 1 / 4 ∧ |T.2.im| ≤ ε₀) ∧ T.1.im ∈ Icc (-ε₀) η₀ := by
    rcases lt_or_ge (t ^ 2 + d ^ 2) ((η₀ / 2) ^ 2) with h | h
    · have h1 : |T.1.im| < η₀ / 2 :=
        abs_lt_of_sq_lt_sq (by nlinarith [normSq_nonneg T.2]) (by linarith)
      have h2 : ‖T.2‖ < η₀ / 2 := by
        have : ‖T.2‖ ^ 2 < (η₀ / 2) ^ 2 := by
          rw [← normSq_eq_norm_sq]; nlinarith [sq_nonneg T.1.im]
        exact lt_of_pow_lt_pow_left₀ 2 (by linarith) this
      exact ⟨⟨lt_of_le_of_lt (abs_re_le_norm _) (by linarith),
        (abs_im_le_norm _).trans (by linarith)⟩,
        by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩
    · have htilt : radialTilt (η₀ / 2) (t ^ 2 + normSq (d : ℂ)) = Real.pi / 2 :=
        radialTilt_eq_pi_div_two (by linarith) (by rwa [normSq_ofReal, ← sq])
      have h1 : T.1.im = t := by
        simp only [hT, axisTurn, htilt, tiltedTurn, Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
      have h2 : ‖T.2‖ ≤ e / 2 := hv _ (by rw [h1]; nlinarith [sq_abs d, abs_nonneg d])
        (by linarith [abs_nonneg d])
      exact ⟨⟨lt_of_le_of_lt (abs_re_le_norm _) (by linarith),
        (abs_im_le_norm _).trans (by linarith [abs_nonneg d])⟩,
        by rw [h1]; linarith [ht.1], by rw [h1]; exact ht.2⟩
  refine ⟨hre, ?_, ?_, hbound.2⟩
  · show |1 / 2 + T.2.re - 1 / 2| < 1 / 4
    simpa using hbound.1.1
  · show |N + T.2.im - N| ≤ ε₀
    simpa using hbound.1.2

/-- The core before the walls. -/
theorem bandMap_core_of_le (hh : 0 < h) (he : 0 < e) (he1 : e < 1) (heh : e < h) {ζ : ℂ}
    (hζ : |ζ.im| ≤ 1 / 2 - e / 4) : bandMap j h N e (ζ, 0) =
      (⟨ζ.re, 1 + cornerArc e ζ.im⟩,
        ⟨N + Real.sin (turnAngle j ζ.re) * cornerRise e ζ.im,
          Real.cos (turnAngle j ζ.re) * cornerRise e ζ.im⟩) := by
  have hM : (0 : ℝ) < 1 / 2 - e / 4 := by linarith
  have hS : ∀ F : ℝ → ℝ, normalStrip (cornerRise e) F (deriv (cornerArc e)) (ζ, 0) =
      (⟨ζ.re, cornerRise e ζ.im⟩, (F ζ.im : ℂ)) := fun F => by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [normalStrip]
  rw [bandMap_eq_of_le hh he1, hS, axisTurn_real_of_small rfl]
  · refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [bandPlace]
  · rw [hS]
    have h1 : bandOffset e ζ.im ^ 2 ≤ (e / 4) ^ 2 := by
      rw [bandOffset, sq_le_sq, abs_mul, abs_neg, abs_of_pos (show 0 < e / 4 by linarith),
        abs_of_pos (show 0 < e / (4 * (1 / 2 - e / 4)) by positivity), div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      nlinarith [abs_cornerArc_le he he1 ζ.im]
    have h2 : cornerRise e ζ.im ^ 2 ≤ (e / 4) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_cornerRise_le he he1 hζ) 2
    show cornerRise e ζ.im ^ 2 + normSq (bandOffset e ζ.im : ℂ) ≤ h ^ 2 / 3
    rw [normSq_ofReal, ← sq]
    nlinarith

/-- The core in the flat part. -/
theorem bandMap_core_flat (hh : 0 < h) (he : 0 < e) (he1 : e < 1) (heh : e < h) {ζ : ℂ}
    (hζ : |ζ.im| ≤ 1 / 2 - e / 2) : bandMap j h N e (ζ, 0) = (ζ + I, (N : ℂ)) := by
  obtain ⟨ha, hr⟩ := cornerArc_of_abs_le he hζ
  rw [bandMap_core_of_le hh he he1 heh (hζ.trans (by linarith)), ha, hr]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [add_comm]

/-- **The core beyond the flat part** consists of turned points at offsets at most `e / 2`. -/
theorem bandMap_core_corner (hh : 0 < h) (he : 0 < e) (he1 : e < 1) (heh : e < h) {ζ : ℂ}
    (hζ : 1 / 2 - e / 2 ≤ |ζ.im|) : ∃ (n : ℤ) (t d : ℝ), t ∈ Icc 0 (|ζ.im| - (1 / 2 - e / 2)) ∧
      d ∈ Icc (-(e / 2)) (e / 2) ∧ bandMap j h N e (ζ, 0) =
        ((bandPlace (1 / 2) N (axisTurn j (radialTilt h) (⟨ζ.re, t⟩, (d : ℂ)))).1 + n * I,
          (bandPlace (1 / 2) N (axisTurn j (radialTilt h) (⟨ζ.re, t⟩, (d : ℂ)))).2) := by
  have hM : (0 : ℝ) < 1 / 2 - e / 4 := by linarith
  obtain ⟨n, d, hn, hd⟩ : ∃ (n : ℤ) (d : ℝ), d = cornerArc e ζ.im + 1 / 2 - n ∧
      d ∈ Icc (-(e / 2)) (e / 2) := by
    rcases le_abs'.1 hζ with h1 | h1
    · refine ⟨0, _, rfl, ?_⟩
      have := (cornerArc_mem he he1 (τ := -ζ.im) (by linarith)).1
      rw [cornerArc_neg] at this
      constructor <;> push_cast <;> linarith [this.1, this.2]
    · refine ⟨1, _, rfl, ?_⟩
      have := (cornerArc_mem he he1 h1).1
      constructor <;> push_cast <;> linarith [this.1, this.2]
  have hg : cornerRise e ζ.im ∈ Icc 0 (|ζ.im| - (1 / 2 - e / 2)) := by
    rcases le_abs'.1 hζ with h1 | h1
    · have := (cornerArc_mem he he1 (τ := -ζ.im) (by linarith)).2
      rw [cornerRise_neg] at this
      rwa [abs_of_nonpos (by linarith)]
    · rw [abs_of_nonneg (by linarith)]
      exact (cornerArc_mem he he1 h1).2
  refine ⟨n, cornerRise e ζ.im, d, hg, hd, ?_⟩
  rcases le_total |ζ.im| (1 / 2 - e / 4) with hs | hs
  · have htilt : radialTilt h (cornerRise e ζ.im ^ 2 + d ^ 2) = 0 := by
      refine radialTilt_eq_zero hh ?_
      have h1 : cornerRise e ζ.im ^ 2 ≤ (e / 4) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_cornerRise_le he he1 hs) 2
      have h2 : d ^ 2 ≤ (e / 2) ^ 2 := sq_le_sq' hd.1 hd.2
      nlinarith
    rw [bandMap_core_of_le hh he he1 heh hs, axisTurn_real_of_small htilt]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [bandPlace, hn]
    ring
  · have hfix : bandOffset e ζ.im = d ∧ bandHeight e ζ.im = 1 / 2 + n := by
      have hf : |cornerArc e ζ.im| = 1 / 2 - e / 4 := by
        rcases le_abs'.1 hs with h1 | h1
        · rw [← abs_neg, ← cornerArc_neg, (cornerArc_of_le he he1 (by linarith)).1,
            abs_of_pos hM]
        · rw [(cornerArc_of_le he he1 h1).1, abs_of_pos hM]
      have hM' : (1 / 2 - e / 4 : ℝ) ≠ 0 := hM.ne'
      rcases (abs_eq hM.le).1 hf with hf | hf
      · have : (n : ℝ) = 1 := by
          have h1 : (0 : ℝ) < n := by linarith [hd.2]
          have h2 : (n : ℝ) < 2 := by linarith [hd.1]
          have h1' : (0 : ℤ) < n := by exact_mod_cast h1
          have h2' : n < (2 : ℤ) := by exact_mod_cast h2
          exact_mod_cast (show n = 1 by omega)
        obtain ⟨hF, hy⟩ := bandOffset_bandHeight_of_straight he1 (σ := 1) (by rw [hf, one_mul])
        rw [hn, this, hF, hy, hf]
        constructor <;> ring
      · have : (n : ℝ) = 0 := by
          have h1 : (-1 : ℝ) < n := by linarith [hd.2]
          have h2 : (n : ℝ) < 1 := by linarith [hd.1]
          have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
          have h2' : n < (1 : ℤ) := by exact_mod_cast h2
          exact_mod_cast (show n = 0 by omega)
        obtain ⟨hF, hy⟩ := bandOffset_bandHeight_of_straight he1 (σ := -1) (by rw [hf]; ring)
        rw [hn, this, hF, hy, hf]
        constructor <;> ring
    have hS : normalStrip (cornerRise e) (bandOffset e) (deriv (cornerArc e)) (ζ, 0) =
        (⟨ζ.re, cornerRise e ζ.im⟩, (d : ℂ)) := by
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [normalStrip, hfix.1]
    simp only [bandMap, hS, hfix.2]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [bandPlace]
    ring

end DiscEmbedding
