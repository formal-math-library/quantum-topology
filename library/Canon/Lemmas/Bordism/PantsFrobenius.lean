/-
The Frobenius relation between the pair of pants and the reversed pair of pants.
-/
import Canon.Bordism.Glue
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.Bordism.PantsComm
import Canon.Lemmas.Bordism.PantsFrobeniusRight
import Canon.Lemmas.Bordism.PantsGluing
import Canon.Lemmas.Bordism.PlanarInversion
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Frobenius relation of the pair of pants

The pair of pants followed by the reversed pair of pants is a sphere with four holes, two
incoming and two outgoing circles.  This file realises it in the plane.

The reversed pair of pants has an *inverted* planar model, in which its incoming circle bounds a
hole and one of its outgoing circles is the outer circle: the radial inversion
`PlanarDomain.radialInversion` exchanges the outer circle of the standard pair of pants with one
of its holes and reverses the orientation.  The other hole is first made small and moved to
`1 / 2`, where the inversion is straightened by a diffeomorphism of the plane
(`PlaneDiffeo.exists_isOrientedDiffeo_eq_near`), so that the collar of the hole becomes the
mirror image of a polar collar.  The standard pair of pants then fits into the hole of the
inverted model.

The same sphere with four holes arises when the reversed pair of pants is put on the second of
two circles and the pair of pants on the first two of the three resulting circles: the inverted
model then sits in a hole of the standard pair of pants.  A diffeomorphism of the plane carries
one picture onto the other, which is the Frobenius relation; a field theory therefore attaches
a Frobenius algebra to the circle.

## Main results

* `PlanarDomain.exists_isOrientedDiffeo_radialInversion_reflect`: near `1 / 2`, the radial
  inversion after the reflection `z ↦ 1 - conj z` is induced by an orientation-preserving
  diffeomorphism of the plane with small support.
* `BordismB.exists_isPlanarEmbedding_copants_inverted`: the inverted model of the reversed pair
  of pants.
* `BordismB.IsGluing.exists_isPlanarEmbedding_pants_copants`: the planar model of a gluing of the
  pair of pants with the reversed pair of pants.
* `BordismB.IsGluing.equiv_of_pants_copants`: the Frobenius relation as an equivalence between
  gluings; the other side is the disc with three holes of
  `BordismB.IsGluing.exists_isPlanarEmbedding_whiskered_copants_pants`, and the two planar models
  are compared by `BordismB.equiv_of_planar_frobenius`.
* `BordismB.mk_pants_comp_mk_copants`, `BordismB.mk_pants_comp_mk_copants_eq_whiskerRight`: the
  two Frobenius relations as equations between morphisms of the monoidal bordism category.
-/

open Set Filter Function CategoryTheory MonoidalCategory
open scoped ContDiff Topology Manifold ComplexConjugate

noncomputable section

namespace PlanarDomain

open Metric

/-- The norm of a point of the closed disc of radius `r` about `1 / 2` lies between `1 / 2 - r`
and `1 / 2 + r`. -/
theorem norm_mem_of_norm_sub_half_le {b : ℂ} {r : ℝ} (h : ‖b - 1 / 2‖ ≤ r) :
    1 / 2 - r ≤ ‖b‖ ∧ ‖b‖ ≤ 1 / 2 + r := by
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h1 := norm_sub_norm_le b (1 / 2)
  have h3 := norm_sub_norm_le (1 / 2) b
  rw [norm_sub_rev] at h3
  rw [h2] at h1 h3
  constructor <;> linarith

/-- The radial inversion is an involution near `1 / 2`. -/
theorem radialInversion_radialInversion {b : ℂ} (h : ‖b - 1 / 2‖ ≤ 1 / 10) :
    radialInversion (radialInversion b) = b := by
  obtain ⟨h1, h2⟩ := norm_mem_of_norm_sub_half_le h
  have hρ : 0 < ‖b‖ := by linarith
  have e1 : radialInversion b = (((1 - ‖b‖) / ‖b‖ : ℝ) : ℂ) * b :=
    radialInversion_of_mid (by linarith) (by linarith)
  have hn : ‖radialInversion b‖ = 1 - ‖b‖ := by
    rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) hρ.le),
      div_mul_cancel₀ _ hρ.ne']
  have e2 : radialInversion (radialInversion b) =
      (((1 - ‖radialInversion b‖) / ‖radialInversion b‖ : ℝ) : ℂ) * radialInversion b :=
    radialInversion_of_mid (by rw [hn]; linarith) (by rw [hn]; linarith)
  rw [e2, hn, e1, ← mul_assoc, ← Complex.ofReal_mul]
  have e3 : (1 - (1 - ‖b‖)) / (1 - ‖b‖) * ((1 - ‖b‖) / ‖b‖) = 1 := by
    have : 1 - ‖b‖ ≠ 0 := by linarith
    field_simp
    ring
  rw [e3, Complex.ofReal_one, one_mul]

/-- Near `1 / 2` the radial inversion after the reflection `z ↦ 1 - conj z` is given by an
explicit formula. -/
theorem radialInversion_reflect {z : ℂ} (h : ‖z - 1 / 2‖ ≤ 1 / 5) :
    radialInversion (1 - conj z) = ((‖1 - conj z‖)⁻¹ - 1) • (1 - conj z) := by
  have e : (1 : ℂ) - conj z - 1 / 2 = -conj (z - 1 / 2) := by
    rw [map_sub, map_div₀, map_one, map_ofNat]
    ring
  have hu : ‖(1 : ℂ) - conj z - 1 / 2‖ ≤ 1 / 5 := by
    rw [e, norm_neg, RCLike.norm_conj]
    exact h
  obtain ⟨h1, h2⟩ := norm_mem_of_norm_sub_half_le hu
  have hρ : ‖(1 : ℂ) - conj z‖ ≠ 0 := by linarith
  rw [radialInversion_of_mid (by linarith) (by linarith), Complex.real_smul]
  congr 2
  field_simp

/-- The explicit formula is smooth near `1 / 2`. -/
theorem contDiffAt_reflect_invert {z : ℂ} (h : ‖z - 1 / 2‖ < 1 / 2) :
    ContDiffAt ℝ ∞ (fun z : ℂ => ((‖1 - conj z‖)⁻¹ - 1) • (1 - conj z)) z := by
  have e : (1 : ℂ) - conj z - 1 / 2 = -conj (z - 1 / 2) := by
    rw [map_sub, map_div₀, map_one, map_ofNat]
    ring
  have hu : ‖(1 : ℂ) - conj z - 1 / 2‖ ≤ ‖z - 1 / 2‖ := by
    rw [e, norm_neg, RCLike.norm_conj]
  obtain ⟨h1, h2⟩ := norm_mem_of_norm_sub_half_le hu
  have hne : (1 : ℂ) - conj z ≠ 0 := by
    rw [← norm_pos_iff]
    linarith
  have hL : ContDiffAt ℝ ∞ (fun z : ℂ => 1 - conj z) z :=
    contDiffAt_const.sub Complex.conjCLE.contDiff.contDiffAt
  exact ((hL.norm ℝ hne).inv (norm_ne_zero_iff.2 hne) |>.sub contDiffAt_const).smul hL

/-- The explicit formula is tangent to the identity at `1 / 2`. -/
theorem hasFDerivAt_reflect_invert :
    HasFDerivAt (fun z : ℂ => ((‖1 - conj z‖)⁻¹ - 1) • (1 - conj z))
      (ContinuousLinearMap.id ℝ ℂ) (1 / 2) := by
  have hL : HasFDerivAt (fun z : ℂ => 1 - conj z) (-(Complex.conjCLE : ℂ →L[ℝ] ℂ)) (1 / 2 : ℂ) :=
    (Complex.conjCLE.hasFDerivAt).const_sub 1
  have hu : (1 : ℂ) - conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
    norm_num
  have hn : ‖(1 : ℂ) - conj (1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [hu]
    norm_num
  have hN := hL.norm_sq.sqrt (by rw [hn]; norm_num)
  have hfun : (fun z : ℂ => Real.sqrt (‖1 - conj z‖ ^ 2)) = fun z : ℂ => ‖1 - conj z‖ :=
    funext fun z => Real.sqrt_sq (norm_nonneg _)
  rw [hfun] at hN
  have hI := (hasDerivAt_inv (x := ‖(1 : ℂ) - conj (1 / 2 : ℂ)‖)
    (by rw [hn]; norm_num)).comp_hasFDerivAt (1 / 2 : ℂ) hN
  refine ((hI.sub_const 1).smul hL).congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hs : Real.sqrt ((1 / 2 : ℝ) ^ 2) = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hin : ∀ k : ℂ, (innerSL ℝ (1 / 2 : ℂ)) k = 1 / 2 * k.re := fun k => by
    rw [innerSL_apply_apply, Complex.inner]
    simp
    ring
  have e4 : ((2 : ℂ) ^ 2) = ((4 : ℝ) : ℂ) := by
    push_cast
    norm_num
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    ContinuousLinearMap.comp_apply, hu, Function.comp_apply, h2, hs, hin,
    ContinuousLinearMap.id_apply]
  apply Complex.ext
  · simp
    rw [e4, Complex.ofReal_re]
    ring
  · simp
    rw [e4, Complex.ofReal_im]
    ring

/-- **Straightening the radial inversion.**  Near `1 / 2` the radial inversion after the
reflection `z ↦ 1 - conj z` agrees with an orientation-preserving diffeomorphism of the plane
supported in a small disc about `1 / 2`. -/
theorem exists_isOrientedDiffeo_radialInversion_reflect :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 20 ∧ ∃ G : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo G ∧
      (∀ z : ℂ, ‖z - 1 / 2‖ ≤ δ → G z = radialInversion (1 - conj z)) ∧
      ∀ z : ℂ, 2 * δ ≤ ‖z - 1 / 2‖ → G z = z := by
  have hev : (fun z : ℂ => radialInversion (1 - conj z)) =ᶠ[𝓝 (1 / 2 : ℂ)]
      fun z : ℂ => ((‖1 - conj z‖)⁻¹ - 1) • (1 - conj z) := by
    filter_upwards [ball_mem_nhds (1 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 5)] with z hz
    exact radialInversion_reflect (by rw [← dist_eq_norm]; exact (mem_ball.1 hz).le)
  have hH : ∀ᶠ z in 𝓝 (1 / 2 : ℂ),
      ContDiffAt ℝ ∞ (fun z : ℂ => radialInversion (1 - conj z)) z := by
    filter_upwards [hev.eventuallyEq_nhds,
      ball_mem_nhds (1 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz hz'
    have hz'' : ‖z - 1 / 2‖ < 1 / 2 := by
      rw [← dist_eq_norm]
      exact mem_ball.1 hz'
    exact (contDiffAt_reflect_invert hz'').congr_of_eventuallyEq hz
  have ha : radialInversion (1 - conj (1 / 2 : ℂ)) = 1 / 2 := by
    have hu : (1 : ℂ) - conj (1 / 2 : ℂ) = 1 / 2 := by
      rw [map_div₀, map_one, map_ofNat]
      norm_num
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hu, radialInversion_of_mid (by rw [h2]; norm_num) (by rw [h2]; norm_num), h2]
    norm_num
  have hd : fderiv ℝ (fun z : ℂ => radialInversion (1 - conj z)) (1 / 2) =
      ContinuousLinearMap.id ℝ ℂ := by
    rw [hev.fderiv_eq]
    exact hasFDerivAt_reflect_invert.fderiv
  obtain ⟨δ, hδ, hδε, G, hG, hG1, hG2⟩ :=
    PlaneDiffeo.exists_isOrientedDiffeo_eq_near hH ha hd (ε := 1 / 20) (by norm_num)
  exact ⟨δ, hδ, hδε, G, hG, fun z hz => hG1 z (by rwa [dist_eq_norm]),
    fun z hz => hG2 z (by rwa [dist_eq_norm])⟩

/-- The radial inversion carries the round annulus between the radii `1 / 12` and `1` minus
the image of a set `B` on which it is an involution onto the annulus minus `B`. -/
theorem image_radialInversion_sdiff {B : Set ℂ} (hB : B ⊆ {z : ℂ | 1 / 12 ≤ ‖z‖ ∧ ‖z‖ ≤ 1})
    (hinv : ∀ b ∈ B, radialInversion (radialInversion b) = b) :
    radialInversion '' (closedBall 0 1 \ (ball 0 (1 / 12) ∪ radialInversion '' B)) =
      closedBall 0 1 \ (ball 0 (1 / 12) ∪ B) := by
  have hmem : ∀ (T : Set ℂ) (z : ℂ), z ∈ closedBall (0 : ℂ) 1 \ (ball 0 (1 / 12) ∪ T) ↔
      z ∈ {z : ℂ | 1 / 12 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ∧ z ∉ T := by
    intro T z
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_union, mem_ball_zero_iff, not_or,
      not_lt, Set.mem_ofPred_eq]
    tauto
  ext y
  rw [hmem]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [hmem] at hz
    refine ⟨bijOn_radialInversion.mapsTo hz.1, fun hb => hz.2 ⟨_, hb, ?_⟩⟩
    exact bijOn_radialInversion.injOn (bijOn_radialInversion.mapsTo (hB hb)) hz.1 (hinv _ hb)
  · rintro ⟨hy, hyB⟩
    obtain ⟨z, hz, rfl⟩ := bijOn_radialInversion.surjOn hy
    refine ⟨z, (hmem _ _).2 ⟨hz, ?_⟩, rfl⟩
    rintro ⟨b, hb, rfl⟩
    exact hyB (by rw [hinv b hb]; exact hb)


/-- The reflection `z ↦ 1 - conj z` preserves every disc about `1 / 2`. -/
theorem image_reflect_ball (r : ℝ) :
    (fun z : ℂ => 1 - conj z) '' ball (1 / 2) r = ball (1 / 2) r := by
  have e : ∀ z : ℂ, (1 : ℂ) - conj z - 1 / 2 = -conj (z - 1 / 2) := fun z => by
    rw [map_sub, map_div₀, map_one, map_ofNat]
    ring
  have hn : ∀ z : ℂ, ‖(1 : ℂ) - conj z - 1 / 2‖ = ‖z - 1 / 2‖ := fun z => by
    rw [e, norm_neg, RCLike.norm_conj]
  ext y
  simp only [mem_image, mem_ball, dist_eq_norm]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [hn]
  · intro hy
    refine ⟨1 - conj y, by rwa [hn], ?_⟩
    rw [map_sub, map_one, Complex.conj_conj]
    ring


/-- **Filling the first hole of the inverted copants.**  The standard pair of pants scaled by
`1 / 12`, together with the closed unit disc minus the open discs of radius `1 / 12` about `0`
and `1 / 2`, make up the closed unit disc minus the open discs of radius `1 / 144` about
`-1 / 48` and `1 / 48` and of radius `1 / 12` about `1 / 2`. -/
theorem image_pants_union_eq :
    (fun z : ℂ => 0 + z / 12) '' {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} ∪
        Metric.closedBall 0 1 \ (Metric.ball 0 (1 / 12) ∪ Metric.ball (1 / 2) (1 / 12)) =
      Metric.closedBall 0 1 \ (Metric.ball (-1 / 48) (1 / 144) ∪
        (Metric.ball (1 / 48) (1 / 144) ∪ Metric.ball (1 / 2) (1 / 12))) := by
  have hn : ∀ w : ℂ, ‖12 * w‖ = 12 * ‖w‖ := fun w => by
    rw [norm_mul]
    norm_num
  have hn1 : ∀ z : ℂ, ‖12 * z + 1 / 4‖ = 12 * ‖z - (-1 / 48)‖ := fun z => by
    rw [← hn]
    congr 1
    ring
  have hn2 : ∀ z : ℂ, ‖12 * z - 1 / 4‖ = 12 * ‖z - 1 / 48‖ := fun z => by
    rw [← hn]
    congr 1
    ring
  have h48 : ‖(1 / 48 : ℂ)‖ = 1 / 48 := by norm_num
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have ha : ∀ z : ℂ, ‖z‖ ≤ ‖z - (-1 / 48)‖ + 1 / 48 := fun z => by
    have h := norm_sub_le (z - (-1 / 48)) (1 / 48 : ℂ)
    have e : z - (-1 / 48) - 1 / 48 = z := by ring
    rwa [e, h48] at h
  have hb : ∀ z : ℂ, ‖z‖ ≤ ‖z - 1 / 48‖ + 1 / 48 := fun z => by
    have h := norm_add_le (z - 1 / 48) (1 / 48 : ℂ)
    rwa [sub_add_cancel, h48] at h
  have hc : ∀ z : ℂ, 1 / 2 ≤ ‖z - 1 / 2‖ + ‖z‖ := fun z => by
    have h := norm_sub_le z (z - 1 / 2)
    have e : z - (z - 1 / 2) = 1 / 2 := by ring
    rw [e, h2] at h
    linarith
  ext z
  simp only [mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, mem_image_add_div_twelve,
    Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm, sub_zero, hn, hn1, hn2, not_or, not_lt]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨by linarith, by linarith, by linarith, by linarith [hc z]⟩
    · exact ⟨h1, by linarith [ha z], by linarith [hb z], h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases h : ‖z‖ ≤ 1 / 12
    · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    · exact Or.inr ⟨h1, (not_le.1 h).le, h4⟩


end PlanarDomain

namespace PlaneDiffeo

/-- A homeomorphism of the plane which is the affine map `z ↦ b + c (z - a)`, `c > 0`, on the
closed disc of radius `r` about `a` carries the open disc of radius `ρ ≤ r` about `a` onto the
open disc of radius `c ρ` about `b`. -/
theorem image_ball_of_dilation {F : ℂ ≃ₜ ℂ} {a b : ℂ} {c r ρ : ℝ} (hc : 0 < c)
    (hF : ∀ z : ℂ, ‖z - a‖ ≤ r → F z = b + (c : ℂ) * (z - a)) (hρ : ρ ≤ r) :
    F '' Metric.ball a ρ = Metric.ball b (c * ρ) := by
  have hcn : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [hF w (hw.le.trans hρ), Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hcn]
    exact mul_lt_mul_of_pos_left hw hc
  · intro hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hw : ‖a + (z - b) / (c : ℂ) - a‖ < ρ := by
      rw [add_sub_cancel_left, norm_div, hcn, div_lt_iff₀ hc, mul_comm]
      exact hz
    refine ⟨a + (z - b) / (c : ℂ), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      exact hw
    · rw [hF _ (hw.le.trans hρ), add_sub_cancel_left, mul_div_cancel₀ _ hc0]
      ring

/-- **Centring one disc and shrinking another.**  For `0 < c ≤ 3 / 10` there is an
orientation-preserving diffeomorphism of the plane which translates the closed disc of radius
`1 / 8` about `-1 / 4` onto the one about `0`, is the affine map `z ↦ 1 / 2 + c (z - 1 / 4)` on
the closed disc of radius `1 / 8` about `1 / 4`, and is the identity outside the disc of radius
`9 / 10` about the origin. -/
theorem exists_isOrientedDiffeo_centre_shrink {c : ℝ} (hc : 0 < c) (hc' : c ≤ 3 / 10) :
    ∃ F : ℂ ≃ₜ ℂ, IsOrientedDiffeo F ∧
      (∀ z : ℂ, ‖z - (-1 / 4)‖ ≤ 1 / 8 → F z = z + 1 / 4) ∧
      (∀ z : ℂ, ‖z - 1 / 4‖ ≤ 1 / 8 → F z = 1 / 2 + (c : ℂ) * (z - 1 / 4)) ∧
      ∀ z : ℂ, 9 / 10 ≤ ‖z‖ → F z = z := by
  obtain ⟨D, hD, hDs, hDo⟩ := exists_isOrientedDiffeo_dilation (1 / 4 : ℂ) (c := c)
    (ρ := 1 / 8) (R := 1 / 6) hc (by norm_num) (by norm_num) (by linarith)
  obtain ⟨F₂, h₂, h₂t, h₂l, h₂r, -, h₂o⟩ := exists_isOrientedDiffeo_translate_re (1 / 4 : ℂ)
    (1 / 4 : ℂ) (by norm_num) (by norm_num) (r := 1 / 20) (R := 1 / 16) (lo := 1 / 4)
    (hi := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨F₁, h₁, h₁t, h₁l, h₁r, -, h₁o⟩ := exists_isOrientedDiffeo_translate_re (-1 / 4 : ℂ)
    (1 / 4 : ℂ) (by norm_num) (by norm_num) (r := 1 / 8) (R := 1 / 6) (lo := -1 / 4)
    (hi := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hre : ∀ (z a : ℂ) (ρ : ℝ), ‖z - a‖ ≤ ρ → a.re - ρ ≤ z.re ∧ z.re ≤ a.re + ρ :=
    fun z a ρ hz => by
      have h := abs_le.1 ((Complex.abs_re_le_norm (z - a)).trans hz)
      rw [Complex.sub_re] at h
      constructor <;> linarith [h.1, h.2]
  refine ⟨D.trans (F₂.trans F₁), hD.trans (h₂.trans h₁), ?_, ?_, ?_⟩
  · intro z hz
    have hb := hre z _ _ hz
    norm_num at hb
    have e0 : D z = z := hDo z (by
      rw [dist_eq_norm]
      have h := norm_sub_le_norm_sub_add_norm_sub (-1 / 4 : ℂ) z (1 / 4)
      rw [norm_sub_rev (-1 / 4 : ℂ) z] at h
      have h4 : ‖(-1 / 4 : ℂ) - 1 / 4‖ = 1 / 2 := by norm_num
      linarith)
    have e2 : F₂ z = z := h₂l z (by linarith [hb.2])
    have e1 : F₁ z = z + 1 / 4 := h₁t z hz
    change F₁ (F₂ (D z)) = _
    rw [e0, e2, e1]
  · intro z hz
    have e0 : D z = 1 / 4 + (c : ℂ) * (z - 1 / 4) := by
      rw [hDs z (by rw [dist_eq_norm]; exact hz), Complex.real_smul]
    have hw : ‖(c : ℂ) * (z - 1 / 4)‖ ≤ 1 / 20 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      nlinarith [norm_nonneg (z - 1 / 4)]
    have hwre := abs_le.1 ((Complex.abs_re_le_norm _).trans hw)
    have e2 : F₂ (1 / 4 + (c : ℂ) * (z - 1 / 4)) = 1 / 2 + (c : ℂ) * (z - 1 / 4) := by
      rw [h₂t _ (by rw [add_sub_cancel_left]; exact hw)]
      ring
    have hre' : (1 / 2 + (c : ℂ) * (z - 1 / 4)).re = 1 / 2 + ((c : ℂ) * (z - 1 / 4)).re := by
      rw [Complex.add_re]
      norm_num
    have e1 : F₁ (1 / 2 + (c : ℂ) * (z - 1 / 4)) = 1 / 2 + (c : ℂ) * (z - 1 / 4) := h₁r _ (by
      rw [hre']
      linarith [hwre.1])
    change F₁ (F₂ (D z)) = _
    rw [e0, e2, e1]
  · intro z hz
    have e0 : D z = z := hDo z (by
      rw [dist_eq_norm]
      have h := norm_sub_norm_le z (1 / 4)
      have h2 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      linarith)
    have e2 : F₂ z = z := h₂o z (by
      have : max (-(1 / 4 : ℝ)) (1 / 2) = 1 / 2 := max_eq_right (by norm_num)
      rw [this]
      linarith)
    have e1 : F₁ z = z := h₁o z (by
      have : max (-(-1 / 4 : ℝ)) 0 = 1 / 4 := by
        rw [max_eq_left (by norm_num)]
        norm_num
      rw [this]
      linarith)
    change F₁ (F₂ (D z)) = _
    rw [e0, e2, e1]

end PlaneDiffeo

namespace BordismB

open PlanarDomain ClosedOrientedManifold Metric

/-- **The inverted model of the reversed pair of pants.**  The reversed pair of pants has a
planar embedding onto the closed unit disc minus the open discs of radius `1 / 12` about `0` and
`1 / 2`, in which the circle about `0` bounds the incoming end with its polar collar, the unit
circle is the first outgoing circle with its reflected polar collar, and the circle about `1 / 2`
is the second outgoing circle, with the mirror image of the polar collar. -/
theorem exists_isPlanarEmbedding_copants_inverted :
    ∃ ι' : copants.carrier → ℂ, copants.IsPlanarEmbedding ι' ∧
      range ι' = closedBall 0 1 \ (ball 0 (1 / 12) ∪ ball (1 / 2) (1 / 12)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 < ε →
        ι' (copants.inCollar p) = polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 < ε →
        ι' (copants.outCollar (p.1, Sum.inl p.2)) =
          polar 0 1 (-Manifold.halfLineCoord p.1, p.2)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 < ε →
        ι' (copants.outCollar (p.1, Sum.inr p.2)) =
          1 / 2 - conj (polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2)) := by
  obtain ⟨ιp, hp⟩ := pants_spec
  obtain ⟨δ, hδ, hδ', G₂, hG₂, hG₂s, hG₂f⟩ := exists_isOrientedDiffeo_radialInversion_reflect
  obtain ⟨G₁, hG₁, hG₁l, hG₁r, hG₁o⟩ :=
    PlaneDiffeo.exists_isOrientedDiffeo_centre_shrink (c := 6 * δ) (by positivity) (by linarith)
  have hc₃ : (6 * δ)⁻¹ * (3 / 4 * δ) = 1 / 8 := by
    field_simp
    norm_num
  obtain ⟨G₃, hG₃, hG₃d, hG₃f⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation (1 / 2 : ℂ)
    (c := (6 * δ)⁻¹) (ρ := 3 / 4 * δ) (R := 1 / 5) (by positivity) (by positivity) (by linarith)
    (by rw [hc₃]; norm_num)
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  -- distance to `1 / 2` from the norm
  have hfar : ∀ z : ℂ, |‖z‖ - 1 / 2| ≤ ‖z - 1 / 2‖ := fun z => by
    have h := abs_norm_sub_norm_le z (1 / 2)
    rwa [h2] at h
  have hG₂o : ∀ z : ℂ, 9 / 10 ≤ ‖z‖ → G₂ z = z := fun z hz => hG₂f z (by
    have h := (le_abs_self _).trans (hfar z)
    linarith)
  have hG₂i : ∀ z : ℂ, ‖z‖ ≤ 1 / 8 → G₂ z = z := fun z hz => hG₂f z (by
    have h := (neg_le_abs _).trans (hfar z)
    linarith)
  have hG₃o : ∀ z : ℂ, 9 / 10 ≤ ‖z‖ → G₃ z = z := fun z hz => hG₃f z (by
    rw [dist_eq_norm]
    have h := (le_abs_self _).trans (hfar z)
    linarith)
  have hG₃i : ∀ z : ℂ, ‖z‖ ≤ 1 / 8 → G₃ z = z := fun z hz => hG₃f z (by
    rw [dist_eq_norm]
    have h := (neg_le_abs _).trans (hfar z)
    linarith)
  have hG₃s : ∀ z : ℂ, ‖z - 1 / 2‖ ≤ 3 / 4 * δ →
      G₃ z = 1 / 2 + (((6 * δ)⁻¹ : ℝ) : ℂ) * (z - 1 / 2) := fun z hz => by
    rw [hG₃d z (by rw [dist_eq_norm]; exact hz), Complex.real_smul]
  -- the images
  have hpU : range ιp = closedBall 0 1 \ (ball (-1 / 4) (1 / 12) ∪ ball (1 / 4) (1 / 12)) := by
    rw [hp.2.1]
    ext z
    have e : z - -1 / 4 = z + 1 / 4 := by ring
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_closedBall_zero_iff, mem_union,
      Metric.mem_ball, dist_eq_norm, not_or, not_lt, e]
  have hr₁ : G₁ '' range ιp = closedBall 0 1 \ (ball 0 (1 / 12) ∪ ball (1 / 2) (δ / 2)) := by
    have e1 : (-1 / 4 + 1 / 4 : ℂ) = 0 := by norm_num
    have e2 : 6 * δ * (1 / 12) = δ / 2 := by ring
    rw [hpU, Set.image_sdiff G₁.injective,
      PlaneDiffeo.image_closedBall_of_fix (R := 9 / 10) (by norm_num) hG₁o, image_union,
      PlaneDiffeo.image_ball_of_translate hG₁l (by norm_num),
      PlaneDiffeo.image_ball_of_dilation (by positivity) hG₁r (by norm_num), e1, e2]
  have hG₂B : G₂ '' ball (1 / 2) (δ / 2) = radialInversion '' ball (1 / 2) (δ / 2) := by
    have h1 : G₂ '' ball (1 / 2) (δ / 2) =
        (fun z : ℂ => radialInversion (1 - conj z)) '' ball (1 / 2) (δ / 2) :=
      image_congr fun z hz => hG₂s z (by
        rw [mem_ball, dist_eq_norm] at hz
        linarith)
    rw [h1]
    exact (image_image radialInversion (fun z : ℂ => 1 - conj z) _).symm.trans
      (by rw [image_reflect_ball])
  have hr₂ : G₂ '' (G₁ '' range ιp) =
      closedBall 0 1 \ (ball 0 (1 / 12) ∪ radialInversion '' ball (1 / 2) (δ / 2)) := by
    have h0 : ∀ z : ℂ, ‖z - 0‖ ≤ 1 / 8 → G₂ z = z + 0 := fun z hz => by
      rw [sub_zero] at hz
      rw [add_zero, hG₂i z hz]
    rw [hr₁, Set.image_sdiff G₂.injective,
      PlaneDiffeo.image_closedBall_of_fix (R := 9 / 10) (by norm_num) hG₂o, image_union,
      PlaneDiffeo.image_ball_of_translate h0 (by norm_num), hG₂B, add_zero]
  have hBsub : ball (1 / 2 : ℂ) (δ / 2) ⊆ {z : ℂ | 1 / 12 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    obtain ⟨h1, h2⟩ := norm_mem_of_norm_sub_half_le hz.le
    exact ⟨by linarith, by linarith⟩
  have hr₃ : radialInversion '' (G₂ '' (G₁ '' range ιp)) =
      closedBall 0 1 \ (ball 0 (1 / 12) ∪ ball (1 / 2) (δ / 2)) := by
    rw [hr₂]
    exact image_radialInversion_sdiff hBsub fun b hb => radialInversion_radialInversion (by
      rw [mem_ball, dist_eq_norm] at hb
      linarith)
  have hr₄ : G₃ '' (radialInversion '' (G₂ '' (G₁ '' range ιp))) =
      closedBall 0 1 \ (ball 0 (1 / 12) ∪ ball (1 / 2) (1 / 12)) := by
    have h0 : ∀ z : ℂ, ‖z - 0‖ ≤ 1 / 8 → G₃ z = z + 0 := fun z hz => by
      rw [sub_zero] at hz
      rw [add_zero, hG₃i z hz]
    have e : (6 * δ)⁻¹ * (δ / 2) = 1 / 12 := by
      field_simp
      norm_num
    rw [hr₃, Set.image_sdiff G₃.injective,
      PlaneDiffeo.image_closedBall_of_fix (R := 9 / 10) (by norm_num) hG₃o, image_union,
      PlaneDiffeo.image_ball_of_translate h0 (by norm_num),
      PlaneDiffeo.image_ball_of_dilation (by positivity) hG₃s (by linarith), add_zero, e]
  have hrange : range (fun x => G₃ (radialInversion (G₂ (G₁ (ιp x))))) =
      G₃ '' (radialInversion '' (G₂ '' (G₁ '' range ιp))) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _
        (mem_image_of_mem _ (mem_range_self x))))
    · rintro ⟨_, ⟨_, ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
  -- the embedding
  have hemb₂ : pants.IsPlanarEmbedding (fun x => G₂ (G₁ (ιp x))) :=
    (hp.1.comp_isOrientedDiffeo hG₁).comp_isOrientedDiffeo hG₂
  have hann : ∀ x, 1 / 12 ≤ ‖G₂ (G₁ (ιp x))‖ ∧ ‖G₂ (G₁ (ιp x))‖ ≤ 1 := fun x => by
    have hx : G₂ (G₁ (ιp x)) ∈ G₂ '' (G₁ '' range ιp) :=
      mem_image_of_mem _ (mem_image_of_mem _ (mem_range_self x))
    rw [hr₂] at hx
    have h1 := hx.1
    have h2 := hx.2
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_union, not_or, mem_ball_zero_iff, not_lt] at h2
    exact ⟨h2.1, h1⟩
  have hemb : copants.IsPlanarEmbedding (fun x => G₃ (radialInversion (G₂ (G₁ (ιp x))))) :=
    (hemb₂.reverse_radialInversion hann).comp_isOrientedDiffeo hG₃
  refine ⟨fun x => G₃ (radialInversion (G₂ (G₁ (ιp x)))), hemb, hrange.trans hr₄, ?_, ?_, ?_⟩
  · obtain ⟨ε, hε, hκ⟩ := exists_forall_lt_kappa_neg (c := 9 / 10) (by norm_num)
    refine ⟨ε, hε, fun p hp' => ?_⟩
    change G₃ (radialInversion (G₂ (G₁ (ιp (pants.outCollar p))))) = _
    rw [hp.outCollar_eq_polar p]
    have hk := hκ _ (Manifold.halfLineCoord_nonneg p.1) hp'
    have hk1 : kappa (-Manifold.halfLineCoord p.1) ≤ 1 :=
      kappa_le_one_iff.2 (by linarith [Manifold.halfLineCoord_nonneg p.1])
    have hqn : ‖polar 0 1 (-Manifold.halfLineCoord p.1, p.2)‖ =
        kappa (-Manifold.halfLineCoord p.1) := by
      rw [← sub_zero (polar 0 1 (-Manifold.halfLineCoord p.1, p.2)), norm_polar_sub 0 one_pos,
        one_mul]
    rw [hG₁o _ (by rw [hqn]; exact hk.le), hG₂o _ (by rw [hqn]; exact hk.le),
      radialInversion_of_ge (by rw [hqn]; exact hk.le) (by rw [hqn]; exact hk1), hqn]
    have e : (((2 - kappa (-Manifold.halfLineCoord p.1)) / 12 /
        kappa (-Manifold.halfLineCoord p.1) : ℝ) : ℂ) *
          polar 0 1 (-Manifold.halfLineCoord p.1, p.2) =
        polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2) := by
      have er : (2 - kappa (-Manifold.halfLineCoord p.1)) / 12 /
          kappa (-Manifold.halfLineCoord p.1) * (1 * kappa (-Manifold.halfLineCoord p.1)) =
          1 / 12 * kappa (Manifold.halfLineCoord p.1) := by
        have hne : kappa (-Manifold.halfLineCoord p.1) ≠ 0 := by linarith
        rw [one_mul, div_mul_cancel₀ _ hne, kappa_neg]
        ring
      simp only [polar, zero_add]
      rw [← mul_assoc, ← Complex.ofReal_mul, er]
    rw [e]
    refine hG₃i _ ?_
    rw [← sub_zero (polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2)),
      norm_polar_sub 0 (by norm_num)]
    linarith [kappa_lt (Manifold.halfLineCoord p.1)]
  · obtain ⟨ε, hε, hκ⟩ := exists_forall_lt_kappa_neg (c := 49 / 50) (by norm_num)
    refine ⟨ε, hε, fun p hp' => ?_⟩
    change G₃ (radialInversion (G₂ (G₁ (ιp (pants.inCollar (p.1, Sum.inl p.2)))))) = _
    rw [hp.inCollar_inl_eq_polar p]
    have hk := hκ _ (Manifold.halfLineCoord_nonneg p.1) hp'
    have hk1 : 1 ≤ kappa (Manifold.halfLineCoord p.1) :=
      one_le_kappa_iff.2 (Manifold.halfLineCoord_nonneg p.1)
    have hk2 := kappa_neg (Manifold.halfLineCoord p.1)
    have e1 : G₁ (polar (-1 / 4) (1 / 12) (Manifold.halfLineCoord p.1, p.2)) =
        polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2) := by
      rw [hG₁l _ (by
        rw [norm_polar_sub _ (by norm_num)]
        linarith [kappa_lt (Manifold.halfLineCoord p.1)])]
      simp only [polar]
      ring
    have hqn : ‖polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2)‖ =
        1 / 12 * kappa (Manifold.halfLineCoord p.1) := by
      rw [← sub_zero (polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2)),
        norm_polar_sub 0 (by norm_num)]
    have e2 : G₂ (polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2)) =
        polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2) :=
      hG₂i _ (by rw [hqn]; linarith [kappa_lt (Manifold.halfLineCoord p.1)])
    have e3 : radialInversion (polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2)) =
        polar 0 1 (-Manifold.halfLineCoord p.1, p.2) := by
      rw [radialInversion_of_le (by rw [hqn]; linarith) (by rw [hqn]; linarith), hqn]
      have er : (2 - 12 * (1 / 12 * kappa (Manifold.halfLineCoord p.1))) /
          (1 / 12 * kappa (Manifold.halfLineCoord p.1)) *
            (1 / 12 * kappa (Manifold.halfLineCoord p.1)) =
          1 * kappa (-Manifold.halfLineCoord p.1) := by
        have hne : 1 / 12 * kappa (Manifold.halfLineCoord p.1) ≠ 0 := by linarith
        rw [div_mul_cancel₀ _ hne, hk2]
        ring
      simp only [polar, zero_add]
      rw [← mul_assoc, ← Complex.ofReal_mul, er]
    rw [e1, e2, e3]
    refine hG₃o _ ?_
    rw [← sub_zero (polar 0 1 (-Manifold.halfLineCoord p.1, p.2)), norm_polar_sub 0 one_pos,
      one_mul]
    linarith
  · refine ⟨1, one_pos, fun p _ => ?_⟩
    change G₃ (radialInversion (G₂ (G₁ (ιp (pants.inCollar (p.1, Sum.inr p.2)))))) = _
    rw [hp.inCollar_inr_eq_polar p]
    have hkt := kappa_lt (Manifold.halfLineCoord p.1)
    have hkp := kappa_pos (Manifold.halfLineCoord p.1)
    have e1 : G₁ (polar (1 / 4) (1 / 12) (Manifold.halfLineCoord p.1, p.2)) =
        1 / 2 + ((δ / 2 * kappa (Manifold.halfLineCoord p.1) : ℝ) : ℂ) * (p.2 : ℂ) := by
      rw [hG₁r _ (by rw [norm_polar_sub _ (by norm_num)]; linarith), polar_sub]
      push_cast
      ring
    have hcn : ‖((δ / 2 * kappa (Manifold.halfLineCoord p.1) : ℝ) : ℂ) * (p.2 : ℂ)‖ =
        δ / 2 * kappa (Manifold.halfLineCoord p.1) := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (by positivity)]
    have hle : δ / 2 * kappa (Manifold.halfLineCoord p.1) ≤ 3 / 4 * δ := by nlinarith
    have e2 : G₂ (1 / 2 + ((δ / 2 * kappa (Manifold.halfLineCoord p.1) : ℝ) : ℂ) * (p.2 : ℂ)) =
        radialInversion (1 - conj (1 / 2 +
          ((δ / 2 * kappa (Manifold.halfLineCoord p.1) : ℝ) : ℂ) * (p.2 : ℂ))) :=
      hG₂s _ (by rw [add_sub_cancel_left, hcn]; linarith)
    have hL : (1 : ℂ) - conj (1 / 2 +
        ((δ / 2 * kappa (Manifold.halfLineCoord p.1) : ℝ) : ℂ) * (p.2 : ℂ)) =
        1 / 2 - ((δ / 2 * kappa (Manifold.halfLineCoord p.1) : ℝ) : ℂ) * conj (p.2 : ℂ) := by
      rw [map_add, map_mul, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
      ring
    have hLn : ‖(1 : ℂ) / 2 - ((δ / 2 * kappa (Manifold.halfLineCoord p.1) : ℝ) : ℂ) *
        conj (p.2 : ℂ) - 1 / 2‖ = δ / 2 * kappa (Manifold.halfLineCoord p.1) := by
      rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, RCLike.norm_conj,
        Circle.norm_coe, mul_one, Real.norm_of_nonneg (by positivity)]
    rw [e1, e2, hL, radialInversion_radialInversion (by rw [hLn]; linarith),
      hG₃s _ (by rw [hLn]; exact hle), sub_sub_cancel_left]
    simp only [polar, zero_add, map_mul, Complex.conj_ofReal]
    have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    push_cast
    field_simp
    ring


/-- **The pair of pants followed by the reversed pair of pants, in the plane.**  Given an
inverted planar model of the reversed pair of pants, every gluing of the pair of pants with the
reversed pair of pants has a planar embedding onto the closed unit disc minus the open discs of
radius `1 / 144` about `-1 / 48` and `1 / 48`, which bound the two incoming circles, and of
radius `1 / 12` about `1 / 2`, which bounds the second outgoing circle; the unit circle is the
first outgoing circle. -/
theorem IsGluing.exists_isPlanarEmbedding_pants_copants
    {X : BordismB (circle.sum circle) (circle.sum circle)}
    {j₁ : pants.carrier → X.carrier} {j₂ : copants.carrier → X.carrier}
    (h : IsGluing pants copants X j₁ j₂)
    {ι' : copants.carrier → ℂ} (hι' : copants.IsPlanarEmbedding ι')
    (hr' : range ι' =
      Metric.closedBall 0 1 \ (Metric.ball 0 (1 / 12) ∪ Metric.ball (1 / 2) (1 / 12)))
    (hin' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle,
      Manifold.halfLineCoord p.1 < ε →
        ι' (copants.inCollar p) = polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2))
    (hout₁' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle,
      Manifold.halfLineCoord p.1 < ε →
        ι' (copants.outCollar (p.1, Sum.inl p.2)) =
          polar 0 1 (-Manifold.halfLineCoord p.1, p.2))
    (hout₂' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle,
      Manifold.halfLineCoord p.1 < ε →
        ι' (copants.outCollar (p.1, Sum.inr p.2)) =
          1 / 2 - conj (polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2))) :
    ∃ ι : X.carrier → ℂ, X.IsPlanarEmbedding ι ∧
      range ι = Metric.closedBall 0 1 \ (Metric.ball (-1 / 48) (1 / 144) ∪
        (Metric.ball (1 / 48) (1 / 144) ∪ Metric.ball (1 / 2) (1 / 12))) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 < ε →
        ι (X.inCollar (p.1, Sum.inl p.2)) =
          polar (-1 / 48) (1 / 144) (Manifold.halfLineCoord p.1, p.2)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 < ε →
        ι (X.inCollar (p.1, Sum.inr p.2)) =
          polar (1 / 48) (1 / 144) (Manifold.halfLineCoord p.1, p.2)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 < ε →
        ι (X.outCollar (p.1, Sum.inl p.2)) = polar 0 1 (-Manifold.halfLineCoord p.1, p.2)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 < ε →
        ι (X.outCollar (p.1, Sum.inr p.2)) =
          1 / 2 - conj (polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2)) := by
  obtain ⟨ιp, hp⟩ := pants_spec
  obtain ⟨ε₀, hε₀, hin'⟩ := hin'
  obtain ⟨ε₁, hε₁, hout₁'⟩ := hout₁'
  obtain ⟨ε₂, hε₂, hout₂'⟩ := hout₂'
  have hA := PlaneDiffeo.isOrientedDiffeo_affineHomeomorph (0 : ℂ) 0 (c := 1 / 12) (by norm_num)
  set A := PlaneDiffeo.affineHomeomorph (0 : ℂ) 0 (1 / 12) (by norm_num) with hAdef
  have hAv : ∀ z, A z = 0 + (1 / 12 : ℝ) • z := fun z => by
    rw [hAdef, PlaneDiffeo.affineHomeomorph_apply, sub_zero]
  have hAc : ∀ z, A z = 0 + z / 12 := fun z => by
    rw [hAv, Complex.real_smul]
    push_cast
    ring
  have hnA : ∀ z, ‖A z‖ = ‖z‖ / 12 := fun z => by
    rw [hAc, zero_add, norm_div]
    norm_num
  have hcoord0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 := by simp
  have hpr : ∀ w, ‖ιp w‖ ≤ 1 := fun w => by
    have h : ιp w ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} :=
      hp.2.1 ▸ mem_range_self w
    exact h.1
  have hr'' : ∀ w, 1 / 12 ≤ ‖ι' w‖ := fun w => by
    have h : ι' w ∈ Metric.closedBall (0 : ℂ) 1 \
        (Metric.ball 0 (1 / 12) ∪ Metric.ball (1 / 2) (1 / 12)) := hr' ▸ mem_range_self w
    have h2 := h.2
    rw [mem_union, not_or, mem_ball_zero_iff, not_lt] at h2
    exact h2.1
  have hpo : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier),
      ιp (pants.outCollar (s, w)) = polar 0 1 (-Manifold.halfLineCoord s, w) :=
    fun s w => hp.outCollar_eq_polar (s, w)
  have hci : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier), Manifold.halfLineCoord s < ε₀ →
      ι' (copants.inCollar (s, w)) = polar 0 (1 / 12) (Manifold.halfLineCoord s, w) :=
    fun s w hs => hin' (s, w) hs
  have hp0 : ∀ w : circle.carrier,
      ιp (pants.outCollar (Manifold.halfLineMk 0, w)) = (Subtype.val w : ℂ) := fun w => by
    rw [hpo, hcoord0, neg_zero]
    exact (polar_zero_right 0 1 w).trans (by simp)
  have hc0 : ∀ w : circle.carrier,
      ι' (copants.inCollar (Manifold.halfLineMk 0, w)) = 0 + (Subtype.val w : ℂ) / 12 :=
    fun w => by
      rw [hci _ _ (by rw [hcoord0]; exact hε₀), hcoord0]
      refine (polar_zero_right 0 (1 / 12) w).trans ?_
      push_cast
      ring
  have hmeet : ∀ (w₁ : pants.carrier) (w₂ : copants.carrier),
      (A ∘ ιp) w₁ = ι' w₂ ↔ ∃ y : circle.carrier,
        w₁ = pants.outCollar (Manifold.halfLineMk 0, y) ∧
          w₂ = copants.inCollar (Manifold.halfLineMk 0, y) := by
    intro w₁ w₂
    constructor
    · intro hz
      change A (ιp w₁) = ι' w₂ at hz
      have h1 := hnA (ιp w₁)
      have h2 := hr'' w₂
      rw [← hz] at h2
      have h3 : ‖ιp w₁‖ = 1 := le_antisymm (hpr w₁) (by linarith)
      let w : circle.carrier := (⟨ιp w₁, mem_sphere_zero_iff_norm.2 h3⟩ : Circle)
      refine ⟨w, hp.1.1 ?_, hι'.1 ?_⟩
      · exact (hp0 w).symm
      · exact hz.symm.trans ((hAc _).trans (hc0 w).symm)
    · rintro ⟨y, rfl, rfl⟩
      exact (congrArg A (hp0 y)).trans ((hAc _).trans (hc0 y).symm)
  have hbi : ∀ y : circle.carrier,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
        (bicollar pants copants (A ∘ ιp) ι') (0, y) := by
    intro y
    have hU : {q : ℝ × circle.carrier | q.1 < ε₀} ∈ 𝓝 ((0 : ℝ), y) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hε₀
    have hev : (fun q : ℝ × circle.carrier => polar 0 (1 / 12) q) =ᶠ[𝓝 ((0 : ℝ), y)]
        bicollar pants copants (A ∘ ιp) ι' := by
      filter_upwards [hU] with q hq
      obtain ⟨t, w'⟩ := q
      have hq' : t < ε₀ := hq
      change polar 0 (1 / 12) (t, w') = bicollar pants copants (A ∘ ιp) ι' (t, w')
      unfold bicollar
      split_ifs with ht
      · change _ = A (ιp (pants.outCollar (Manifold.halfLineMk (-t), w')))
        have ht' : t ≤ 0 := ht
        have hcm : Manifold.halfLineCoord (Manifold.halfLineMk (-t)) = -t :=
          Manifold.halfLineCoord_mk_of_nonneg (by linarith)
        rw [hpo, hcm, neg_neg, hAv, add_smul_polar, mul_one]
      · change _ = ι' (copants.inCollar (Manifold.halfLineMk t, w'))
        have ht' : ¬ t ≤ 0 := ht
        have hcm : Manifold.halfLineCoord (Manifold.halfLineMk t) = t :=
          Manifold.halfLineCoord_mk_of_nonneg (by linarith [not_le.1 ht'])
        rw [hci _ _ (by rw [hcm]; exact hq'), hcm]
    exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (isLocalDiffeomorph_polar 0 (by norm_num) (0, y)) hev
  obtain ⟨ι, hι, -, -, hrange, ⟨δ₁, hδ₁, hin⟩, ⟨δ₂, hδ₂, hout⟩⟩ :=
    h.exists_isPlanarEmbedding (hp.1.comp_isOrientedDiffeo hA) hι' hmeet hbi
  have hsc : ∀ (a : ℂ) (q : ℝ × Circle),
      A (polar a (1 / 12) q) = polar (a / 12) (1 / 144) q := fun a q => by
    rw [hAc]
    simp only [polar]
    push_cast
    ring
  refine ⟨ι, hι, ?_, ⟨δ₁, hδ₁, fun p hp' => ?_⟩, ⟨δ₁, hδ₁, fun p hp' => ?_⟩,
    ⟨min δ₂ ε₁, lt_min hδ₂ hε₁, fun p hp' => ?_⟩, ⟨min δ₂ ε₂, lt_min hδ₂ hε₂, fun p hp' => ?_⟩⟩
  · have e : (A : ℂ → ℂ) = fun z : ℂ => 0 + z / 12 := funext hAc
    rw [hrange, Set.range_comp, hp.2.1, hr', e]
    exact image_pants_union_eq
  · rw [hin (p.1, Sum.inl p.2) hp']
    change A (ιp (pants.inCollar (p.1, Sum.inl p.2))) = _
    rw [hp.inCollar_inl_eq_polar p, hsc]
    congr 1
    norm_num
  · rw [hin (p.1, Sum.inr p.2) hp']
    change A (ιp (pants.inCollar (p.1, Sum.inr p.2))) = _
    rw [hp.inCollar_inr_eq_polar p, hsc]
    congr 1
    norm_num
  · rw [hout (p.1, Sum.inl p.2) (lt_of_lt_of_le hp' (min_le_left _ _))]
    exact hout₁' p (lt_of_lt_of_le hp' (min_le_right _ _))
  · rw [hout (p.1, Sum.inr p.2) (lt_of_lt_of_le hp' (min_le_left _ _))]
    exact hout₂' p (lt_of_lt_of_le hp' (min_le_right _ _))


/-- **The Frobenius relation of the pair of pants**, on gluings: a gluing of the pair of pants
with the reversed pair of pants is equivalent to a gluing of a cylinder and the reversed pair of
pants, side by side, with the pair of pants and a cylinder, side by side, the three middle
circles being matched by the associativity of the disjoint union. -/
theorem IsGluing.equiv_of_pants_copants
    {X₁ X₂ : BordismB (circle.sum circle) (circle.sum circle)}
    {j₁ : pants.carrier → X₁.carrier} {j₂ : copants.carrier → X₁.carrier}
    {k₁ : ((cylinder circle).sum copants).carrier → X₂.carrier}
    {k₂ : ((pants.sum (cylinder circle)).relabelIn (sumAssoc circle circle circle).symm
      (preserves_sumAssoc circle circle circle).diffeomorph_symm).carrier → X₂.carrier}
    (h₁ : IsGluing pants copants X₁ j₁ j₂)
    (h₂ : IsGluing ((cylinder circle).sum copants)
      ((pants.sum (cylinder circle)).relabelIn (sumAssoc circle circle circle).symm
        (preserves_sumAssoc circle circle circle).diffeomorph_symm) X₂ k₁ k₂) :
    X₁.Equiv X₂ := by
  obtain ⟨ι', hι', hr', hin', ho₁', ho₂'⟩ := exists_isPlanarEmbedding_copants_inverted
  obtain ⟨ιB, hιB, hrB, hinB, houtB⟩ := exists_isPlanarEmbedding_cylinder_reflected
  obtain ⟨ι₁, hι₁, hr₁, a, b, c, d⟩ :=
    h₁.exists_isPlanarEmbedding_pants_copants hι' hr' hin' ho₁' ho₂'
  obtain ⟨ι₂, hι₂, hr₂, a', b', c', d'⟩ :=
    h₂.exists_isPlanarEmbedding_whiskered_copants_pants hι' hr' hin' ho₁' ho₂' hιB hrB hinB houtB
  exact equiv_of_planar_frobenius hι₁ hr₁ a b c d hι₂ hr₂ a' b' c' d'

/-- **The Frobenius relation of the pair of pants** in the monoidal bordism category: the pair
of pants followed by the reversed pair of pants is the reversed pair of pants on the second of
two circles followed, up to the associativity isomorphism, by the pair of pants on the first two
of the three resulting circles. -/
theorem mk_pants_comp_mk_copants :
    (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ (Hom.mk copants : circle ⟶ circle ⊗ circle) =
      (circle ◁ (Hom.mk copants : circle ⟶ circle ⊗ circle)) ≫ (α_ circle circle circle).inv ≫
        ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ circle) := by
  obtain ⟨X₁, j₁, j₂, h₁⟩ := exists_isGluing pants copants
  obtain ⟨X₂, k₁, k₂, h₂⟩ := exists_isGluing ((cylinder circle).sum copants)
    ((pants.sum (cylinder circle)).relabelIn (sumAssoc circle circle circle).symm
      (preserves_sumAssoc circle circle circle).diffeomorph_symm)
  refine (Hom.mk_comp_mk_eq_of_isGluing h₁).trans
    ((Hom.mk_eq_mk (h₁.equiv_of_pants_copants h₂)).trans ?_)
  refine (Hom.mk_comp_mk_eq_of_isGluing h₂).symm.trans ?_
  exact congrArg (fun f => (Hom.mk ((cylinder circle).sum copants)).comp f)
    (Hom.ofDiffeo_comp_mk (pants.sum (cylinder circle)) (sumAssoc circle circle circle).symm
      (preserves_sumAssoc circle circle circle).diffeomorph_symm).symm

/-- **The Frobenius relation of the pair of pants**, second form: the pair of pants followed by
the reversed pair of pants is the reversed pair of pants on the first of two circles followed,
up to the associativity isomorphism, by the pair of pants on the last two of the three resulting
circles. -/
theorem mk_pants_comp_mk_copants_eq_whiskerRight :
    (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ (Hom.mk copants : circle ⟶ circle ⊗ circle) =
      ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ circle) ≫ (α_ circle circle circle).hom ≫
        (circle ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle)) :=
  Hom.comp_reverse_eq_of_comp_reverse_eq mk_pants_comp_mk_copants

end BordismB
