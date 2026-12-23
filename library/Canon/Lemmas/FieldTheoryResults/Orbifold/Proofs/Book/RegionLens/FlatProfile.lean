/-
The profile high above the slots falls towards the sides.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneReference
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The profile towards the sides

High above the slots the profile of an image under the map onto the disc depends only on the
distance to the circle.  For a large exponent it is the edge but in a thin strip along the sides,
and there it falls strictly in every direction that points out of the quadrilateral at the sides:
the derivative of the gain grows with the exponent and outweighs that of the circle.

## Main definitions

* `FieldTheoryResults.Orbifold.rimSq`: the squared distance to the circle along a ray.
* `FieldTheoryResults.Orbifold.rimGap`: by how much the square of the radius exceeds that of the image.

## Main results

* `FieldTheoryResults.Orbifold.eventually_planeProfile_fderiv_neg`: the fall of the profile.
* `FieldTheoryResults.Orbifold.eventually_planeProfile_leg`: along a curve that leaves by a side it falls.
* `FieldTheoryResults.Orbifold.eventually_planeProfile_across`: along horizontals it falls outwards.
-/

open Set Filter Topology
open scoped ContDiff
open Canon.HandlebodyProfile (edge bump)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g N : ℕ}

/-- The square of the distance from the image of the middle to the circle along the ray of a
point. -/
def rimSq (g : ℕ) (z : ℂ) : ℝ :=
  ‖rayRoot g (z - regionMiddle g) • (z - (regionMiddle g : ℂ))‖ ^ 2

/-- Past the ovals, by how much the square of the radius exceeds that of the image of a point,
read by the gain and the distance to the circle. -/
def rimGap (g N : ℕ) (z : ℂ) : ℝ :=
  (1 - quadGain g N z) *
    (discRadius g ^ 2 - discMiddle g ^ 2 + quadGain g N z * rimSq g z)

/-- High above the slots a point is not the middle. -/
theorem ne_middle_of_high {z : ℂ} (hy : 300 * ((g : ℝ) + 3) ≤ |z.im|) : z ≠ regionMiddle g := by
  rintro rfl
  simp at hy
  linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]

/-- Past the ovals the distance to the circle is read by the gain. -/
theorem sq_sub_sq_norm_discMap {z : ℂ} (hz : z ≠ regionMiddle g)
    (hoval : ((g : ℝ) / 2 + 1 / 30) ^ 2 ≤ ovalSq g z) :
    discRadius g ^ 2 - ‖discMap g N z‖ ^ 2 = rimGap g N z := by
  set w := z - (regionMiddle g : ℂ) with hw
  obtain ⟨hlam, hray⟩ := exists_sq_norm_ray g (sub_ne_zero.2 hz)
  obtain ⟨k, -, e⟩ := hray _ hlam.le
  rw [← hw] at e hlam
  rw [sub_self, zero_mul] at e
  rw [show discMap g N z = (discMiddle g : ℂ) + (rayRoot g w * quadGain g N z) • w by
    simp [discMap, discScale, ovalCut_eq_one hoval, w], rimGap, rimSq, ← hw]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at e ⊢
  linear_combination -quadGain g N z * e

/-- The bump of the quadrilateral is smooth. -/
theorem contDiff_quadBump (g : ℕ) : ContDiff ℝ ∞ (quadBump g) := by
  unfold quadBump quadUp quadAcross; fun_prop

/-- Off the middle the squared distance to the circle is smooth. -/
theorem contDiffOn_rimSq (g : ℕ) :
    ContDiffOn ℝ ∞ (rimSq g) {z | z ≠ (regionMiddle g : ℂ)} := fun z hz =>
  ((((contDiffAt_rayRoot g (sub_ne_zero.2 hz)).comp z
    (contDiffAt_id.sub contDiffAt_const)).smul
      (contDiffAt_id.sub contDiffAt_const)).norm_sq ℝ).contDiffWithinAt

/-- The profile of the image is smooth. -/
theorem contDiff_planeProfile_discMap (g N : ℕ) :
    ContDiff ℝ ∞ fun z => planeProfile g ((discMap g N z).re, (discMap g N z).im) := by
  have h : ContDiff ℝ ∞ (planeProfile g) :=
    (Canon.HandlebodyProfile.contDiff_profile g).comp (Skein.ofCoords3.contDiff.comp
      (by fun_prop))
  have hW := (contDiff_discMap g N).1
  exact h.comp ((Complex.reCLM.contDiff.comp hW).prodMk (Complex.imCLM.contDiff.comp hW))

/-- High above the slots the profile of the image depends only on the gap to the circle. -/
theorem eventually_planeProfile_eq_rimGap {z : ℂ} (hz : z ∈ referenceQuad g)
    (hy : 300 * ((g : ℝ) + 3) ≤ |z.im|) :
    ∀ᶠ u in 𝓝 z, planeProfile g ((discMap g N u).re, (discMap g N u).im) =
      edge - bump (1 - 2 * rimGap g N u) := by
  have hfar : ∀ᶠ u in 𝓝 z, ∀ k : Fin g,
      3 / 2 < ‖discMap g N u - 3 * ((k.val : ℂ) + 1)‖ ^ 2 :=
    eventually_all.2 fun k => ((((contDiff_discMap g N).1.continuous.sub
      continuous_const).norm.pow 2).continuousAt).eventually_const_lt
        (lt_sq_norm_discMap_sub hz hy k)
  have hovc : Continuous (ovalSq g) := by unfold ovalSq; fun_prop
  filter_upwards [hfar, hovc.continuousAt.eventually_const_lt (lt_ovalSq_of_high hy),
    eventually_ne_nhds (ne_middle_of_high hy)] with u hu hou hnu
  have e : planePoint ((discMap g N u).re, (discMap g N u).im) = discMap g N u :=
    Complex.eta _
  rw [planeProfile_eq_of_far fun k => by rw [e]; exact (hu k).le, e,
    sq_sub_sq_norm_discMap hnu hou.le]

/-- The gap along a line. -/
theorem hasDerivAt_rimGap {z : ℂ} (hz : z ≠ regionMiddle g) (v : ℂ) :
    HasDerivAt (fun s : ℝ => rimGap g N (z + s • v))
      ((1 - quadGain g N z) * (quadGain g N z * fderiv ℝ (rimSq g) z v) -
        (1 - gainFloor g) * (((N : ℝ) + 1) * (1 - quadBump g z) ^ N *
          -fderiv ℝ (quadBump g) z v) *
          (discRadius g ^ 2 - discMiddle g ^ 2 + (2 * quadGain g N z - 1) * rimSq g z)) 0 := by
  have hline : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hb : HasDerivAt (fun s : ℝ => quadBump g (z + s • v)) (fderiv ℝ (quadBump g) z v) 0 :=
    ((contDiff_quadBump g).differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
      (by simp)
  have hG : HasDerivAt (fun s : ℝ => quadGain g N (z + s • v))
      ((1 - gainFloor g) * (((N : ℝ) + 1) * (1 - quadBump g z) ^ N *
        -fderiv ℝ (quadBump g) z v)) 0 := by
    refine ((((hb.const_sub 1).pow (N + 1)).const_mul (1 - gainFloor g)).const_add
      (gainFloor g)).congr_deriv ?_
    simp
  have hq : HasDerivAt (fun s : ℝ => rimSq g (z + s • v)) (fderiv ℝ (rimSq g) z v) 0 :=
    (((contDiffOn_rimSq g).contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  refine ((hG.const_sub 1).mul ((hG.mul hq).const_add _)).congr_deriv ?_
  simp only [Pi.mul_apply, zero_smul, add_zero]
  ring

/-- **The gap falls**, for a large exponent, where it is small and the direction leaves the
quadrilateral. -/
theorem rimGap_deriv_neg {z v : ℂ} {C m : ℝ} (hz : z ∈ referenceQuad g)
    (hX : 1 / 2 ≤ (1 - quadBump g z) ^ (N + 1)) (hm : 0 < m)
    (hdir : m ≤ -fderiv ℝ (quadBump g) z v) (hC : |fderiv ℝ (rimSq g) z v| ≤ C)
    (hN : C < (N : ℝ) * ((1 - gainFloor g) / 2 * m *
      (discRadius g ^ 2 - discMiddle g ^ 2))) :
    (1 - quadGain g N z) * (quadGain g N z * fderiv ℝ (rimSq g) z v) -
      (1 - gainFloor g) * (((N : ℝ) + 1) * (1 - quadBump g z) ^ N *
        -fderiv ℝ (quadBump g) z v) *
        (discRadius g ^ 2 - discMiddle g ^ 2 + (2 * quadGain g N z - 1) * rimSq g z) < 0 := by
  obtain ⟨hB0, hB1⟩ := quadBump_mem hz
  obtain ⟨ha0, ha1⟩ := gainFloor_mem g
  obtain ⟨hp, hpR⟩ := discMiddle_lt g
  have hc0 : 0 < discRadius g ^ 2 - discMiddle g ^ 2 := by nlinarith
  have hG : quadGain g N z = gainFloor g + (1 - gainFloor g) * (1 - quadBump g z) ^ (N + 1) := rfl
  set B := quadBump g z
  set a := gainFloor g
  set c := discRadius g ^ 2 - discMiddle g ^ 2
  set G := quadGain g N z
  set D := -fderiv ℝ (quadBump g) z v
  set q' := fderiv ℝ (rimSq g) z v
  set P := (1 - B) ^ N with hP
  have hle : (1 - B) ^ (N + 1) ≤ 1 := pow_le_one₀ (sub_nonneg.2 hB1) (by linarith)
  have hY : 1 / 2 ≤ P := by
    rw [pow_succ, ← hP] at hX
    exact hX.trans (mul_le_of_le_one_right (pow_nonneg (sub_nonneg.2 hB1) _) (by linarith))
  have hG1 : G ≤ 1 := by
    rw [hG]; linarith [mul_le_of_le_one_right (sub_nonneg.2 ha1.le) hle]
  have hGhalf : 1 / 2 ≤ G := by
    rw [hG]; linarith [mul_le_mul_of_nonneg_left hX (sub_nonneg.2 ha1.le)]
  have hsmall : (1 - G) * (G * q') ≤ C :=
    (le_abs_self _).trans <| by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hG1), abs_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_left (mul_nonneg (by linarith) (abs_nonneg _)) (by linarith)).trans
        ((mul_le_of_le_one_left (abs_nonneg _) hG1).trans hC)
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hG' : (1 - a) * ((N : ℝ) * (1 / 2) * m) ≤ (1 - a) * (((N : ℝ) + 1) * P * D) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (by linarith) hY (by norm_num)
      (by linarith)) hdir hm.le (by positivity)) (by linarith)
  have hmono : (1 - a) * (((N : ℝ) + 1) * P * D) * c ≤
      (1 - a) * (((N : ℝ) + 1) * P * D) * (c + (2 * G - 1) * rimSq g z) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _)))
      ((mul_nonneg (by linarith) (by positivity)).trans hG')
  linarith [mul_le_mul_of_nonneg_right hG' hc0.le]

/-- **For a large exponent the profile falls towards the sides.**  For a compact set of points
high in the quadrilateral with directions that point outwards where the point is on a side, the
derivative of the profile of the image is negative wherever the profile is below the edge. -/
theorem eventually_planeProfile_fderiv_neg {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hmem : ∀ p ∈ K, p.1 ∈ referenceQuad g ∧ 300 * ((g : ℝ) + 3) ≤ |p.1.im|)
    (hout : ∀ p ∈ K, quadBump g p.1 = 0 → fderiv ℝ (quadBump g) p.1 p.2 < 0) :
    ∀ᶠ N in atTop, ∀ p ∈ K, planeProfile g ((discMap g N p.1).re, (discMap g N p.1).im) < edge →
      fderiv ℝ (fun z => planeProfile g ((discMap g N z).re, (discMap g N z).im)) p.1 p.2 < 0 := by
  have hB := contDiff_quadBump g
  have hdB : Continuous fun p : ℂ × ℂ => fderiv ℝ (quadBump g) p.1 p.2 :=
    ((hB.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  -- a point is far from the sides or its direction leaves steadily
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne
    (f := fun p => max (quadBump g p.1) (-fderiv ℝ (quadBump g) p.1 p.2))
    ((hB.continuous.comp continuous_fst).max hdB.neg).continuousOn
  set m := max (quadBump g p₀.1) (-fderiv ℝ (quadBump g) p₀.1 p₀.2) with hm
  have hm0 : 0 < m := by
    rw [hm, lt_max_iff]
    rcases (quadBump_mem (hmem p₀ hp₀).1).1.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (neg_pos.2 (hout p₀ hp₀ h.symm))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn (fun p : ℂ × ℂ => fderiv ℝ (rimSq g) p.1 p.2) K from
      (((contDiffOn_rimSq g).continuousOn_fderiv_of_isOpen isOpen_ne (by simp)).comp
        continuous_fst.continuousOn fun p hp => ne_middle_of_high (hmem p hp).2).clm_apply
          continuous_snd.continuousOn)
  obtain ⟨hp, hpR⟩ := discMiddle_lt g
  have hk : 0 < (1 - gainFloor g) / 2 * m * (discRadius g ^ 2 - discMiddle g ^ 2) :=
    mul_pos (mul_pos (by linarith [gainFloor_mem g]) hm0) (by nlinarith)
  have h₁ : ∀ᶠ N : ℕ in atTop, (1 - min m 1) ^ (N + 1) < 1 / 2 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [min_le_right m 1])
      (by linarith [lt_min hm0 one_pos])).comp (tendsto_add_atTop_nat 1)).eventually
        (eventually_lt_nhds (by norm_num))
  filter_upwards [h₁, tendsto_natCast_atTop_atTop.eventually_gt_atTop
    (C / ((1 - gainFloor g) / 2 * m * (discRadius g ^ 2 - discMiddle g ^ 2)))] with N hN₁ hN₂
  rintro ⟨z, v⟩ hp hlt
  have hzq : z ∈ referenceQuad g := (hmem _ hp).1
  have hy : 300 * ((g : ℝ) + 3) ≤ |z.im| := (hmem _ hp).2
  have hne' := ne_middle_of_high hy
  have hov := lt_ovalSq_of_high hy
  have hev := eventually_planeProfile_eq_rimGap (N := N) hzq hy
  rw [hev.self_of_nhds] at hlt
  have hgap : rimGap g N z < 1 / 2 := by
    by_contra h
    rw [Canon.HandlebodyProfile.bump_of_nonpos (by linarith)] at hlt
    linarith
  obtain ⟨hB0, hB1⟩ := quadBump_mem hzq
  -- so the gain is near one and the direction leaves
  have hX : 1 / 2 ≤ (1 - quadBump g z) ^ (N + 1) := by
    rcases (show |quadAcross g z| + |quadUp g z| ≤ 1 from hzq).lt_or_eq with h | h
    · by_contra hX
      have := half_lt_sq_sub_discMap (N := N) h hov.le (not_le.1 hX)
      rw [sq_sub_sq_norm_discMap hne' hov.le] at this
      linarith
    · rw [quadBump_eq_zero h]
      norm_num
  have hmz := isMinOn_iff.1 hmin (z, v) hp
  simp only [← hm] at hmz
  have hdir : m ≤ -fderiv ℝ (quadBump g) z v := by
    rcases le_max_iff.1 hmz with h | h
    · have h' : (1 - quadBump g z) ^ (N + 1) ≤ (1 - min m 1) ^ (N + 1) :=
        pow_le_pow_left₀ (sub_nonneg.2 hB1) (by linarith [min_le_left m 1]) _
      linarith
    · exact h
  have hneg := rimGap_deriv_neg hzq hX hm0 hdir (hC _ hp) ((div_lt_iff₀ hk).1 hN₂)
  have hd : HasDerivAt (fun s : ℝ => 1 - 2 * rimGap g N (z + s • v)) _ 0 :=
    ((hasDerivAt_rimGap (N := N) hne' v).const_mul 2).const_sub 1
  have hprofile := ((Canon.HandlebodyProfile.contDiff_bump.differentiable (by simp)
    (1 - 2 * rimGap g N z)).hasDerivAt.comp_of_eq 0 hd (by simp)).const_sub edge
  have hline : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hev' := (hline.continuousAt.tendsto.mono_right (le_of_eq (by simp))).eventually hev
  rw [(((contDiff_planeProfile_discMap g N).differentiable (by simp)
    z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).unique
      (hprofile.congr_of_eventuallyEq hev')]
  nlinarith [mul_pos (Canon.HandlebodyProfile.deriv_bump_pos
    (show 0 < 1 - 2 * rimGap g N z by linarith)) (neg_pos.2 hneg)]

/-- A unit number times its excess over a smaller one is positive. -/
theorem mul_sub_pos_of_sq_eq_one {x y : ℝ} (hx : x ^ 2 = 1) (hy : |y| < 1) :
    0 < x * (x - y) := by
  rw [abs_lt] at hy
  rcases sq_eq_one_iff.1 hx with rfl | rfl <;> linarith

/-- **From a point inside, a segment leaves by an open side.** -/
theorem fderiv_quadBump_neg {z z₀ : ℂ} (hz : |quadAcross g z| + |quadUp g z| = 1)
    (hA : quadAcross g z ≠ 0) (hU : quadUp g z ≠ 0)
    (h₀ : |quadAcross g z₀| + |quadUp g z₀| < 1) :
    fderiv ℝ (quadBump g) z (z - z₀) < 0 := by
  set A := quadAcross g z
  set U := quadUp g z
  set A₀ := quadAcross g z₀
  set U₀ := quadUp g z₀
  have eA : ∀ s : ℝ, quadAcross g (z + s • (z - z₀)) = A + s * (A - A₀) := fun s => by
    simp [A, A₀, quadAcross]; ring
  have eU : ∀ s : ℝ, quadUp g (z + s • (z - z₀)) = U + s * (U - U₀) := fun s => by
    rw [quadUp, eA]
    simp [A, A₀, U, U₀, quadUp]; ring
  have hline : HasDerivAt (fun s : ℝ => z + s • (z - z₀)) (z - z₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - z₀)).const_add z
  have haff : ∀ x y : ℝ, HasDerivAt (fun s : ℝ => x + s * y) y 0 := fun x y => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  have hd := ((((haff A (A - A₀)).add (haff U (U - U₀))).pow 2).const_sub 1).mul
    ((((haff A (A - A₀)).sub (haff U (U - U₀))).pow 2).const_sub 1)
  have e : (fun s : ℝ => quadBump g (z + s • (z - z₀))) = _ :=
    funext fun s => show quadBump g (z + s • (z - z₀)) =
      (1 - (A + s * (A - A₀) + (U + s * (U - U₀))) ^ 2) *
        (1 - (A + s * (A - A₀) - (U + s * (U - U₀))) ^ 2) by rw [quadBump, eA, eU]
  rw [((((contDiff_quadBump g).differentiable (by simp)) z).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hline (by simp)).unique (hd.congr_of_eventuallyEq (Eventually.of_forall fun s =>
      congrFun e s))]
  obtain ⟨hp, hm⟩ : |A₀ + U₀| < 1 ∧ |A₀ - U₀| < 1 :=
    ⟨(abs_add_le _ _).trans_lt h₀, (abs_sub _ _).trans_lt h₀⟩
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, zero_mul, add_zero, pow_one,
    Nat.add_one_sub_one]
  push_cast
  have hside := quadBump_eq_zero hz
  rw [quadBump, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hside
  obtain ⟨hle, hle'⟩ := quad_sums_le (show z ∈ referenceQuad g from hz.le)
  have hne : (A + U) ^ 2 ≠ (A - U) ^ 2 := fun e =>
    mul_ne_zero hA hU (by linarith [e, add_sq A U, sub_sq A U])
  rcases hside with h | h <;> change (1 : ℝ) = _ at h
  · have hb : 0 < 1 - (A - U) ^ 2 := sub_pos.2 (hle'.lt_of_ne fun e => hne (h.symm.trans e.symm))
    rw [← h, sub_self]
    linarith [mul_pos hb (mul_sub_pos_of_sq_eq_one h.symm hp)]
  · have hb : 0 < 1 - (A + U) ^ 2 := sub_pos.2 (hle.lt_of_ne fun e => hne (e.trans h))
    rw [← h, sub_self]
    linarith [mul_pos hb (mul_sub_pos_of_sq_eq_one h.symm hm)]

/-- **For a large exponent the profile falls along a curve that leaves by a side**, strictly and
with nonzero derivative where it is below the edge.  Off the sides the curve is free. -/
theorem eventually_planeProfile_leg {γ γ' : ℝ → ℂ} {a b : ℝ}
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc a b))
    (hmem : ∀ t ∈ Icc a b, γ t ∈ referenceQuad g ∧ 300 * ((g : ℝ) + 3) ≤ |(γ t).im|)
    (hout : ∀ t ∈ Icc a b, quadBump g (γ t) = 0 → fderiv ℝ (quadBump g) (γ t) (γ' t) < 0) :
    ∀ᶠ N in atTop,
      AntitoneOn (fun t => planeProfile g ((discMap g N (γ t)).re, (discMap g N (γ t)).im))
          (Icc a b) ∧
        StrictAntiOn (fun t => planeProfile g ((discMap g N (γ t)).re, (discMap g N (γ t)).im))
          {t ∈ Icc a b | planeProfile g ((discMap g N (γ t)).re, (discMap g N (γ t)).im) < edge} ∧
        ∀ t ∈ Icc a b, planeProfile g ((discMap g N (γ t)).re, (discMap g N (γ t)).im) < edge →
          ∃ d < 0, HasDerivAt
            (fun t => planeProfile g ((discMap g N (γ t)).re, (discMap g N (γ t)).im)) d t := by
  have hK : IsCompact ((fun t => (γ t, γ' t)) '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn
      ((show ContinuousOn γ (Icc a b) from fun t ht =>
        (hγ t ht).continuousAt.continuousWithinAt).prodMk hγ')
  filter_upwards [eventually_planeProfile_fderiv_neg (g := g) hK
    (forall_mem_image.2 fun t ht => hmem t ht) (forall_mem_image.2 fun t ht => hout t ht)]
    with N hN
  set f : ℂ → ℝ := fun z => planeProfile g ((discMap g N z).re, (discMap g N z).im) with hf
  have hdf : Differentiable ℝ f := (contDiff_planeProfile_discMap g N).differentiable (by simp)
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun t => f (γ t)) (fderiv ℝ f (γ t) (γ' t)) t :=
    fun t ht => (hdf (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
  have hlt : ∀ t ∈ Icc a b, f (γ t) < edge → fderiv ℝ f (γ t) (γ' t) < 0 := fun t ht h =>
    hN _ (mem_image_of_mem _ ht) h
  have hnonpos : ∀ t ∈ Icc a b, fderiv ℝ f (γ t) (γ' t) ≤ 0 := fun t ht => by
    rcases (planeProfile_le_edge (g := g)
      ((discMap g N (γ t)).re, (discMap g N (γ t)).im)).lt_or_eq with h | h
    · exact (hlt t ht h).le
    · have hmax : IsLocalMax (fun t => f (γ t)) t :=
        Eventually.of_forall fun s => (planeProfile_le_edge _).trans h.ge
      exact (hmax.hasDerivAt_eq_zero (hd t ht)).le
  have hc : ContinuousOn (fun t => f (γ t)) (Icc a b) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hanti : AntitoneOn (fun t => f (γ t)) (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hc
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht =>
        hnonpos t (interior_subset ht)
  refine ⟨hanti, fun s hs t ht hst => ?_, fun t ht h => ⟨_, hlt t ht h, hd t ht⟩⟩
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1.1 ht.1.2
  have hbelow : ∀ u ∈ Icc s t, f (γ u) < edge := fun u hu =>
    (hanti hs.1 (hsub hu) hu.1).trans_lt hs.2
  exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc s t) (hc.mono hsub)
    (fun u hu => (hd u (hsub (interior_subset hu))).hasDerivWithinAt)
    (fun u hu => hlt u (hsub (interior_subset hu)) (hbelow u (interior_subset hu)))
    (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le) hst

/-- **For a large exponent the profile falls outwards along horizontals** high above the slots
and below the apexes. -/
theorem eventually_planeProfile_across {h : ℝ} (hh : h < quadHeight g) :
    ∀ᶠ N in atTop, ∀ z ∈ referenceQuad g, 300 * ((g : ℝ) + 3) ≤ |z.im| → |z.im| ≤ h →
      planeProfile g ((discMap g N z).re, (discMap g N z).im) < edge →
        fderiv ℝ (fun z => planeProfile g ((discMap g N z).re, (discMap g N z).im)) z
          ((z.re - regionMiddle g : ℝ) : ℂ) < 0 := by
  set S : Set ℂ := referenceQuad g ∩ {z | 300 * ((g : ℝ) + 3) ≤ |z.im| ∧ |z.im| ≤ h}
  have hS : IsCompact S := (isCompact_referenceQuad g).inter_right
    ((isClosed_le continuous_const Complex.continuous_im.abs).inter
      (isClosed_le Complex.continuous_im.abs continuous_const))
  have hout : ∀ z ∈ S, quadBump g z = 0 →
      fderiv ℝ (quadBump g) z ((z.re - regionMiddle g : ℝ) : ℂ) < 0 := by
    rintro z ⟨hzq, hy, hyh⟩ hb
    have hside : |quadAcross g z| + |quadUp g z| = 1 :=
      (show |quadAcross g z| + |quadUp g z| ≤ 1 from hzq).eq_or_lt.resolve_right fun hlt =>
        (quadBump_pos hlt).ne' hb
    obtain ⟨-, eim⟩ := re_im_of_quad g z
    have hH := quadHeight_pos g
    set z₀ : ℂ := ⟨regionMiddle g, z.im⟩
    have h₀ : |quadAcross g z₀| + |quadUp g z₀| < 1 := by
      simp [z₀, quadAcross, quadUp, abs_div, abs_of_pos hH, div_lt_one hH]
      linarith
    rw [show ((z.re - regionMiddle g : ℝ) : ℂ) = z - z₀ by
      apply Complex.ext <;> simp [z₀]]
    refine fderiv_quadBump_neg hside (fun hA => ?_) (fun hU => ?_) h₀
    · rw [hA, abs_zero, zero_add] at hside
      rw [eim, hA, zero_mul, add_zero, abs_mul, hside, abs_of_pos hH, one_mul] at hyh
      linarith
    · rw [hU, abs_zero, add_zero] at hside
      rw [eim, hU, zero_mul, zero_add, abs_mul, hside, (quadSide_re_im g).2] at hy
      norm_num at hy
      linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  filter_upwards [eventually_planeProfile_fderiv_neg (g := g)
    (hS.image (f := fun z : ℂ => (z, ((z.re - regionMiddle g : ℝ) : ℂ))) (by fun_prop))
    (forall_mem_image.2 fun z hz => ⟨hz.1, hz.2.1⟩) (forall_mem_image.2 hout)] with N hN
  exact fun z hzq hy hyh hlt => hN _ (mem_image_of_mem _ ⟨hzq, hy, hyh⟩) hlt

end FieldTheoryResults.Orbifold

end
