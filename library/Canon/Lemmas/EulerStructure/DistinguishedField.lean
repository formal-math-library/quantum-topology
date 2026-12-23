/-
A vector field which represents the distinguished Euler structure of a solid torus.
-/
import Canon.Lemmas.EulerStructure.TorusFieldHomology
import Canon.Lemmas.EulerStructure.TorusProfiles
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Manifold3.UnknotSurgery

/-!
# A distinguished field on the solid torus of the great circle

On the solid torus `r = |w| ≤ 1` of the standard tube of the great circle of the 3-sphere the
torus-invariant field with the axial profile `solidAxial` and the radial profile `solidRadial 1`
runs against the core and turns to the outward normal.  Its opposite, straightened along the
core and twisted along the core run backwards, is homologous to it: the field represents the
distinguished Euler structure.

## Main results

* `Knot.SphereTube.exists_twistedTube_eq`: the points off the second circle in the coordinates of
  a tube.
* `Knot.SphereTube.isDistinguishedField_solid`: the field is distinguished.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Knot.SphereTube

open Manifold3.IsChargeStructure Manifold3.UnknotCharge

/-- A point off the circle `z₁ = 0` is a point of every twisted tube of the great circle. -/
theorem exists_twistedTube_eq (k : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : sndSq x ≠ 1) : ∃ p : ℝ × ℂ, tube k 0 p = x := by
  have hmem : Kirby.swapDiffeomorph x ∈ greatCircle.complement := by
    rw [Manifold3.UnknotSurgery.mem_complement_greatCircle]
    intro hw
    apply h
    have h0 := congrArg Complex.re hw
    have h1 := congrArg Complex.im hw
    change Manifold.swapPairs (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 at h0
    change Manifold.swapPairs (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 at h1
    rw [Manifold.swapPairs_apply] at h0 h1
    simp at h0 h1
    have := Manifold.sum_sq_of_mem_sphere_fin_four x
    simp [sndSq]
    nlinarith
  obtain ⟨⟨t, w⟩, hp⟩ := Manifold3.UnknotSurgery.surjective_complMap ⟨_, hmem⟩
  have hx : tubeMap 0 (t, w) = x := by
    apply Kirby.swapDiffeomorph.injective
    refine Eq.trans ?_ (congrArg Subtype.val hp)
    refine Subtype.ext ?_
    change Manifold.swapPairs (tubeFun 0 (t, w)) =
      Manifold3.UnknotSurgery.swapFun (tubeFun 0 (t, w))
    rw [Manifold.swapPairs_apply]
    ext i
    fin_cases i <;>
      simp [Manifold3.UnknotSurgery.swapFun, Manifold3.UnknotSurgery.ofCoords, zCoord, wCoord]
  refine ⟨(t, Complex.exp (-((k : ℂ) * t * Complex.I)) * w), ?_⟩
  refine Eq.trans ?_ hx
  refine Subtype.ext ?_
  change tubeFun k _ = tubeFun 0 _
  have hn : ‖Complex.exp (-((k : ℂ) * t * Complex.I)) * w‖ = ‖w‖ := by
    simp [Complex.norm_exp]
  have htw : twist k (t, Complex.exp (-((k : ℂ) * t * Complex.I)) * w) = twist 0 (t, w) := by
    simp [twist, ← mul_assoc, ← Complex.exp_add]
  unfold tubeFun rho
  simp only [hn, htw]

/-- A point off the circle `z₁ = 0` with its radius in a twisted tube. -/
theorem exists_tube_eq_innerRadius (k : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : innerRadius (sndSq x) < 2) :
    ∃ p : ℝ × ℂ, tube k 0 p = x ∧ ‖p.2‖ = innerRadius (sndSq x) := by
  have hne : sndSq x ≠ 1 := fun e => by
    rw [e] at h
    exact absurd (le_innerRadius (a := 2) (q := 1) (by norm_num) le_rfl (by norm_num)) (not_le.2 h)
  obtain ⟨p, rfl⟩ := exists_twistedTube_eq k x hne
  refine ⟨p, rfl, ?_⟩
  rw [sndSq_tube] at h ⊢
  by_cases hp : ‖p.2‖ ≤ 2
  · exact (innerRadius_sq (norm_nonneg _) hp).symm
  · refine absurd (le_innerRadius (a := 2) (by norm_num) le_rfl ?_) (not_le.2 h)
    have h4 : (4 : ℝ) ≤ ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith

/-- The field at a point depends on the values of the profiles there alone. -/
theorem torusField_congr {A B C A' B' C' : ℝ → ℝ}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hA : A (sndSq x) = A' (sndSq x))
    (hB : B (sndSq x) = B' (sndSq x)) (hC : C (sndSq x) = C' (sndSq x)) :
    torusField A B C x = torusField A' B' C' x := by
  unfold torusField torusCoeff
  rw [hA, hB, hC]

/-- Negated profiles give the negated field. -/
theorem torusField_neg (A B C : ℝ → ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    torusField (fun q => -A q) (fun q => -B q) (fun q => -C q) x = -torusField A B C x := by
  unfold torusField torusCoeff
  refine Eq.trans ?_ (map_neg _ _)
  congr 1
  simp only [neg_smul]
  abel

/-- On a collar of a twisted tube the field whose profiles are `A = sin (π s)`, `C = k A` and
`B = cos (π s) B₀`, where `B₀` is the radial profile of `-∂/∂s`, is the combination of `-∂/∂s` and
`∂/∂x` with these coefficients. -/
theorem torusField_collar {A B C A₀ B₀ C₀ : ℝ → ℝ} (k : ℤ) {ε : ℝ} (hε : ε ≠ 0) {p : ℝ × ℝ × ℝ}
    {q : ℝ} (hq : (1 + ε * p.2.2 / 2) ^ 2 / (1 + (1 + ε * p.2.2 / 2) ^ 2) = q)
    (hA₀ : A₀ q = 0) (hC₀ : C₀ q = 0) (hB₀ : (1 + ε * p.2.2 / 2) * B₀ q = -ε / 2)
    (hA : A q = Real.sin (Real.pi * p.2.2)) (hC : C q = k * A q)
    (hB : B q = Real.cos (Real.pi * p.2.2) * B₀ q) :
    torusField A₀ B₀ C₀ (collar (tube k) 0 ε p) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (collar (tube k) 0 ε) p (0, 0, -1) ∧
      torusField A B C (collar (tube k) 0 ε p) =
        Real.cos (Real.pi * p.2.2) • torusField A₀ B₀ C₀ (collar (tube k) 0 ε p) +
          Real.sin (Real.pi * p.2.2) •
            mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (collar (tube k) 0 ε) p (1, 0, 0) := by
  rw [collar_eq_polar]
  dsimp only
  rw [torusField_polar _ _ _ k (div_ne_zero hε two_ne_zero),
    torusField_polar _ _ _ k (div_ne_zero hε two_ne_zero)]
  have e : 1 + ε / 2 * p.2.2 = 1 + ε * p.2.2 / 2 := by ring
  rw [e, hq, hA₀, hC₀, hA, hC, hA, hB]
  have e1 : (1 + ε * p.2.2 / 2) / (ε / 2) * B₀ q = -1 := by
    rw [div_mul_eq_mul_div, hB₀]
    field_simp
  have e2 : (1 + ε * p.2.2 / 2) / (ε / 2) * (Real.cos (Real.pi * p.2.2) * B₀ q) =
      -Real.cos (Real.pi * p.2.2) := by
    linear_combination Real.cos (Real.pi * p.2.2) * e1
  rw [e1, e2]
  set d := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => tube k 0 (Tube.polarMap 1 (ε / 2) q)) p
  refine ⟨by simp, ?_⟩
  refine Eq.trans ?_ ((d.map_add _ _).trans (congrArg₂ (· + ·) (d.map_smul _ _) (d.map_smul _ _)))
  congr 1
  simp only [sub_self, mul_zero]
  change ((Real.sin (Real.pi * p.2.2), 0, -Real.cos (Real.pi * p.2.2)) : ℝ × ℝ × ℝ) =
    Real.cos (Real.pi * p.2.2) • ((0, 0, -1) : ℝ × ℝ × ℝ) +
      Real.sin (Real.pi * p.2.2) • ((1, 0, 0) : ℝ × ℝ × ℝ)
  simp

/-- On the solid torus of the standard tube the profiles `solidOppositeAxial`,
`solidOppositeRadial` give the opposite of a field against the core in normal form. -/
theorem isOppositeOn_solid :
    IsOppositeOn {innerCollar (tube 0) 0} (solidTorus (tube 0) 0)
      (torusField solidAxial (solidRadial (1 / 2)) fun _ => 0)
      (torusField solidOppositeAxial solidOppositeRadial fun _ => 0) := by
  refine ⟨fun c hc p hp => ?_, fun x hx hnot => ?_⟩
  · rw [mem_singleton_iff] at hc
    subst hc
    have hr : innerRadius ((1 + -1 * p.2.2 / 2) ^ 2 / (1 + (1 + -1 * p.2.2 / 2) ^ 2)) =
        1 - p.2.2 / 2 := by
      rw [innerRadius_sq (by linarith [hp.2]) (by linarith [hp.1])]
      ring
    have h2 : (1 : ℝ) / 2 ≤ 1 - p.2.2 / 2 := by linarith [hp.2]
    have hs : unitClamp (2 - 2 * (1 - p.2.2 / 2)) = p.2.2 := by
      rw [show 2 - 2 * (1 - p.2.2 / 2) = p.2.2 by ring, unitClamp_of_mem hp]
    have hcut := coreCut_of_ge (h2.trans hr.ge)
    refine torusField_collar 0 (ε := -1) (by norm_num) rfl ?_ rfl ?_ ?_ (by simp) ?_
    · rw [solidAxial, hcut, neg_zero]
    · rw [solidRadial, hr, max_eq_left h2,
        show 1 + -1 * p.2.2 / 2 = 1 - p.2.2 / 2 by ring, mul_div_cancel₀ _ (by linarith)]
      norm_num
    · rw [solidOppositeAxial, solidCollar, hr, hs, hcut, add_zero]
    · rw [solidOppositeRadial, solidCollar, hr, hs]
  · have hq := (mem_solidTorus_tube_iff 0 x).1 hx
    have hle : innerRadius (sndSq x) ≤ 1 := innerRadius_le zero_le_one (by norm_num; linarith)
    have hlt : innerRadius (sndSq x) < 1 / 2 := by
      by_contra hge
      rw [not_lt] at hge
      obtain ⟨⟨t, w⟩, hpx, hn⟩ := exists_tube_eq_innerRadius 0 x (by linarith)
      dsimp only at hn
      refine hnot _ (mem_singleton _) (t, Complex.arg w, 2 - 2 * ‖w‖)
        ⟨by linarith, by linarith⟩ ?_
      rw [← hpx, innerCollar, collar_eq_polar]
      dsimp only [Tube.polarMap]
      rw [show 1 + -1 / 2 * (2 - 2 * ‖w‖) = ‖w‖ by ring, Complex.norm_mul_exp_arg_mul_I]
    have hs : solidCollar (sndSq x) = 1 := unitClamp_of_one_le (by linarith)
    rw [← torusField_neg]
    refine torusField_congr ?_ ?_ (by simp) <;>
      simp [solidOppositeAxial, solidOppositeRadial, solidAxial, hs]

/-- The core of the standard tube run backwards, with its tube of half the radius. -/
def coreTube : Tube greatCircle.reverse :=
  ((tube 0).scale (1 / 2) (by norm_num)).rev

/-- The point `(t, w)` of `coreTube` is the point `(-t, w̄ / 2)` of the standard tube. -/
theorem coreTube_apply (t : ℝ) (w : ℂ) :
    coreTube 0 (t, w) = tube 0 0 (-t, starRingEnd ℂ w / 2) := by
  change tube 0 0 (-t, ((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ w) = _
  congr 2
  push_cast
  ring

/-- The differential of `coreTube`. -/
theorem mfderiv_coreTube (t : ℝ) (w : ℂ) (v : ℝ × ℂ) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (coreTube 0) (t, w) v =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) (-t, ((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ w)
        (-v.1, ((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ v.2) :=
  (mfderiv_rev _ 0 (t, w) v).trans (Tube.mfderiv_scale _ _ _ 0 _ _)

/-- The solid torus of `coreTube` lies in the interior of the solid torus. -/
theorem closedTube_coreTube_subset :
    coreTube.closedTube ⊆ interior (solidTorus (tube 0) 0) := by
  refine Subset.trans ?_ (interior_maximal ?_ (tube 0).isOpen_openTube)
  · intro x hx
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    rw [mem_closedBall_zero_iff] at hw
    refine mem_iUnion.2 ⟨0, _, ⟨mem_univ _, ?_⟩, (coreTube_apply t w).symm⟩
    rw [mem_ball_zero_iff, norm_div, Complex.norm_conj, Complex.norm_two]
    linarith
  · intro x hx
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    exact ⟨(t, w), ⟨mem_univ _, ball_subset_closedBall hw⟩, rfl⟩

/-- The profiles `solidTwistAxial`, `solidTwistRadial` give the twist along the core run backwards
of the field which is `∂/∂t` near the core. -/
theorem isTwistOn_solid :
    IsTwistOn (solidTorus (tube 0) 0) coreTube
      (torusField (fun _ => 1) solidStraightRadial fun _ => 0)
      (torusField solidTwistAxial solidTwistRadial fun _ => 0) := by
  refine ⟨closedTube_coreTube_subset, fun t w hw => ?_, fun x hx hnot => ?_⟩
  · have hn : ‖((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ w‖ = ‖w‖ / 2 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_conj]
      norm_num
      ring
    set r := ‖w‖ / 2 with hr
    have hrad : innerRadius (r ^ 2 / (1 + r ^ 2)) = r :=
      innerRadius_sq (by positivity) (by linarith)
    have hq : r ^ 2 / (1 + r ^ 2) ≤ 1 / 5 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg w]
    have hstr : solidStraightRadial (r ^ 2 / (1 + r ^ 2)) = 0 := max_eq_left (by linarith)
    have hc : unitClamp (2 * r) = ‖w‖ := by
      rw [show 2 * r = ‖w‖ by linarith, unitClamp_of_mem ⟨norm_nonneg w, hw⟩]
    have hV : coreTube 0 (t, w) = tube 0 0 (-t, ((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ w) := rfl
    rw [hV]
    refine ⟨Eq.trans ?_ (mfderiv_coreTube t w _).symm, Eq.trans ?_ (mfderiv_coreTube t w _).symm⟩
    · rw [torusField_tube, hn, hstr]
      congr 1
      simp
      rfl
    rw [torusField_tube, hn]
    congr 1
    rw [solidTwistAxial, solidTwistRadial, hrad, hc, hstr]
    refine Prod.ext rfl ?_
    dsimp only
    rw [map_mul, Complex.conj_ofReal]
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (norm_ne_zero_iff.2 hw0))]
      simp
      field_simp
  · have hq := (mem_solidTorus_tube_iff 0 x).1 hx
    have hgt : 1 / 2 < innerRadius (sndSq x) := by
      by_contra hle
      rw [not_lt] at hle
      obtain ⟨⟨t, w⟩, hpx, hn⟩ := exists_tube_eq_innerRadius 0 x (by linarith)
      dsimp only at hn
      refine hnot (mem_iUnion.2 ⟨0, (-t, 2 * starRingEnd ℂ w), ⟨mem_univ _, ?_⟩, ?_⟩)
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_two, Complex.norm_conj]
        linarith
      · refine (coreTube_apply _ _).trans (Eq.trans ?_ hpx)
        rw [map_mul, Complex.conj_conj, map_ofNat, neg_neg]
        simp
    have hc : unitClamp (2 * innerRadius (sndSq x)) = 1 := unitClamp_of_one_le (by linarith)
    refine torusField_congr ?_ ?_ rfl <;>
      simp [solidTwistAxial, solidTwistRadial, hc, Real.sinc_of_ne_zero Real.pi_ne_zero]

/-- **A distinguished field.**  On the solid torus of the standard tube of the great circle the
field with the profiles `solidAxial`, `solidRadial 1` represents the distinguished Euler
structure. -/
theorem isDistinguishedField_solid :
    IsDistinguishedField (tube 0) 0 (torusField solidAxial (solidRadial 1) fun _ => 0) := by
  have hr : innerRadius (1 / 2) = 1 := by
    rw [show (1 / 2 : ℝ) = (1 : ℝ) ^ 2 / (1 + (1 : ℝ) ^ 2) by norm_num,
      innerRadius_sq zero_le_one one_le_two]
  have hpos : ∀ c : ℝ, 0 < c → ∀ q, 0 < solidRadial c q := fun c hc q =>
    div_pos hc (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hstr : ∀ q, 0 ≤ solidStraightRadial q := fun q => le_max_left _ _
  have h0s : solidAxial 0 = -1 := by simp [solidAxial, coreCut_zero]
  have h0o : solidOppositeAxial 0 = 1 := by
    have : solidCollar 0 = 1 := unitClamp_of_one_le (by simp [innerRadius_zero])
    simp [solidOppositeAxial, this, coreCut_zero]
  have h0t : solidTwistAxial 0 = -1 := by
    simp [solidTwistAxial, innerRadius_zero, unitClamp_of_nonpos]
  have hneo : ∀ q ∈ Icc (0 : ℝ) (1 / 2), solidOppositeAxial q ≠ 0 ∨ solidOppositeRadial q ≠ 0 := by
    intro q _
    by_cases h : Real.cos (Real.pi * solidCollar q) = 0
    · refine Or.inl (ne_of_gt ?_)
      have e : solidCollar q = 1 / 2 := eq_half_of_cos_pi_mul_eq_zero (unitClamp_mem _) h
      rw [solidOppositeAxial, e,
        mul_one_div, Real.sin_pi_div_two]
      linarith [(unitClamp_mem (1 - 2 * innerRadius q)).1, show coreCut q = unitClamp _ from rfl]
    · exact Or.inr (mul_ne_zero h (hpos _ one_half_pos q).ne')
  have hnet : ∀ q ∈ Icc (0 : ℝ) (1 / 2), solidTwistAxial q ≠ 0 ∨ solidTwistRadial q ≠ 0 := by
    intro q _
    by_cases h : solidTwistAxial q = 0
    · refine Or.inr (add_pos_of_nonneg_of_pos (hstr q) (mul_pos Real.pi_pos ?_)).ne'
      rw [eq_half_of_cos_pi_mul_eq_zero (unitClamp_mem _) (neg_eq_zero.1 h)]
      exact sinc_pi_mul_pos (by norm_num) (by norm_num)
    · exact Or.inl h
  have hbo : 0 < solidOppositeRadial (1 / 2) := by
    rw [solidOppositeRadial, solidCollar, hr, unitClamp_of_nonpos (by norm_num), mul_zero,
      Real.cos_zero, one_mul]
    exact hpos _ one_half_pos _
  have hbt : 0 < solidTwistRadial (1 / 2) := by
    rw [solidTwistRadial, hr, unitClamp_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1), mul_one,
      Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi]
    norm_num [solidStraightRadial]
  have hu := homologousOn_solid 0 0 continuous_solidAxial (continuous_solidRadial 1)
    continuous_solidAxial (continuous_solidRadial (1 / 2))
    (fun q _ => Or.inr (hpos 1 one_pos q).ne') (fun q _ => Or.inr (hpos _ one_half_pos q).ne')
    (by rw [h0s]; norm_num) (hpos 1 one_pos _) (hpos _ one_half_pos _)
  have hw := homologousOn_solid 0 0 continuous_solidOppositeAxial continuous_solidOppositeRadial
    (continuous_const (y := (1 : ℝ))) continuous_solidStraightRadial hneo
    (fun q _ => Or.inl one_ne_zero) (by rw [h0o]; norm_num) hbo
    (by norm_num [solidStraightRadial])
  have hv := homologousOn_solid 0 0 continuous_solidTwistAxial continuous_solidTwistRadial
    continuous_solidAxial (continuous_solidRadial 1) hnet
    (fun q _ => Or.inr (hpos 1 one_pos q).ne') (by rw [h0t, h0s]; norm_num) hbt (hpos 1 one_pos _)
  simp only [zero_mul] at hu hw hv
  exact ⟨1 / 2, greatCircle.reverse, coreTube, fun t w => rfl,
    torusField solidOppositeAxial solidOppositeRadial fun _ => 0,
    ⟨_, hu, isOppositeOn_solid⟩, ⟨_, _, hw, isTwistOn_solid, hv⟩⟩

end Knot.SphereTube
