import Canon.Lemmas.Kirby.TwistLinking
import Canon.Lemmas.Knot.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.FullTwist

/-!
# Full twists in a cylinder and about the great circle

Seen in the 3-sphere, the unit circle of the horizontal plane is the great circle `z₂ = 0`, and
the discs it spans are the levels of the argument of `z₂`. Both `Canon.fullTwist m`, in the
cylinder over the unit disc, and `Kirby.fullTwist m`, about the great circle, turn these discs
about the vertical axis by angles that go `m` times round. Off the wall of the cylinder the two
angles differ by the real function `Kirby.phaseGap m`, so a link that misses the wall has isotopic
images under the two twists.

## Main results

* `Kirby.stereoInv_gapRotation_fullTwist`: the cylinder twist, followed by the rotation through
  the gap, is the twist about the great circle.
* `Kirby.exists_isotopicB_fullTwist_of_cylinder`: the two twisted links are isotopic.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Filter Metric

namespace Kirby

/-- Twice the height and `‖p‖² - 1`, turned by a quarter: the complex number whose argument,
shifted, is the angle of the disc through `p`. -/
def discCoord (p : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨1 - ‖p‖ ^ 2, 2 * p 2⟩

/-- The angle of the disc through `p`, cut along the part of the horizontal plane outside the unit
circle. -/
def phaseInner (p : EuclideanSpace ℝ (Fin 3)) : ℝ := Complex.arg (discCoord p) + 3 * π / 2

/-- The angle of the disc through `p`, cut along the unit disc of the horizontal plane. -/
def phaseOuter (p : EuclideanSpace ℝ (Fin 3)) : ℝ := Complex.arg (-discCoord p) + π / 2

/-- The difference, as a real function off the wall, between the angle of `m` twists about the
great circle and the angle of `m` twists in the cylinder. -/
def phaseGap (m : ℤ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if p 0 ^ 2 + p 1 ^ 2 < 1 then
    m * phaseInner p - 2 * π * m * smoothTransition ((p 2 + 1) / 2)
  else m * phaseOuter p

/-- The rotation of every point about the vertical axis by the fraction `u` of the gap. -/
def gapRotation (m : ℤ) (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    Canon.rotateVertical (u * phaseGap m p) p

/-- The squared norm of a point of space in coordinates. -/
theorem norm_sq_coords (p : EuclideanSpace ℝ (Fin 3)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 :=
  Knot.norm_sq_eq_sum_three p

/-- Off the unit circle of the horizontal plane the disc coordinate does not vanish. -/
theorem discCoord_ne_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ Canon.twistWall) : discCoord p ≠
    0 := by
  intro h
  have h2 : p 2 = 0 := by simpa [discCoord] using congrArg Complex.im h
  have h1 : 1 - ‖p‖ ^ 2 = 0 := congrArg Complex.re h
  rw [norm_sq_coords, h2] at h1
  exact hp ⟨by nlinarith, by simp [h2]⟩

/-- The two branches of the angle differ by a multiple of `2π`. -/
theorem exists_phaseInner_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ Canon.twistWall) :
    ∃ j : ℤ, phaseInner p = phaseOuter p + j * (2 * π) := by
  have h := Complex.arg_neg_coe_angle (discCoord_ne_zero hp)
  rw [← Real.Angle.coe_add] at h
  obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  exact ⟨-j + 0, by
    simp only [phaseInner, phaseOuter]
    push_cast
    linarith⟩

/-- Above the cylinder the inner angle is one turn ahead of the outer one, below it they agree. -/
theorem phaseInner_sub_of_one_le_abs {p : EuclideanSpace ℝ (Fin 3)} (hz : 1 ≤ |p 2|) :
    phaseInner p - 2 * π * smoothTransition ((p 2 + 1) / 2) = phaseOuter p := by
  rcases le_abs'.1 hz with h | h
  · rw [smoothTransition.zero_of_nonpos (by linarith), phaseInner, phaseOuter,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg (show (discCoord p).im < 0 by
        simp only [discCoord]; linarith)]
    ring
  · rw [smoothTransition.one_of_one_le (by linarith), phaseInner, phaseOuter,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos (show 0 < (discCoord p).im by
        simp only [discCoord]; linarith)]
    ring

/-- Outside the cylinder the gap is the twisting angle about the great circle. -/
theorem phaseGap_of_one_le_abs (m : ℤ) {p : EuclideanSpace ℝ (Fin 3)} (hz : 1 ≤ |p 2|) :
    phaseGap m p = m * phaseOuter p := by
  unfold phaseGap
  split
  · rw [← phaseInner_sub_of_one_le_abs hz]
    ring
  · rfl

/-- The disc coordinate is smooth. -/
theorem contDiff_discCoord : ContDiff ℝ ∞ discCoord := by
  have h : ContDiff ℝ ∞ fun p : (EuclideanSpace ℝ (Fin 3)) =>
      Complex.equivRealProdCLM.symm (1 - ‖p‖ ^ 2, 2 * p 2) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).prodMk
        (contDiff_const.mul (contDiff_euclidean.1 contDiff_id 2)))
  exact h

/-- Outside the unit sphere the outer angle is smooth. -/
theorem contDiffAt_phaseOuter {p : EuclideanSpace ℝ (Fin 3)} (hp : 1 < ‖p‖ ^ 2) : ContDiffAt ℝ ∞
    phaseOuter p := by
  have hmem : -discCoord p ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (.inl (show 0 < -(1 - ‖p‖ ^ 2) by linarith))
  exact ((Manifold.contDiffAt_arg (n := ∞) hmem).comp p
    contDiff_discCoord.neg.contDiffAt).add contDiffAt_const

/-- Inside the cylinder the inner angle is smooth. -/
theorem contDiffAt_phaseInner {p : EuclideanSpace ℝ (Fin 3)} (hp : p 0 ^ 2 + p 1 ^ 2 < 1) :
    ContDiffAt ℝ ∞ phaseInner p := by
  have hmem : discCoord p ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    rcases eq_or_ne (p 2) 0 with h | h
    · refine .inl ?_
      show 0 < 1 - ‖p‖ ^ 2
      rw [norm_sq_coords, h]
      linarith
    · exact .inr (by simp [discCoord, h])
  exact ((Manifold.contDiffAt_arg (n := ∞) hmem).comp p
    contDiff_discCoord.contDiffAt).add contDiffAt_const

/-- The gap is smooth off the wall. -/
theorem contDiffAt_phaseGap (m : ℤ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ Canon.twistWall) :
    ContDiffAt ℝ ∞ (phaseGap m) p := by
  have hr : Continuous fun q : (EuclideanSpace ℝ (Fin 3)) => q 0 ^ 2 + q 1 ^ 2 := by fun_prop
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : (EuclideanSpace ℝ (Fin 3)) => q i :=
      contDiff_euclidean.1 contDiff_id
  rcases lt_trichotomy (p 0 ^ 2 + p 1 ^ 2) 1 with h | h | h
  · have hs : ContDiffAt ℝ ∞
        (fun q : (EuclideanSpace ℝ (Fin 3)) => m * phaseInner q - 2 * π * m * smoothTransition
            ((q 2 + 1) / 2)) p :=
      (contDiffAt_const.mul (contDiffAt_phaseInner h)).sub (contDiff_const.mul
        (smoothTransition.contDiff.comp (((hc 2).add contDiff_const).div_const 2))).contDiffAt
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [hr.continuousAt.eventually_lt continuousAt_const h] with q hq
    exact if_pos hq
  · have hz : 1 < |p 2| := lt_of_not_ge fun hz => hp ⟨h, hz⟩
    have hn : 1 < ‖p‖ ^ 2 := by
      rw [norm_sq_coords, h]
      nlinarith [sq_abs (p 2)]
    refine ((contDiffAt_const (c := (m : ℝ))).mul (contDiffAt_phaseOuter hn)).congr_of_eventuallyEq
        ?_
    filter_upwards [continuousAt_const.eventually_lt
      (by fun_prop : Continuous fun q : (EuclideanSpace ℝ (Fin 3)) => |q 2|).continuousAt hz] with
          q hq
    exact phaseGap_of_one_le_abs m hq.le
  · have hn : 1 < ‖p‖ ^ 2 := by
      rw [norm_sq_coords]
      nlinarith
    refine ((contDiffAt_const (c := (m : ℝ))).mul (contDiffAt_phaseOuter hn)).congr_of_eventuallyEq
        ?_
    filter_upwards [continuousAt_const.eventually_lt hr.continuousAt h] with q hq
    exact if_neg hq.not_gt

/-- The gap depends only on the height and the distance from the axis. -/
theorem phaseGap_rotateVertical (m : ℤ) (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    phaseGap m (Canon.rotateVertical a p) = phaseGap m p := by
  have hn : ‖Canon.rotateVertical a p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_sq_coords, norm_sq_coords, Canon.rotateVertical_radius,
      Canon.rotateVertical_apply_two]
  simp only [phaseGap, phaseInner, phaseOuter, discCoord, Canon.rotateVertical_radius,
    Canon.rotateVertical_apply_two, hn]

/-- A rotation about the vertical axis keeps the wall. -/
theorem rotateVertical_mem_twistWall_iff (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    Canon.rotateVertical a p ∈ Canon.twistWall ↔ p ∈ Canon.twistWall := by
  show _ ∧ _ ↔ _ ∧ _
  rw [Canon.rotateVertical_radius, Canon.rotateVertical_apply_two]

/-- The opposite fraction of the gap undoes a rotation through the gap. -/
theorem gapRotation_neg_gapRotation (m : ℤ) (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    gapRotation m (-u) (gapRotation m u p) = p := by
  rw [gapRotation, gapRotation, phaseGap_rotateVertical, Canon.rotateVertical_rotateVertical,
    neg_mul, neg_add_cancel, Canon.rotateVertical_zero]

/-- The rotations through the gap are smooth off the wall, jointly in the fraction. -/
theorem contDiffAt_gapRotation (m : ℤ) (u : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ Canon.twistWall) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) => gapRotation m q.1 q.2) (u, p) := by
  have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) => q.2 j) (u, p) :=
      fun j =>
    ((contDiff_euclidean.1 contDiff_id j).comp contDiff_snd).contDiffAt
  have hθ : ContDiffAt ℝ ∞ (fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) => q.1 * phaseGap m q.2) (u, p)
      :=
    contDiffAt_fst.mul ((contDiffAt_phaseGap m hp).comp (u, p) contDiffAt_snd)
  have hcos := Real.contDiff_cos.contDiffAt.comp (u, p) hθ
  have hsin := Real.contDiff_sin.contDiffAt.comp (u, p) hθ
  rw [contDiffAt_euclidean]
  intro j
  fin_cases j
  · exact (hcos.mul (hc 0)).sub (hsin.mul (hc 1))
  · exact (hsin.mul (hc 0)).add (hcos.mul (hc 1))
  · exact hc 2

/-- A smooth curve off the wall moves smoothly under the rotations through the gap. -/
theorem contDiff_gapRotation_curve (m : ℤ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hw : ∀ t, γ t ∉ Canon.twistWall) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => gapRotation m q.1 (γ q.2) :=
  contDiff_iff_contDiffAt.2 fun q =>
    ContDiffAt.comp (g := fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) => gapRotation m q.1 q.2)
      (f := fun q : ℝ × ℝ => (q.1, γ q.2)) q (contDiffAt_gapRotation m q.1 (hw q.2))
      (contDiff_fst.prodMk (hγ.comp contDiff_snd)).contDiffAt

/-- Each rotation through the gap is differentiable off the wall. -/
theorem differentiableAt_gapRotation (m : ℤ) (u : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ Canon.twistWall) :
    DifferentiableAt ℝ (gapRotation m u) p :=
  (ContDiffAt.comp (g := fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) => gapRotation m q.1 q.2)
      (f := fun q : (EuclideanSpace ℝ (Fin 3)) => (u, q)) p
    (contDiffAt_gapRotation m u hp)
    (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)

/-- In the sphere the rotation about the vertical axis by an integer multiple of the angle of the
discs is the twist about the great circle. -/
theorem stereoInv_rotateVertical_phaseOuter (m : ℤ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ Canon.twistWall) :
    (Knot.stereoInv (Canon.rotateVertical (m * phaseOuter p) p) : EuclideanSpace ℝ (Fin 4)) =
      fullTwist m (Knot.stereoInv p) := by
  have hn : ‖Canon.rotateVertical (m * phaseOuter p) p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_sq_coords, norm_sq_coords, Canon.rotateVertical_radius,
      Canon.rotateVertical_apply_two]
  have hpos : (0 : ℝ) < ‖p‖ ^ 2 + 1 := by positivity
  have hy : ¬ ((Knot.stereoInv p : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧
      (Knot.stereoInv p : EuclideanSpace ℝ (Fin 4)) 3 = 0) := by
    intro h
    simp [Knot.stereoInv_apply, hpos.ne'] at h
    exact discCoord_ne_zero hp (Complex.ext (by simp [discCoord]; linarith [h.2])
      (by simp [discCoord, h.1]))
  have harg : slitArg (Knot.stereoInv p) = phaseOuter p := by
    have h : (⟨(Knot.stereoInv p : EuclideanSpace ℝ (Fin 4)) 3,
        -(Knot.stereoInv p : EuclideanSpace ℝ (Fin 4)) 2⟩ : ℂ) =
          ((‖p‖ ^ 2 + 1)⁻¹ : ℝ) * -discCoord p := by
      apply Complex.ext <;> simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.neg_re, Complex.neg_im, discCoord] <;> simp [Knot.stereoInv_apply] <;> ring
    rw [slitArg, h, Complex.arg_real_mul _ (inv_pos.2 hpos)]
    rfl
  rw [← slitTwist_intCast m hy]
  rw [Knot.euclidean_four_ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [slitTwist_apply_zero, harg]
    simp [Knot.stereoInv_apply, hn]
    ring
  · rw [slitTwist_apply_one, harg]
    simp [Knot.stereoInv_apply, hn]
    ring
  · rw [slitTwist_apply_two]
    simp [Knot.stereoInv_apply, hn]
  · rw [slitTwist_apply_three]
    simp [Knot.stereoInv_apply, hn]

/-- Rotations by angles that differ by whole turns agree. -/
theorem rotateVertical_add_int_mul_two_pi (a : ℝ) (j : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    Canon.rotateVertical (a + j * (2 * π)) p = Canon.rotateVertical a p := by
  rw [← Canon.rotateVertical_rotateVertical, Canon.rotateVertical_int_mul_two_pi]

/-- **The cylinder twist followed by the rotation through the gap is the twist about the great
circle.** -/
theorem stereoInv_gapRotation_fullTwist (m : ℤ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ Canon.twistWall) :
    (Knot.stereoInv (gapRotation m 1 (Canon.fullTwist m p)) : EuclideanSpace ℝ (Fin 4)) =
      fullTwist m (Knot.stereoInv p) := by
  rw [← stereoInv_rotateVertical_phaseOuter m hp]
  congr 2
  by_cases h : p 0 ^ 2 + p 1 ^ 2 < 1
  · obtain ⟨j, hj⟩ := exists_phaseInner_eq hp
    rw [gapRotation, Canon.fullTwist, if_pos h, phaseGap_rotateVertical,
      Canon.rotateVertical_rotateVertical, ← rotateVertical_add_int_mul_two_pi
        ((m : ℝ) * phaseOuter p) (m * j)]
    congr 1
    rw [phaseGap, if_pos h, hj]
    push_cast
    ring
  · rw [gapRotation, Canon.fullTwist, if_neg h, phaseGap, if_neg h, one_mul]

/-- **The two twists give isotopic links.** If the components of `k'` are the images under the
cylinder twist of curves off the wall, then their images under the twist about the great circle
form, seen in space, a link isotopic to `k'`. -/
theorem exists_isotopicB_fullTwist_of_cylinder {n : ℕ} (m : ℤ)
    (k' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (hγ : ∀ i t, γ i t ∉ Canon.twistWall)
    (h : ∀ i t, k' i t = Canon.fullTwist m (γ i t)) :
    ∃ k'' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i t, (k''.toSphere i t : EuclideanSpace ℝ (Fin 4)) =
        fullTwist m (Knot.stereoInv (γ i t))) ∧
        k'.IsotopicB k'' := by
  have hw : ∀ i t, k' i t ∉ Canon.twistWall := fun i t => by
    rw [h, Canon.fullTwist_mem_twistWall_iff]
    exact hγ i t
  have hjoint : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => gapRotation m q.1 (k' i q.2) := fun i =>
    contDiff_gapRotation_curve m (k'.contDiff i) (hw i)
  have hcurve : ∀ u i, ContDiff ℝ ∞ fun t => gapRotation m u (k' i t) := fun u i =>
    ContDiff.comp (f := fun t : ℝ => (u, t)) (hjoint i) (contDiff_const.prodMk contDiff_id)
  have hderiv : ∀ u i t, deriv (fun t => gapRotation m u (k' i t)) t ≠ 0 := fun u i t h0 => by
    refine k'.deriv_ne_zero i t ?_
    have hg : DifferentiableAt ℝ (gapRotation m (-u)) (gapRotation m u (k' i t)) :=
      differentiableAt_gapRotation m (-u) ((rotateVertical_mem_twistWall_iff _ _).not.2 (hw i t))
    have hc := fderiv_comp_deriv t hg ((hcurve u i).differentiable (by simp) t)
    rw [h0, map_zero] at hc
    rwa [show gapRotation m (-u) ∘ (fun t => gapRotation m u (k' i t)) = k' i from
      funext fun s => gapRotation_neg_gapRotation m u _] at hc
  let F : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := fun u =>
    Knot.Link.ofContDiff (fun i t => gapRotation m u (k' i t)) (hcurve u)
      (fun i t => congrArg (gapRotation m u) (k'.periodic i t)) (hderiv u)
      (fun i j s t hst => k'.injective (by
        rw [← gapRotation_neg_gapRotation m u (k' i s), ← gapRotation_neg_gapRotation m u (k' j t)]
        exact congrArg (gapRotation m (-u)) hst))
  have hF : Knot.Link.IsSmoothFamily F := fun i =>
    Knot.Link.contMDiff_prod_iff_contDiff.2 (hjoint i)
  have hF0 : F 0 = k' := Knot.Link.ext fun i t => by
    show gapRotation m 0 (k' i t) = k' i t
    rw [gapRotation, zero_mul, Canon.rotateVertical_zero]
  refine ⟨F 1, fun i t => ?_, ?_⟩
  · show (Knot.stereoInv (gapRotation m 1 (k' i t)) : EuclideanSpace ℝ (Fin 4)) = _
    rw [h]
    exact stereoInv_gapRotation_fullTwist m (hγ i t)
  · exact hF0 ▸ Knot.Link.isotopic_of_isSmoothFamily hF 0 1

end Kirby
