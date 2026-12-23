/-
A full twist of space about the vertical axis, and the three links at the crossing of the kink
twisted inside the ball.
-/
import Canon.Lemmas.Diagram.KinkCube.Variants
import Canon.Lemmas.Knot.Rotation
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# The kink seen in a twisted ball

The twist turns the horizontal plane at height `z` by `2π` times a step function of `z`, which is
`0` below `-1/4` and `1` above `1/4`.  It keeps the norm and fixes every point with `1/4 ≤ |z|`,
but it turns the equator of the unit sphere by half a turn.  Followed by it, the third of a turn
is an oriented ball that contains the crossing of the kink and does not carry vertical lines to
vertical lines.  A link that meets the unit sphere only at heights above `1/4` and below `-1/4` is
twisted in the ball and left as it is outside.

## Main definitions

* `Diagram.KinkCube.twistMap`: the twist of space.
* `Diagram.KinkCube.twistInside`: a link twisted inside the unit ball.

## Main results

* `Diagram.KinkCube.isOrientedBall_twistMap_thirdTurn`.
* `Diagram.KinkCube.vertProj_twistMap_thirdTurn_ne`: the twisted ball moves the shadow of a
  vertical line.
* `Diagram.KinkCube.carrier_twistedFamily_inter`, `Diagram.KinkCube.carrier_twistedFamily_diff`:
  the twisted links are a cube of resolutions with the twisted ball.
-/

open Set Metric Real Knot Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

namespace KinkCube

/-! ### The twist -/

/-- The angle by which the horizontal plane at height `z` is turned. -/
def twistAngle (z : ℝ) : ℝ := 2 * π * Real.smoothTransition (2 * z + 1 / 2)

/-- The angle is smooth. -/
theorem contDiff_twistAngle : ContDiff ℝ ∞ twistAngle := by
  unfold twistAngle
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- Half of the full turn is reached at height `0`. -/
theorem twistAngle_zero : twistAngle 0 = π := by
  have h : Real.smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
    have hp : (0 : ℝ) < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
    rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    ring
  rw [twistAngle, mul_zero, zero_add, h]
  ring

/-- The twist: the plane at height `z` is turned by `twistAngle z`. -/
def twistMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Knot.rotZ (twistAngle (p 2)) p

/-- The twist keeps the height. -/
theorem twistMap_apply_two (p : EuclideanSpace ℝ (Fin 3)) : twistMap p 2 = p 2 := rfl

/-- The twist fixes the points with `1/4 ≤ |z|`. -/
theorem twistMap_of_le {p : EuclideanSpace ℝ (Fin 3)} (h : 1 / 4 ≤ |p 2|) : twistMap p = p := by
  rcases le_abs.1 h with h | h
  · have ha : twistAngle (p 2) = 2 * π := by
      rw [twistAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    rw [twistMap, ha, Knot.rotZ_apply]
    ext k
    fin_cases k <;> simp
  · have ha : twistAngle (p 2) = 0 := by
      rw [twistAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    rw [twistMap, ha, Knot.rotZ_zero]

/-- The twist the other way. -/
def untwistMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Knot.rotZ (-twistAngle (p 2)) p

/-- Twisting back undoes the twist. -/
theorem untwistMap_twistMap (p : EuclideanSpace ℝ (Fin 3)) : untwistMap (twistMap p) = p :=
  Knot.rotZ_neg_rotZ _ p

/-- The twist undoes twisting back. -/
theorem twistMap_untwistMap (p : EuclideanSpace ℝ (Fin 3)) : twistMap (untwistMap p) = p := by
  have h := Knot.rotZ_neg_rotZ (-twistAngle (p 2)) p
  rwa [neg_neg] at h

/-- The twist is smooth. -/
theorem contDiff_twistMap : ContDiff ℝ ∞ twistMap :=
  Knot.contDiff_rotZ_comp (contDiff_twistAngle.comp (contDiff_euclidean.1 contDiff_id 2))
    contDiff_id

/-- Twisting back is smooth. -/
theorem contDiff_untwistMap : ContDiff ℝ ∞ untwistMap :=
  Knot.contDiff_rotZ_comp (contDiff_twistAngle.comp (contDiff_euclidean.1 contDiff_id 2)).neg
    contDiff_id

/-- The twist is injective. -/
theorem twistMap_injective : Function.Injective twistMap :=
  Function.LeftInverse.injective untwistMap_twistMap

/-- The twist keeps the norm. -/
theorem norm_twistMap (p : EuclideanSpace ℝ (Fin 3)) : ‖twistMap p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_fin_three, norm_sq_fin_three, twistMap,
    Knot.rotZ_apply_zero, Knot.rotZ_apply_one, Knot.rotZ_apply_two]
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.cos_sq_add_sin_sq (twistAngle (p 2))

/-- The twist maps the closed unit ball onto itself. -/
theorem image_twistMap_closedBall :
    twistMap '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 = closedBall 0 1 := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_closedBall_zero_iff, norm_twistMap]
    exact mem_closedBall_zero_iff.1 hq
  · intro hp
    refine ⟨untwistMap p, ?_, twistMap_untwistMap p⟩
    rw [mem_closedBall_zero_iff, ← norm_twistMap, twistMap_untwistMap]
    exact mem_closedBall_zero_iff.1 hp

/-- The twist as a diffeomorphism of space. -/
def twistDiffeomorph : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun := twistMap
  invFun := untwistMap
  left_inv := untwistMap_twistMap
  right_inv := twistMap_untwistMap
  contMDiff_toFun := contDiff_twistMap.contMDiff
  contMDiff_invFun := contDiff_untwistMap.contMDiff

/-- The third of a turn followed by the twist is an oriented ball. -/
theorem isOrientedBall_twistMap_thirdTurn :
    Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) fun p => twistMap (thirdTurn p) := by
  obtain ⟨hsmooth, hpres, -⟩ := isOrientedBall_thirdTurn
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 := by fun_prop
  have hid : twistMap =ᶠ[𝓝 !₂[(0 : ℝ), 0, 1]] id := by
    filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt
      (show (1 / 4 : ℝ) < (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3)) 2 by
        simp; norm_num)] with p hp
    exact twistMap_of_le (hp.le.trans (le_abs_self _))
  have htwist : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      twistMap := fun x =>
    Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) isPreconnected_univ (fun y _ => twistDiffeomorph.isLocalDiffeomorph y)
      (mem_univ (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3)))
      ((Manifold.Orientation.euclidean 3).preservesAt_id _ |>.congr_of_eventuallyEq hid.symm)
      (mem_univ x)
  refine ⟨contDiff_twistMap.contMDiff.comp hsmooth, ?_,
    ((twistMap_injective.comp thirdTurn.injective).injOn)⟩
  exact htwist.comp hpres (contDiff_twistMap.contMDiff.mdifferentiable (by simp))
    (hsmooth.mdifferentiable (by simp))

/-- The twisted ball carries two points over one another to points with different shadows. -/
theorem vertProj_twistMap_thirdTurn_ne :
    vertProj (twistMap (thirdTurn
        (!₂[0, 1, 0] + (1 : ℝ) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))) ≠
      vertProj (twistMap (thirdTurn (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)))) := by
  intro h
  rw [show thirdTurn (!₂[0, 1, 0] + (1 : ℝ) • EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin 3)) = !₂[1, 0, 1] by
    ext k
    fin_cases k <;> simp [thirdTurn_apply],
    show thirdTurn (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) = !₂[1, 0, 0] by
    ext k
    fin_cases k <;> simp [thirdTurn_apply]] at h
  rw [twistMap_of_le (p := !₂[(1 : ℝ), 0, 1]) (by simp; norm_num)] at h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  simp [vertProj, twistMap, Knot.rotZ_apply, twistAngle_zero] at h0
  norm_num at h0

/-! ### Links twisted inside the ball -/

/-- The twist inside the unit ball and the identity outside it. -/
def twistBallMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if ‖p‖ ≤ 1 then twistMap p else p

/-- The twist of the ball keeps the norm. -/
theorem norm_twistBallMap (p : EuclideanSpace ℝ (Fin 3)) : ‖twistBallMap p‖ = ‖p‖ := by
  rw [twistBallMap]
  split
  · exact norm_twistMap p
  · rfl

/-- The twist of the ball is injective. -/
theorem twistBallMap_injective : Function.Injective twistBallMap := by
  intro p q h
  have hn : ‖p‖ = ‖q‖ := by rw [← norm_twistBallMap p, ← norm_twistBallMap q, h]
  rw [twistBallMap, twistBallMap, hn] at h
  split at h
  · exact twistMap_injective h
  · exact h

/-- Along a link that meets the sphere only where `1/4 < |z|`, the twist of the ball is near each
point the twist or the identity. -/
theorem twistBallMap_comp_eventuallyEq {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Continuous c)
    (h : ∀ t, ‖c t‖ = 1 → 1 / 4 < |c t 2|) (t : ℝ) :
    (fun s => twistBallMap (c s)) =ᶠ[𝓝 t] (fun s => twistMap (c s)) ∨
      (fun s => twistBallMap (c s)) =ᶠ[𝓝 t] c := by
  rcases lt_trichotomy ‖c t‖ 1 with ht | ht | ht
  · refine Or.inl ?_
    filter_upwards [hc.norm.continuousAt.eventually_lt continuousAt_const ht] with s hs
    rw [twistBallMap, if_pos hs.le]
  · refine Or.inl ?_
    have hz : Continuous fun s => |c s 2| := by fun_prop
    filter_upwards [continuousAt_const.eventually_lt hz.continuousAt (h t ht)] with s hs
    rw [twistBallMap]
    split
    · rfl
    · exact (twistMap_of_le hs.le).symm
  · refine Or.inr ?_
    filter_upwards [continuousAt_const.eventually_lt hc.norm.continuousAt ht] with s hs
    rw [twistBallMap, if_neg (not_le.2 hs)]

/-- The differential of the twist is injective. -/
theorem mfderiv_twistMap_injective (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) twistMap x) :=
  ((twistDiffeomorph.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective

/-- A link that meets the unit sphere only where `1/4 < |z|`, twisted inside the ball. -/
def twistInside {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (h : ∀ i t, ‖L i t‖ = 1 → 1 / 4 < |L i t 2|) :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n where
  toFun i t := twistBallMap (L i t)
  contMDiff' i := by
    intro t
    rcases twistBallMap_comp_eventuallyEq (L.contDiff i).continuous (h i) t with he | he
    · exact ((contDiff_twistMap.comp (L.contDiff i)).contMDiff t).congr_of_eventuallyEq he
    · exact (L.contMDiff i t).congr_of_eventuallyEq he
  periodic' i t := congrArg twistBallMap (L.periodic' i t)
  mfderiv_ne_zero' i t := by
    rcases twistBallMap_comp_eventuallyEq (L.contDiff i).continuous (h i) t with he | he
    · rw [he.mfderiv_eq]
      exact (L.map twistMap contDiff_twistMap.contMDiff twistMap_injective
        mfderiv_twistMap_injective).mfderiv_ne_zero i t
    · rw [he.mfderiv_eq]
      exact L.mfderiv_ne_zero i t
  injective' i j s t e := L.injective (twistBallMap_injective e)

/-- The points of a link twisted inside the ball. -/
theorem carrier_twistInside {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (h : ∀ i t, ‖L i t‖ = 1 → 1 / 4 < |L i t 2|) :
    (twistInside L h).carrier = twistBallMap '' L.carrier := by
  simp only [Knot.Link.carrier, image_iUnion, ← range_comp]
  rfl

/-- In the ball the twisted link is the twist of the link. -/
theorem carrier_twistInside_inter {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (h : ∀ i t, ‖L i t‖ = 1 → 1 / 4 < |L i t 2|) :
    (twistInside L h).carrier ∩ closedBall 0 1 = twistMap '' (L.carrier ∩ closedBall 0 1) := by
  rw [carrier_twistInside]
  ext p
  simp only [mem_inter_iff, mem_image, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hp⟩
    rw [norm_twistBallMap] at hp
    exact ⟨q, ⟨hq, hp⟩, by rw [twistBallMap, if_pos hp]⟩
  · rintro ⟨q, ⟨hq, hq1⟩, rfl⟩
    exact ⟨⟨q, hq, by rw [twistBallMap, if_pos hq1]⟩, by rwa [norm_twistMap]⟩

/-- Outside the ball the twisted link is the link. -/
theorem carrier_twistInside_diff {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (h : ∀ i t, ‖L i t‖ = 1 → 1 / 4 < |L i t 2|) :
    (twistInside L h).carrier \ closedBall 0 1 = L.carrier \ closedBall 0 1 := by
  rw [carrier_twistInside]
  ext p
  simp only [Set.mem_sdiff, mem_image, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hp⟩
    rw [norm_twistBallMap] at hp
    rw [twistBallMap, if_neg hp]
    exact ⟨hq, hp⟩
  · rintro ⟨hq, hp⟩
    exact ⟨⟨p, hq, by rw [twistBallMap, if_neg hp]⟩, hp⟩

/-! ### The three links at the crossing, twisted -/

/-- Where the lobes meet the sphere the height is `±1/√3`. -/
theorem zeroLink_height (j : Fin 2) (t : ℝ) (h : ‖zeroLink j t‖ = 1) :
    1 / 4 < |zeroLink j t 2| := by
  have hm : zeroCurve j t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_closedBall_zero_iff.2 h.le
  have hu := (zeroCurve_mem_ball_iff j t).1 hm
  have hq := kinkQ_sq (by linarith : kinkU (t / 2) ^ 2 ≤ 28 / 9)
  have e : zeroCurve j t 0 ^ 2 + zeroCurve j t 1 ^ 2 + zeroCurve j t 2 ^ 2 = 1 := by
    rw [← norm_sq_fin_three, show ‖zeroCurve j t‖ = 1 from h, one_pow]
  obtain ⟨e0, e1, e2⟩ := zeroCurve_apply j t
  rw [e0, e1, e2, mul_pow, neg_sq, neg_sq, mul_pow, lobeSign_sq, mul_pow, hq] at e
  have hr := roundAbs_le_of_sq_le hu
  show 1 / 4 < |zeroCurve j t 2|
  rw [e2, abs_neg, ← Real.sqrt_sq_eq_abs, mul_pow, hq, mul_one, Real.lt_sqrt (by norm_num)]
  nlinarith [roundAbs_pos (kinkU (t / 2)), inv_sqrt_three_sq]

/-- Where the band meets the sphere the height is `±1/√3`. -/
theorem oneKnot_height (i : Fin 1) (t : ℝ) (h : ‖oneKnot i t‖ = 1) :
    1 / 4 < |oneKnot i t 2| := by
  have hm : oneCurve t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_closedBall_zero_iff.2 h.le
  have hu := (oneCurve_mem_ball_iff t).1 hm
  have hq := kinkQ_sq (by linarith : kinkU t ^ 2 ≤ 28 / 9)
  have e : oneCurve t 0 ^ 2 + oneCurve t 1 ^ 2 + oneCurve t 2 ^ 2 = 1 := by
    rw [← norm_sq_fin_three, show ‖oneCurve t‖ = 1 from h, one_pow]
  obtain ⟨e0, e1, e2⟩ := oneCurve_apply t
  rw [e0, e1, e2, neg_sq, neg_sq, mul_pow, mul_pow, hq] at e
  have hr := roundAbs_le_of_sq_le hu
  show 1 / 4 < |oneCurve t 2|
  rw [e2, abs_neg, ← Real.sqrt_sq_eq_abs, mul_pow, hq, mul_one, Real.lt_sqrt (by norm_num)]
  nlinarith [roundAbs_pos (kinkU t), inv_sqrt_three_sq]

/-- In the ball the kink stays at heights at least `1/3` in absolute value. -/
theorem crossKnot_height_of_mem_ball (i : Fin 1) (t : ℝ)
    (h : crossKnot i t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    1 / 4 < |crossKnot i t 2| := by
  have hu := (crossCurve_mem_ball_iff t).1 h
  show 1 / 4 < |crossCurve t 2|
  rw [(crossCurve_apply t).2.2, abs_mul, abs_of_pos (roundAbs_pos _)]
  rcases kinkQ_eq_one_or hu with hq | hq <;> rw [hq] <;>
    simp only [abs_neg, abs_one, mul_one] <;> linarith [third_le_roundAbs' (kinkU t)]

/-- The kink twisted inside the ball is the kink. -/
theorem twistBallMap_crossCurve (t : ℝ) : twistBallMap (crossCurve t) = crossCurve t := by
  rw [twistBallMap]
  split
  · exact twistMap_of_le
      (crossKnot_height_of_mem_ball 0 t (mem_closedBall_zero_iff.2 ‹_›)).le
  · rfl

/-- The twisted family meets the ball in the pictures, carried by the twisted ball. -/
theorem carrier_twistedFamily_inter (j : ZMod 3) :
    (Knot.Link.ofTriple (twistInside zeroLink zeroLink_height)
        (twistInside oneKnot oneKnot_height) crossKnot j).carrier ∩
      (fun p => twistMap (thirdTurn p)) '' closedBall 0 1 =
      (fun p => twistMap (thirdTurn p)) '' roundedPicture j := by
  rw [← image_image twistMap thirdTurn, ← image_image twistMap thirdTurn, image_thirdTurn_closedBall,
    image_twistMap_closedBall]
  fin_cases j
  · refine (carrier_twistInside_inter zeroLink zeroLink_height).trans (congrArg _ ?_)
    rw [← image_thirdTurn_closedBall]
    exact carrier_zeroLink_inter
  · refine (carrier_twistInside_inter oneKnot oneKnot_height).trans (congrArg _ ?_)
    rw [← image_thirdTurn_closedBall]
    exact carrier_oneKnot_inter
  · show crossKnot.carrier ∩ closedBall 0 1 = twistMap '' (thirdTurn '' roundedPicture 2)
    rw [← carrier_crossKnot_inter, image_thirdTurn_closedBall]
    refine (Set.EqOn.image_eq_self fun p hp => ?_).symm
    obtain ⟨t, rfl⟩ := mem_carrier_crossKnot.1 hp.1
    exact twistMap_of_le (crossKnot_height_of_mem_ball 0 t hp.2).le

/-- Outside the ball the twisted family is the kink. -/
theorem carrier_twistedFamily_diff (j : ZMod 3) :
    (Knot.Link.ofTriple (twistInside zeroLink zeroLink_height)
        (twistInside oneKnot oneKnot_height) crossKnot j).carrier \
      (fun p => twistMap (thirdTurn p)) '' closedBall 0 1 =
      crossKnot.carrier \ (fun p => twistMap (thirdTurn p)) '' closedBall 0 1 := by
  rw [← image_image twistMap thirdTurn, image_thirdTurn_closedBall, image_twistMap_closedBall]
  fin_cases j
  · refine (carrier_twistInside_diff zeroLink zeroLink_height).trans ?_
    rw [← image_thirdTurn_closedBall]
    exact carrier_zeroLink_diff
  · refine (carrier_twistInside_diff oneKnot oneKnot_height).trans ?_
    rw [← image_thirdTurn_closedBall]
    exact carrier_oneKnot_diff
  · rfl

/-- The crossing of the kink lies in the shadow of the twisted cube. -/
theorem crossPlane_mem_twistedShadow :
    crossPlane 0 π ∈
      vertProj '' ((fun p => twistMap (thirdTurn p)) '' {p | ∀ k, |p k| ≤ (√3)⁻¹}) := by
  refine ⟨0, ⟨0, fun k => by simp, ?_⟩, ?_⟩
  · simp [twistMap]
  · rw [crossPlane_apply, (crossPlaneCurve_eq_zero_iff π).2 sin_pi]
    ext k
    fin_cases k <;> simp [vertProj]

/-- Over the shadow of the twisted cube the kink lies in the ball. -/
theorem carrier_crossKnot_inter_twistedColumn :
    crossKnot.carrier ∩ vertProj ⁻¹'
        (vertProj '' ((fun p => twistMap (thirdTurn p)) '' {p | ∀ k, |p k| ≤ (√3)⁻¹})) =
      crossKnot.carrier ∩ (fun p => twistMap (thirdTurn p)) '' closedBall 0 1 := by
  rw [← image_image twistMap thirdTurn (closedBall 0 1), image_thirdTurn_closedBall,
    image_twistMap_closedBall]
  ext p
  simp only [mem_inter_iff, mem_carrier_crossKnot, mem_preimage]
  constructor
  · rintro ⟨⟨t, rfl⟩, -, ⟨r, hr, rfl⟩, hq⟩
    refine ⟨⟨t, rfl⟩, ?_⟩
    rw [crossCurve_mem_ball_iff]
    have h0 : twistMap (thirdTurn r) 0 = kinkU t := congrFun (congrArg WithLp.ofLp hq) 0
    have h1 : twistMap (thirdTurn r) 1 = kinkU t * kinkQ t :=
      congrFun (congrArg WithLp.ofLp hq) 1
    have hb : twistMap (thirdTurn r) 0 ^ 2 + twistMap (thirdTurn r) 1 ^ 2 ≤ 2 / 3 := by
      have e := norm_sq_fin_three (twistMap (thirdTurn r))
      rw [norm_twistMap, LinearIsometryEquiv.norm_map, norm_sq_fin_three,
        twistMap_apply_two] at e
      have e2 : thirdTurn r 2 = r 0 := by simp [thirdTurn_apply]
      rw [e2] at e
      have := (sq_le_third_iff _).2 (hr 1)
      have := (sq_le_third_iff _).2 (hr 2)
      linarith
    rw [h0, h1, mul_pow] at hb
    rw [kinkQ_sq (by nlinarith [sq_nonneg (kinkQ t), sq_nonneg (kinkU t)])] at hb
    linarith
  · rintro ⟨⟨t, rfl⟩, hp⟩
    rw [crossCurve_mem_ball_iff] at hp
    refine ⟨⟨t, rfl⟩, twistMap (thirdTurn !₂[(√3)⁻¹, kinkU t, kinkU t * kinkQ t]),
      ⟨_, fun k => ?_, rfl⟩, ?_⟩
    · have h1 := (sq_le_third_iff _).1 hp
      have h2 : |kinkU t * kinkQ t| ≤ (√3)⁻¹ := by
        rw [← sq_le_third_iff, mul_pow, kinkQ_sq (by linarith), mul_one]
        exact hp
      rw [abs_mul] at h2
      fin_cases k <;> simp [h1, h2, abs_of_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))]
    · rw [twistMap_of_le (by
        simp [thirdTurn_apply, abs_of_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))]
        nlinarith [inv_sqrt_three_sq, show (0 : ℝ) < (√3)⁻¹ by positivity])]
      ext k
      fin_cases k <;> simp [vertProj, thirdTurn_apply, crossCurve]

end KinkCube

end Diagram
