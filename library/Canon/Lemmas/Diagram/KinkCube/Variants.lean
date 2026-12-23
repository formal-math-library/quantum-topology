/-
Wrong cubes made from the three links at the crossing of the kink.
-/
import Canon.Lemmas.Diagram.KinkCube.Colouring
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Knot.CubeOfResolutions.Family
import Canon.Lemmas.Knot.LinkUnion
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Translate

/-!
# Variants of the three links at the crossing of the kink

Facts that tell the cube of the kink from nearby wrong families: the rounded pictures are not
interchangeable, the diagram is positive, and a far circle added to one of the links changes
nothing in the ball.

## Main results

* `Diagram.KinkCube.carrier_ofTriple_inter`, `Diagram.KinkCube.carrier_ofTriple_diff`: the three
  links as a family.
* `Diagram.KinkCube.eq_of_isBallIsotopic_roundedPicture`.
* `Diagram.KinkCube.not_presents_kinkCode_false`.
* `Diagram.KinkCube.lobesWithCircle`: the two lobes and a circle far from the ball.
-/

open Set Metric Real Knot

open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

namespace KinkCube

open Example

/-- The three links as a family meet the ball in the rounded pictures. -/
theorem carrier_ofTriple_inter (j : ZMod 3) :
    (Knot.Link.ofTriple zeroLink oneKnot crossKnot j).carrier ∩ thirdTurn '' closedBall 0 1 =
      thirdTurn '' roundedPicture j := by
  fin_cases j
  · exact carrier_zeroLink_inter
  · exact carrier_oneKnot_inter
  · exact carrier_crossKnot_inter

/-- The three links as a family are the kink outside the ball. -/
theorem carrier_ofTriple_diff (j : ZMod 3) :
    (Knot.Link.ofTriple zeroLink oneKnot crossKnot j).carrier \ thirdTurn '' closedBall 0 1 =
      crossKnot.carrier \ thirdTurn '' closedBall 0 1 := by
  fin_cases j
  · exact carrier_zeroLink_diff
  · exact carrier_oneKnot_diff
  · rfl

/-- A rounded picture is isotopic to the picture with its own index only. -/
theorem eq_of_isBallIsotopic_roundedPicture {i j : ZMod 3}
    (h : IsBallIsotopic (skeinPicture i) (roundedPicture j)) : i = j := by
  obtain ⟨f, hf, hfi⟩ := h
  obtain ⟨g, hg, hgj⟩ := isBallIsotopic_roundedPicture j
  refine isBallIsotopic_skeinPicture_iff.1 ⟨f.trans g.symm, fun p hp => ?_, ?_⟩
  · show g.symm (f p) = p
    rw [hf p hp, Homeomorph.symm_apply_eq, hg p hp]
  · show (fun p => g.symm (f p)) '' skeinPicture i = skeinPicture j
    rw [← image_image g.symm f, hfi, ← hgj, image_image]
    simp

/-- A set whose part in the ball is a rounded picture meets the ball in no picture with another
index. -/
theorem eq_of_inter_eq {i j : ZMod 3} {S T : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : S ∩ thirdTurn '' closedBall 0 1 = thirdTurn '' roundedPicture j)
    (hT : IsBallIsotopic (skeinPicture i) T)
    (h : S ∩ thirdTurn '' closedBall 0 1 = thirdTurn '' T) : i = j := by
  rw [hS] at h
  exact eq_of_isBallIsotopic_roundedPicture
    (((image_eq_image thirdTurn.injective).1 h).symm ▸ hT)

/-- The crossing of the kink is positive. -/
theorem writhe_crossPlane : crossPlane.writhe = 1 := by
  have h0 : crossPlane (0 : Fin 1) 0 = 0 := (crossPlaneCurve_eq_zero_iff 0).2 sin_zero
  have hp : crossPlane (0 : Fin 1) π = 0 := (crossPlaneCurve_eq_zero_iff π).2 sin_pi
  rw [PlaneDiagram.writhe, crossPlane_crossings, finsum_mem_singleton]
  have h := crossPlane.localWrithe_eq_one (i := 0) (j := 0) (s := 0) (t := π) (h0.trans hp.symm)
    (kinkPlane_isOver_zero 0) (kinkPlane_not_isOver_pi 0) (by
      show 0 < planeDet (deriv crossPlaneCurve 0) (deriv crossPlaneCurve π)
      rw [deriv_crossPlaneCurve_of_sin_eq_zero sin_zero,
        deriv_crossPlaneCurve_of_sin_eq_zero sin_pi]
      simp [planeDet, kinkVelocity])
  rw [h0] at h
  exact h

/-- The code of the negative kink is not the code of the diagram, in either direction. -/
theorem not_presents_kinkCode_false (o : (kinkCode false).Orientation) :
    ¬ (kinkCode false).Presents o crossPlane := by
  intro h
  have h1 := h.writhe_eq
  rw [writhe_crossPlane] at h1
  have h2 : o.out ((0 : Fin 1), (1 : ZMod 4)) = !o.out ((0 : Fin 1), (0 : ZMod 4)) :=
    o.out_edge ((0 : Fin 1), (0 : ZMod 4))
  have h3 : (kinkCode false).writhe o = -1 := by
    refine (Fin.sum_univ_one fun c : Fin 1 => (kinkCode false).sign o c).trans ?_
    show (if (o.out ((0 : Fin 1), (0 : ZMod 4)) == o.out ((0 : Fin 1), (1 : ZMod 4))) != false
      then (1 : ℤ) else -1) = -1
    rw [h2]
    cases o.out ((0 : Fin 1), (0 : ZMod 4)) <;> rfl
  rw [h3] at h1
  norm_num at h1

/-- The crossing of the kink lies in the shadow of the inscribed cube. -/
theorem crossPlane_mem_shadow :
    crossPlane 0 π ∈ vertProj '' (thirdTurn '' {p | ∀ k, |p k| ≤ (√3)⁻¹}) := by
  refine ⟨0, ⟨0, fun k => by simp, by simp⟩, ?_⟩
  rw [crossPlane_apply, (crossPlaneCurve_eq_zero_iff π).2 sin_pi]
  ext k
  fin_cases k <;> simp [vertProj]

/-! ### A far circle -/

/-- The points of the lobes have first coordinate at most `2` in absolute value. -/
theorem abs_zeroCurve_le (j : Fin 2) (t : ℝ) : |zeroCurve j t 0| ≤ 2 := by
  rw [(zeroCurve_apply j t).1, abs_mul, abs_of_pos (roundAbs_pos _)]
  have h1 : |lobeSign j| = 1 := by fin_cases j <;> simp [lobeSign]
  rw [h1, one_mul]
  have h2 := roundAbs_sq (kinkU (t / 2))
  rcases lt_or_ge (kinkU (t / 2) ^ 2) (1 / 3) with h | h
  · have := blend_lt_third h
    nlinarith [roundAbs_pos (kinkU (t / 2))]
  · rw [blend_of_le (by linarith)] at h2
    nlinarith [roundAbs_pos (kinkU (t / 2)), kinkU_sq_le (t / 2)]

/-- The round circle about `(9, 0, 0)` misses the lobes. -/
theorem zeroLink_ne_translate_unknot (i : Fin 2) (j : Fin 1) (s t : ℝ) :
    zeroLink i s ≠ Knot.unknot.translate !₂[9, 0, 0] j t := by
  intro h
  have h0 : zeroCurve i s 0 = cos t + 9 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := abs_le.1 (abs_zeroCurve_le i s)
  linarith [neg_one_le_cos t, h1.2]

/-- The two lobes and a circle far from the ball. -/
def lobesWithCircle : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 :=
  zeroLink.append (Knot.unknot.translate !₂[9, 0, 0]) zeroLink_ne_translate_unknot

/-- The points of the two lobes with the far circle. -/
theorem mem_carrier_lobesWithCircle {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ lobesWithCircle.carrier ↔
      p ∈ zeroLink.carrier ∨ ∃ t, p = !₂[cos t + 9, sin t, 0] := by
  have hc : ∀ t : ℝ, Knot.unknot.translate (!₂[9, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 t =
      !₂[cos t + 9, sin t, 0] := fun t => by
    show (!₂[cos t, sin t, 0] : EuclideanSpace ℝ (Fin 3)) + !₂[9, 0, 0] = _
    ext k
    fin_cases k <;> simp
  simp only [Knot.Link.carrier, mem_iUnion, mem_range]
  constructor
  · rintro ⟨k, t, rfl⟩
    refine Fin.addCases (m := 2) (n := 1) (fun i => ?_) (fun j => ?_) k
    · exact Or.inl ⟨i, t, (Knot.Link.append_castAdd _ _ _ i t).symm⟩
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact Or.inr ⟨t, (Knot.Link.append_natAdd _ _ _ 0 t).trans (hc t)⟩
  · rintro (⟨i, t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨Fin.castAdd 1 i, t, Knot.Link.append_castAdd _ _ _ i t⟩
    · exact ⟨Fin.natAdd 2 (0 : Fin 1), t,
        (Knot.Link.append_natAdd zeroLink _ zeroLink_ne_translate_unknot 0 t).trans (hc t)⟩

/-- In the ball the lobes with the circle are the lobes. -/
theorem carrier_lobesWithCircle_inter :
    lobesWithCircle.carrier ∩ thirdTurn '' closedBall 0 1 = thirdTurn '' roundedPicture 0 := by
  rw [← carrier_zeroLink_inter, image_thirdTurn_closedBall]
  ext p
  simp only [mem_inter_iff, mem_carrier_lobesWithCircle]
  refine ⟨?_, fun h => ⟨Or.inl h.1, h.2⟩⟩
  rintro ⟨h | ⟨t, rfl⟩, hp⟩
  · exact ⟨h, hp⟩
  · rw [norm_le_one_iff_sq] at hp
    simp at hp
    nlinarith [neg_one_le_cos t, sq_nonneg (sin t)]

/-- Outside the ball the lobes with the circle are not the kink. -/
theorem carrier_lobesWithCircle_diff_ne :
    lobesWithCircle.carrier \ thirdTurn '' closedBall 0 1 ≠
      crossKnot.carrier \ thirdTurn '' closedBall 0 1 := by
  intro h
  have hp : (!₂[10, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      lobesWithCircle.carrier \ thirdTurn '' closedBall 0 1 := by
    refine ⟨mem_carrier_lobesWithCircle.2 (Or.inr ⟨0, by norm_num⟩), ?_⟩
    rw [image_thirdTurn_closedBall, norm_le_one_iff_sq]
    simp
  rw [h] at hp
  obtain ⟨t, ht⟩ := mem_carrier_crossKnot.1 hp.1
  have h0 : kinkU t = 10 := congrFun (congrArg WithLp.ofLp ht) 0
  nlinarith [kinkU_sq_le t]

/-- The band at the tip of the right lobe runs upwards. -/
theorem oneCurve_tip :
    oneCurve (-(π / 2)) = !₂[2, 0, 0] ∧ vertProj (deriv oneCurve (-(π / 2))) = !₂[0, 6] := by
  have hc : cos (-(π / 2)) = 0 := by simp
  have hu : kinkU (-(π / 2)) = -2 := by simp [kinkU]
  have hg : roundAbs 2 = 2 := by rw [roundAbs_of_le (by norm_num)]; norm_num
  refine ⟨by simp [oneCurve, hu, kinkQ], ?_⟩
  rw [← deriv_vertProj_comp (contDiff_oneCurve.differentiable (by simp) _)]
  have hg' : HasDerivAt (fun s => roundAbs (kinkU s))
      (deriv roundAbs (kinkU (-(π / 2))) * (2 * cos (-(π / 2)))) (-(π / 2)) :=
    HasDerivAt.comp (h₂ := roundAbs) _ (contDiff_roundAbs.differentiable (by simp) _).hasDerivAt
      (hasDerivAt_kinkU _)
  ext k
  fin_cases k
  · refine (deriv_vertProj_apply contDiff_oneCurve 0 0 (fun _ => rfl)
      (hasDerivAt_kinkU _).neg).trans ?_
    simp
  · refine (deriv_vertProj_apply contDiff_oneCurve 1 1 (fun _ => rfl)
      (hg'.mul (hasDerivAt_kinkQ_of_cos_eq_zero hc))).trans ?_
    simp [hu, hg]
    norm_num

end KinkCube

end Diagram
