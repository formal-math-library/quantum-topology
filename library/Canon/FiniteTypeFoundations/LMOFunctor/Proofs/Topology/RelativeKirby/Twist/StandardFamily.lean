/-
Moving a twist pair in standard position.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Twist.ImageFamily
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Twist.Standard

/-!
# Moving a twist pair in standard position

If the components other than the circle of a standard twist pair move by a family that stays off
the wall of the cylinder, and the cylinder moves up and down in the box, then the twisted tangle
moves along, and the two new tangles are again a standard twist pair.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsStandardTwist.exists_of_family`
-/

open Set Filter Topology Function Real
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

open StatementNotions.BlowDown

/-- The coordinate space of three real numbers. -/
private abbrev P3 : Type := ℝ × ℝ × ℝ

variable {a k : ℕ} {x₀ r z₀ h : ℝ}

section Moving

variable {z d : ℝ → ℝ}

/-- The times and points off the moving wall form an open set. -/
theorem isOpen_offWall (hzc : Continuous z) (hdc : Continuous d) :
    IsOpen {q : ℝ × P3 | q.2 ∉ ringWall x₀ r (z q.1) (d q.1)} := by
  have h1 : Continuous fun q : ℝ × P3 => (q.2.1 - x₀) ^ 2 + q.2.2.1 ^ 2 := by fun_prop
  exact ((isClosed_eq h1 continuous_const).inter (isClosed_le
    (continuous_snd.snd.snd.sub (hzc.comp continuous_fst)).abs
      (hdc.comp continuous_fst))).isOpen_compl

/-- The moving twists form a smooth family off the moving wall. -/
theorem contDiffOn_ringTwist (hd : ∀ u, 0 < d u) (hz : ContDiff ℝ ∞ z) (hdc : ContDiff ℝ ∞ d)
    (n : ℤ) : ContDiffOn ℝ ∞ (uncurry fun u => ringTwist x₀ r (z u) (d u) n)
      {q : ℝ × P3 | q.2 ∉ ringWall x₀ r (z q.1) (d q.1)} := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  have hc : Continuous fun q : ℝ × P3 => (q.2.1 - x₀) ^ 2 + q.2.2.1 ^ 2 := by fun_prop
  rcases lt_trichotomy ((q.2.1 - x₀) ^ 2 + q.2.2.1 ^ 2) (r ^ 2) with h' | h' | h'
  · have hφ : ContDiff ℝ ∞ fun q : ℝ × P3 => twistPhase n (z q.1) (d q.1) q.2.2.2 :=
      contDiff_const.mul (smoothTransition.contDiff.comp
        ((((contDiff_snd.snd.snd.sub (hz.comp contDiff_fst)).div (hdc.comp contDiff_fst)
          fun q => (hd q.1).ne').add contDiff_const).div_const _))
    have hs : ContDiff ℝ ∞ fun q : ℝ × P3 =>
        turnAbout x₀ (twistPhase n (z q.1) (d q.1) q.2.2.2) q.2 := by
      unfold turnAbout
      fun_prop
    refine hs.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h'] with p hp
    exact ringTwist_of_inside n hp
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    have h2 : d q.1 < |q.2.2.2 - z q.1| := lt_of_not_ge fun hz' => hq ⟨h', hz'⟩
    filter_upwards [(hdc.continuous.comp continuous_fst).continuousAt.eventually_lt
      (continuous_snd.snd.snd.sub (hz.continuous.comp continuous_fst)).abs.continuousAt h2]
      with p hp
    exact ringTwist_of_le_height (hd p.1) n (le_of_lt hp)
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h'] with p hp
    exact ringTwist_of_le_radius n (le_of_lt hp)

end Moving

/-- The circle is smooth in the height and the parameter. -/
theorem contDiff_ringPoint (x₀ r : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => ringPoint x₀ r q.1 q.2 := by
  unfold ringPoint
  fun_prop

/-- The framing is smooth in the half height and the parameter. -/
theorem contDiff_ringField (r : ℝ) (ε : ℤ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => ringField r q.1 ε q.2 := by
  unfold ringField
  fun_prop

/-- In standard position the twisted tangle is the image of the other components. -/
theorem IsStandardTwist.isImageUnder {S : FramedTangleB a (k + 1)} {S' : FramedTangleB a k}
    {j : Fin (k + 1)} {ε : ℤ} (hS : IsStandardTwist S S' j ε x₀ r z₀ h) :
    IsImageUnder (ringTwist x₀ r z₀ h (-ε)) (dropCircle S j) S' where
  size_eq := hS.size_eq
  arc i t ht := ⟨(hS.arc i t ht).2.1, (hS.arc i t ht).2.2⟩
  circle l t := ⟨(hS.circle l t).2.1, (hS.circle l t).2.2⟩

/-- **Moving a standard twist pair.**  Let the cylinder move inside the box to the heights
`z u ± d u` and let the other components move by the family `F`, off the wall.  The two tangles
follow by isotopies to a standard twist pair with the other components `F 1`. -/
theorem IsStandardTwist.exists_of_family {S : FramedTangleB a (k + 1)} {S' : FramedTangleB a k}
    {j : Fin (k + 1)} {ε : ℤ} (hS : IsStandardTwist S S' j ε x₀ r z₀ h) {z d : ℝ → ℝ}
    (hz : ContDiff ℝ ∞ z) (hdc : ContDiff ℝ ∞ d)
    (hbox : ∀ u, 0 < d u ∧ d u < z u ∧ z u + d u < S.height) (hz0 : z 0 = z₀) (hd0 : d 0 = h)
    {F : ℝ → FramedTangleB a k} (hF : FramedTangleB.IsSmoothFamily F)
    (hE : TangleB.HasFixedEnds fun s => (F s).toTangleB)
    (hF0 : IsImageUnder id (dropCircle S j) (F 0))
    (hFU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ (F u).carrier,
      p ∉ ringWall x₀ r (z u) (d u)) :
    ∃ (S₁ : FramedTangleB a (k + 1)) (S₁' : FramedTangleB a k),
      S.FixedEndIsotopic S₁ ∧ S'.FixedEndIsotopic S₁' ∧
      IsStandardTwist S₁ S₁' j ε x₀ r (z 1) (d 1) ∧ IsImageUnder id (F 1) (dropCircle S₁ j) := by
  obtain ⟨hr, hr1, -⟩ := hS.pos
  obtain ⟨hrx, hxw, -, -⟩ := hS.inside
  have hdp : ∀ u, 0 < d u := fun u => (hbox u).1
  have hw : ∀ s, (F s).width = S.width := fun s => (hF.1.1 s).trans hF0.size_eq.1
  have hh : ∀ s, (F s).height = S.height := fun s => (hF.1.2.1 s).trans hF0.size_eq.2
  -- the twisted side
  have h0 : IsImageUnder (ringTwist x₀ r (z 0) (d 0) (-ε)) (F 0) S' := by
    rw [hz0, hd0]
    refine ⟨⟨hS.size_eq.1.trans (hw 0).symm, hS.size_eq.2.trans (hh 0).symm⟩, fun i t ht => ?_,
      fun l t => ?_⟩
    · obtain ⟨e1, e2⟩ := hF0.arc i t ht
      rw [e1, e2, fderiv_id]
      exact hS.isImageUnder.arc i t ht
    · obtain ⟨e1, e2⟩ := hF0.circle l t
      rw [e1, e2, fderiv_id]
      exact hS.isImageUnder.circle l t
  obtain ⟨S₁', hS₁', hiso'⟩ := h0.exists_of_family hF hE
    (f := fun u => ringTwist x₀ r (z u) (d u) (-ε)) (isOpen_offWall hz.continuous hdc.continuous)
    hFU (contDiffOn_ringTwist hdp hz hdc _)
    (fun u => (Function.LeftInverse.injective (g := ringTwist x₀ r (z u) (d u) (-(-ε)))
      (ringTwist_ringTwist_neg x₀ r (z u) (d u) (-ε))).injOn)
    (fun u p hp => injective_fderiv_ringTwist (hdp u) _ hp)
    (fun u p _ hp => ringTwist_mem_openBox hr hr1 hrx (by rw [hw]; exact hxw) _ hp)
    (fun u p hp => by
      refine ringTwist_eventuallyEq_id (hdp u) _ ?_
      rw [hh] at hp
      rcases hp.2.2.2 with e | e <;> rw [e]
      · rw [zero_sub, abs_neg]
        exact (hbox u).2.1.trans_le (le_abs_self _)
      · exact (lt_sub_iff_add_lt'.2 (hbox u).2.2).trans_le (le_abs_self _))
  -- the side of the circle
  have hσ : ∀ s : ℝ, smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hoff : ∀ s, ∀ p ∈ (F (smoothTransition s)).carrier, ∀ t,
      p ≠ ringPoint x₀ r (z (smoothTransition s)) t := by
    rintro s p hp t rfl
    refine hFU _ (hσ s) _ hp ⟨?_, ?_⟩
    · show (x₀ + r * cos (2 * π * t) - x₀) ^ 2 + (r * sin (2 * π * t)) ^ 2 = r ^ 2
      linear_combination r ^ 2 * sin_sq_add_cos_sq (2 * π * t)
    · show |z _ - z _| ≤ d _
      rw [sub_self, abs_zero]
      exact (hdp _).le
  have hRper : ∀ c, Periodic (ringPoint x₀ r c) 1 := fun c t => by
    simp only [ringPoint, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  have hperF : ∀ c, Periodic (ringField r c ε) 1 := fun c t => by
    have e : (ε : ℝ) * (2 * π * (t + 1)) = ε * (2 * π * t) + ε * (2 * π) := by ring
    simp only [ringField, e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  let G : ℝ → FramedTangleB a (k + 1) := fun s =>
    { width := S.width
      height := S.height
      width_pos := S.width_pos
      height_pos := S.height_pos
      arc := (F (smoothTransition s)).arc
      circle := j.insertNth (ringPoint x₀ r (z (smoothTransition s)))
        (F (smoothTransition s)).circle
      arc_contDiff := (F _).arc_contDiff
      circle_contDiff := (Fin.forall_iff_succAbove j).2
        ⟨by simpa [comp_def] using
            (contDiff_ringPoint x₀ r).comp (contDiff_const.prodMk contDiff_id),
          fun l => by simpa using (F _).circle_contDiff l⟩
      circle_periodic := (Fin.forall_iff_succAbove j).2
        ⟨by simpa using hRper _, fun l => by simpa using (F _).circle_periodic l⟩
      arc_deriv_ne_zero := (F _).arc_deriv_ne_zero
      circle_deriv_ne_zero := (Fin.forall_iff_succAbove j).2
        ⟨fun t => by
          simp only [Fin.insertNth_apply_same]
          exact deriv_ringPoint_ne_zero hr.ne' t,
          fun l => by simpa using (F _).circle_deriv_ne_zero l⟩
      arc_injective := (F _).arc_injective
      circle_injective := (Fin.forall_iff_succAbove j).2
        ⟨(Fin.forall_iff_succAbove j).2 ⟨fun t ht t' ht' e => by
            simp only [Fin.insertNth_apply_same] at e
            refine ⟨rfl, (S.circle_injective j j t ht t' ht' ?_).2⟩
            simp only [ringPoint, Prod.mk.injEq] at e
            rw [hS.circle_eq, hS.circle_eq, ringPoint, ringPoint, e.1, e.2.1],
          fun l t ht t' ht' e => by
            simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at e
            exact absurd e.symm (hoff s _ ((F _).toTangleB.circle_mem_carrier l t') t)⟩,
          fun l => (Fin.forall_iff_succAbove j).2 ⟨fun t ht t' ht' e => by
            simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at e
            exact absurd e (hoff s _ ((F _).toTangleB.circle_mem_carrier l t) t'),
          fun l' t ht t' ht' e => by
            simp only [Fin.insertNth_apply_succAbove] at e
            exact ((F _).circle_injective l l' t ht t' ht' e).imp (congrArg _) id⟩⟩
      arc_ne_circle := fun i => (Fin.forall_iff_succAbove j).2
        ⟨fun t ht t' => by
          simpa using hoff s _ ((F _).toTangleB.arc_mem_carrier i ht) t',
          fun l => by simpa using (F _).arc_ne_circle i l⟩
      arc_mem_openBox := fun i t ht => by
        simpa only [hw, hh] using (F (smoothTransition s)).arc_mem_openBox i t ht
      circle_mem_openBox := (Fin.forall_iff_succAbove j).2
        ⟨fun t => by
          simp only [Fin.insertNth_apply_same, ringPoint]
          obtain ⟨h1, h2, h3⟩ := hbox (smoothTransition s)
          have hc := abs_le.1 (abs_cos_le_one (2 * π * t))
          have hs := abs_le.1 (abs_sin_le_one (2 * π * t))
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> nlinarith,
          fun l t => by
            simpa [hw, hh] using (F (smoothTransition s)).circle_mem_openBox l t⟩
      arc_zero_mem := fun i => by
        simpa only [hw, hh] using (F (smoothTransition s)).arc_zero_mem i
      arc_one_mem := fun i => by
        simpa only [hw, hh] using (F (smoothTransition s)).arc_one_mem i
      arcFrame := (F (smoothTransition s)).arcFrame
      circleFrame := j.insertNth (ringField r (d (smoothTransition s)) ε)
        (F (smoothTransition s)).circleFrame
      arcFrame_not_tangent := (F _).arcFrame_not_tangent
      arcFrame_zero := (F _).arcFrame_zero
      arcFrame_one := (F _).arcFrame_one
      arcFrame_contDiff := (F _).arcFrame_contDiff
      circleFrame_not_tangent := (Fin.forall_iff_succAbove j).2
        ⟨by simpa using ringField_ne_smul hr.ne' (hdp _).ne' ε,
          fun l => by simpa using (F _).circleFrame_not_tangent l⟩
      circleFrame_periodic := (Fin.forall_iff_succAbove j).2
        ⟨by simpa using hperF _, fun l => by simpa using (F _).circleFrame_periodic l⟩
      circleFrame_contDiff := (Fin.forall_iff_succAbove j).2
        ⟨by simpa [comp_def] using
            (contDiff_ringField r ε).comp (contDiff_const.prodMk contDiff_id),
          fun l => by simpa using (F _).circleFrame_contDiff l⟩ }
  have hσF : ContDiff ℝ ∞ fun q : ℝ × ℝ => (smoothTransition q.1, q.2) :=
    (smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hGfam : FramedTangleB.IsSmoothFamily G := by
    refine ⟨TangleB.IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl)
      (fun i => (hF.1.2.2.1 i).comp hσF) ?_, fun i => (hF.2.1 i).comp hσF, ?_⟩
    · refine (Fin.forall_iff_succAbove j).2 ⟨?_, fun l => ?_⟩
      · simpa [G, comp_def] using (contDiff_ringPoint x₀ r).comp
          ((hz.comp (smoothTransition.contDiff.comp contDiff_fst)).prodMk contDiff_snd)
      · simpa [G, comp_def] using (hF.1.2.2.2 l).comp hσF
    · refine (Fin.forall_iff_succAbove j).2 ⟨?_, fun l => ?_⟩
      · simpa [G, comp_def] using (contDiff_ringField r ε).comp
          ((hdc.comp (smoothTransition.contDiff.comp contDiff_fst)).prodMk contDiff_snd)
      · simpa [G, comp_def] using (hF.2.2 l).comp hσF
  refine ⟨G 1, S₁', ⟨G, hGfam, TangleB.HasFixedEnds.of_forall (fun s i => ?_) (fun s i => ?_), ?_,
    FramedTangleB.IsReparam.refl _⟩, hiso', ?_, ?_⟩
  · exact (hE _ i).1.trans (hE _ i).1.symm
  · exact (hE _ i).2.trans (hE _ i).2.symm
  · refine FramedTangleB.isReparam_of_eqOn rfl rfl (fun i t ht => ?_) ?_ (fun i t ht => ?_) ?_
    · show (F _).arc i t = _
      rw [smoothTransition.zero, (hF0.arc i t ht).1]
      rfl
    · refine (Fin.forall_iff_succAbove j).2 ⟨fun t => ?_, fun l t => ?_⟩
      · simp [G, smoothTransition.zero, hz0, hS.circle_eq]
      · simp only [G, smoothTransition.zero, Fin.insertNth_apply_succAbove]
        exact (hF0.circle l t).1
    · show (F _).arcFrame i t = _
      rw [smoothTransition.zero, (hF0.arc i t ht).2, fderiv_id]
      rfl
    · refine (Fin.forall_iff_succAbove j).2 ⟨fun t => ?_, fun l t => ?_⟩
      · simp [G, smoothTransition.zero, hd0, hS.frame_eq]
      · simp only [G, smoothTransition.zero, Fin.insertNth_apply_succAbove, (hF0.circle l t).2,
          fderiv_id]
        rfl
  · have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    exact {
      sign := hS.sign
      pos := ⟨hr, hr1, hdp 1⟩
      inside := ⟨hrx, hxw, (hbox 1).2.1, (hbox 1).2.2⟩
      circle_eq := fun t => by simp [G, smoothTransition.one]
      frame_eq := fun t => by simp [G, smoothTransition.one]
      size_eq := ⟨hS₁'.size_eq.1.trans (hw 1), hS₁'.size_eq.2.trans (hh 1)⟩
      arc := fun i t ht => by
        simp only [G, smoothTransition.one]
        exact ⟨hFU 1 h1 _ ((F 1).toTangleB.arc_mem_carrier i ht), hS₁'.arc i t ht⟩
      circle := fun l t => by
        simp only [G, smoothTransition.one, Fin.insertNth_apply_succAbove]
        exact ⟨hFU 1 h1 _ ((F 1).toTangleB.circle_mem_carrier l t), hS₁'.circle l t⟩ }
  · refine ⟨⟨(hw 1).symm, (hh 1).symm⟩, fun i t ht => ?_, fun l t => ?_⟩
    · simp [G, dropCircle, smoothTransition.one]
    · simp [G, dropCircle, smoothTransition.one]

end FiniteTypeFoundations.RelativeKirby

end
