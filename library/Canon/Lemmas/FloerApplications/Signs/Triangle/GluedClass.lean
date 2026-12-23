/-
The classes of triangles glued from a disc and a triangle that stand still near the neck.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.TRI.CornerNeck

/-!
# Classes of glued triangles

If a disc stands at the common vertex after a time and a triangle before one, then the map that
is the disc, moved by twice the depth `T`, deep in the end and the triangle elsewhere is exactly
a splice at a neck of depth `T`.  So it has the class spliced at that vertex, and its
multiplicities are the sums.

## Main results

* `FarFloer.Signs.exists_eq_spliceFirst`, `FarFloer.Signs.exists_eq_spliceSecond`,
  `FarFloer.Signs.exists_eq_spliceThird`: the glued maps, in the coordinates of the end.
* `FarFloer.Signs.eq_of_stripForm_eq`: a triangle is determined by its values on the strip.
-/

open Complex Metric Set HeegaardFloer FloerAnalysis
open scoped Real

noncomputable section

namespace FarFloer.Signs

variable {X : Type*} [TopologicalSpace X] {r : Circle} {T : ℝ}

/-- A point deep in an end has that depth as its height. -/
theorem discHeight_le_of_notMem {ρ : Circle} (hρ : (ρ : ℂ) * r = 1) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) ≠ r * (σ * I))
    (hzT : z ∉ endPoint r σ '' (univ ×ˢ Ioi T)) (hT : 0 ≤ T) :
    σ * discHeight ((ρ : ℂ) * z) ≤ Real.tanh (π * T) := by
  by_cases hz' : (z : ℂ) = r * -(σ * I)
  · have h0 : 0 ≤ Real.tanh (π * T) := by simpa using tanh_pi_mul_le hT
    rw [hz', ← mul_assoc, hρ, one_mul]
    rcases hσ with rfl | rfl <;> simp [discHeight_I, discHeight_neg_I] <;> linarith
  · obtain ⟨s, t, rfl⟩ := exists_endPoint_eq r hσ hz hz'
    rw [(discHeight_endPoint hρ _ s t).2]
    have ht : t ≤ T := not_lt.1 fun h => hzT ⟨(s, t), ⟨mem_univ _, h⟩, rfl⟩
    rcases hσ with rfl | rfl
    · simpa using tanh_pi_mul_le ht
    · simpa [Real.tanh_neg] using tanh_pi_mul_le ht

/-- **A glued map is a splice** at an incoming end, off its vertex. -/
theorem exists_incomingNeck_splice_eq {ρ : Circle} (hρ : (ρ : ℂ) * r = 1) {R : ℝ} (hT : 1 ≤ T)
    (hRT : R + 1 ≤ T) :
    ∃ (α : ℝ) (f g : ShiftProfile) (h : IsIncomingNeck α f g),
      ∀ (u₁ u₂ : C(closedBall (0 : ℂ) 1, X)) (m : X)
        (hn : u₁ (h.pinch ρ r).node₁ = u₂ (h.pinch ρ r).node₂),
        u₁ (h.pinch ρ r).node₁ = m →
        (∀ s t, t ≤ -R → u₁ (endPoint 1 (-1) (s, t)) = m) →
        (∀ s t, R ≤ t → u₂ (endPoint r (-1) (s, t)) = m) →
        (∀ s t, T - 1 < t → (h.pinch ρ r).splice u₁ u₂ hn (endPoint r (-1) (s, t)) =
          if T < t then u₁ (endPoint 1 (-1) (s, t - 2 * T)) else u₂ (endPoint r (-1) (s, t))) ∧
        ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ≠ r * -I →
          z ∉ endPoint r (-1) '' (univ ×ˢ Ioi (T - 1)) →
            (h.pinch ρ r).splice u₁ u₂ hn z = u₂ z := by
  set a := Real.tanh (π * -(T + 1)) with ha
  set α := Real.tanh (π * -T) with hα
  set b := Real.tanh (π * -(T - 1)) with hb
  have haα : a < α := strictMono_tanh (by nlinarith [Real.pi_pos])
  have hαb : α < b := strictMono_tanh (by nlinarith [Real.pi_pos])
  have hb0 : b ≤ 0 := by simpa [hb] using tanh_pi_mul_le (show -(T - 1) ≤ 0 by linarith)
  have hc := abs_lt.1 (abs_shiftParam_lt (2 * T))
  set f := ShiftProfile.ramp (shiftParam (2 * T)) (-1) a α haα ⟨hc.1, hc.2.le⟩
    ⟨le_rfl, by norm_num⟩ (Real.neg_one_lt_tanh _).le (Real.tanh_lt_one _).le with hf
  set g := ShiftProfile.rampUp α b hαb (hb0.trans zero_le_one) with hg
  have hfa := ShiftProfile.ramp_apply (shiftParam (2 * T)) (-1) a α haα ⟨hc.1, hc.2.le⟩
    ⟨le_rfl, by norm_num⟩ (Real.neg_one_lt_tanh _).le (Real.tanh_lt_one _).le
  have hga := ShiftProfile.rampUp_apply α b hαb (hb0.trans zero_le_one)
  have h : IsIncomingNeck α f g := ⟨fun t ht => (hfa t).2.2 ht.1, fun t ht => (hga t).2.1 ht.2,
    fun t => (hga t).1, fun t ht => (hga t).2.2 (hb0.trans ht.1)⟩
  refine ⟨α, f, g, h, fun u₁ u₂ m hn hm h₁ h₂ => ⟨fun s t ht => ?_, fun z hz hzT => ?_⟩⟩
  swap
  · have hh : b ≤ discHeight ((ρ : ℂ) * z) := by
      have := discHeight_le_of_notMem hρ (Or.inr rfl) (by simpa using hz) hzT (by linarith)
      rw [hb, mul_neg, Real.tanh_neg]
      linarith
    rw [Pinch.splice_of_mem_upper (show z ∈ (h.pinch ρ r).upper from hαb.le.trans hh)]
    refine congrArg u₂ (Subtype.ext ((coe_discShift g ρ r z).trans ?_))
    rw [discShiftFun_eq_self g ((hga _).2.2 hh), ← mul_assoc, mul_comm (r : ℂ), hρ, one_mul]
  have hmove : ∀ (k : ShiftProfile) (r' : Circle) (τ : ℝ),
      k.toFun (Real.tanh (π * (-1 * t))) = shiftParam τ →
      discShift k ρ r' (endPoint r (-1) (s, t)) = endPoint r' (-1) (s, t - τ) := fun k r' τ e => by
    refine Subtype.ext ((coe_discShift k ρ r' _).trans ?_)
    rw [(discHeight_endPoint hρ _ s t).1, discShiftFun_stripMap s _ e]
    simp only [endPoint]
    ring_nf
  have hnorm : ‖(ρ : ℂ) * endPoint r (-1) (s, t)‖ ≤ 1 := by
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 (endPoint r (-1) (s, t)).2
  rcases le_or_gt T t with hTt | htT
  · rw [Pinch.splice_of_mem_lower (show endPoint r (-1) (s, t) ∈ (h.pinch ρ r).lower by
      change discHeight ((ρ : ℂ) * endPoint r (-1) (s, t)) ≤ α
      rw [(discHeight_endPoint hρ _ s t).2]
      exact tanh_pi_mul_le (by linarith))]
    change u₁ (discShift f ρ 1 _) = _
    rcases le_or_gt (T + 1) t with hfar | hnear
    · rw [if_pos (by linarith : T < t),
        hmove f 1 (2 * T) ((hfa _).2.1 (tanh_pi_mul_le (by linarith)))]
    · have hw : (if T < t then u₁ (endPoint 1 (-1) (s, t - 2 * T))
          else u₂ (endPoint r (-1) (s, t))) = m := by
        split_ifs
        · exact h₁ s _ (by linarith)
        · exact h₂ s _ (by linarith)
      rw [hw]
      obtain ⟨hval, -, -⟩ := hfa (Real.tanh (π * (-1 * t)))
      rw [uIcc_comm, uIcc_of_le hc.1.le] at hval
      by_cases hnode : f.toFun (Real.tanh (π * (-1 * t))) = -1
      · rw [← hm]
        refine congrArg u₁ (Subtype.ext ((coe_discShift f ρ 1 _).trans ?_))
        rw [discShiftFun_eq_I f hnorm (by rw [(discHeight_endPoint hρ _ s t).2]; exact hnode)]
        rfl
      · obtain ⟨τ, hτ⟩ := exists_shiftParam_eq (abs_lt.2
          ⟨lt_of_le_of_ne hval.1 (Ne.symm hnode), hval.2.trans_lt hc.2⟩)
        have hle : 2 * T ≤ τ := le_of_shiftParam_le (hτ.le.trans hval.2)
        rw [hmove f 1 τ hτ.symm]
        exact h₁ s _ (by linarith)
  · rw [if_neg (by linarith : ¬T < t),
      Pinch.splice_of_mem_upper (show endPoint r (-1) (s, t) ∈ (h.pinch ρ r).upper by
      change α ≤ discHeight ((ρ : ℂ) * endPoint r (-1) (s, t))
      rw [(discHeight_endPoint hρ _ s t).2]
      exact tanh_pi_mul_le (by linarith))]
    change u₂ (discShift g ρ r _) = _
    rw [h₂ s t (by linarith)]
    by_cases hnode : g.toFun (Real.tanh (π * (-1 * t))) = 1
    · rw [← hm, hn]
      refine congrArg u₂ (Subtype.ext ((coe_discShift g ρ r _).trans ?_))
      rw [discShiftFun_eq_neg_I g hnorm (by rw [(discHeight_endPoint hρ _ s t).2]; exact hnode)]
      rfl
    · have h0 := (hga (Real.tanh (π * (-1 * t)))).1
      obtain ⟨τ, hτ⟩ := exists_shiftParam_eq (abs_lt.2
        ⟨(show (-1 : ℝ) < 0 by norm_num).trans_le h0, lt_of_le_of_ne (g.mem _).2 hnode⟩)
      have hle : τ ≤ 0 := le_of_shiftParam_le (by
        rw [hτ]
        simpa [shiftParam] using h0)
      rw [hmove g r τ hτ.symm]
      exact h₂ s _ (by linarith)

/-- **A glued map is a splice** at the outgoing end, off its vertex. -/
theorem exists_outgoingNeck_splice_eq {R : ℝ} (hT : 1 ≤ T) (hRT : R + 1 ≤ T) :
    ∃ (α : ℝ) (f g : ShiftProfile) (h : IsOutgoingNeck α f g),
      ∀ (u₁ u₂ : C(closedBall (0 : ℂ) 1, X)) (m : X)
        (hn : u₁ h.pinch.node₁ = u₂ h.pinch.node₂),
        u₁ h.pinch.node₁ = m →
        (∀ s t, R ≤ t → u₁ (endPoint 1 1 (s, t)) = m) →
        (∀ s t, t ≤ -R → u₂ (endPoint 1 1 (s, t)) = m) →
        (∀ s t, T - 1 < t → h.pinch.splice u₁ u₂ hn (endPoint 1 1 (s, t)) =
          if T < t then u₂ (endPoint 1 1 (s, t - 2 * T)) else u₁ (endPoint 1 1 (s, t))) ∧
        ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ≠ I →
          z ∉ endPoint 1 1 '' (univ ×ˢ Ioi (T - 1)) → h.pinch.splice u₁ u₂ hn z = u₁ z := by
  set a := Real.tanh (π * (T - 1)) with ha
  set α := Real.tanh (π * T) with hα
  set b := Real.tanh (π * (T + 1)) with hb
  have haα : a < α := strictMono_tanh (by nlinarith [Real.pi_pos])
  have hαb : α < b := strictMono_tanh (by nlinarith [Real.pi_pos])
  have ha0 : 0 ≤ a := by simpa [ha] using tanh_pi_mul_le (show 0 ≤ T - 1 by linarith)
  have hc := abs_lt.1 (abs_shiftParam_lt (-(2 * T)))
  set f := ShiftProfile.rampDown a α haα ((by norm_num : (-1 : ℝ) ≤ 0).trans ha0) with hf
  set g := ShiftProfile.ramp 1 (shiftParam (-(2 * T))) α b hαb ⟨by norm_num, le_rfl⟩
    ⟨hc.1.le, hc.2⟩ (Real.neg_one_lt_tanh _).le (Real.tanh_lt_one _).le with hg
  have hga := ShiftProfile.ramp_apply 1 (shiftParam (-(2 * T))) α b hαb ⟨by norm_num, le_rfl⟩
    ⟨hc.1.le, hc.2⟩ (Real.neg_one_lt_tanh _).le (Real.tanh_lt_one _).le
  have hfa := ShiftProfile.rampDown_apply a α haα ((by norm_num : (-1 : ℝ) ≤ 0).trans ha0)
  have h : IsOutgoingNeck α f g := ⟨fun t ht => (hfa t).2.2 ht.1, fun t ht => (hga t).2.1 ht.2,
    fun t => (hfa t).1, fun t ht => (hfa t).2.1 (ht.2.trans ha0)⟩
  have hρ : ((1 : Circle) : ℂ) * (1 : Circle) = 1 := by simp
  refine ⟨α, f, g, h, fun u₁ u₂ m hn hm h₁ h₂ => ⟨fun s t ht => ?_, fun z hz hzT => ?_⟩⟩
  swap
  · have hh : discHeight (((1 : Circle) : ℂ) * z) ≤ a := by
      simpa [ha] using
        discHeight_le_of_notMem hρ (Or.inl rfl) (by simpa using hz) hzT (by linarith)
    rw [Pinch.splice_of_mem_lower (show z ∈ h.pinch.lower from hh.trans haα.le)]
    refine congrArg u₁ (Subtype.ext ((coe_discShift f 1 1 z).trans ?_))
    rw [discShiftFun_eq_self f ((hfa _).2.1 hh), ← mul_assoc, hρ, one_mul]
  have hmove : ∀ (k : ShiftProfile) (τ : ℝ),
      k.toFun (Real.tanh (π * (1 * t))) = shiftParam τ →
      discShift k 1 1 (endPoint 1 1 (s, t)) = endPoint 1 1 (s, t + τ) := fun k τ e => by
    refine Subtype.ext ((coe_discShift k 1 1 _).trans ?_)
    rw [(discHeight_endPoint hρ _ s t).1, discShiftFun_stripMap s _ e]
    simp only [endPoint]
    ring_nf
  have hnorm : ‖((1 : Circle) : ℂ) * endPoint 1 1 (s, t)‖ ≤ 1 := by
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 (endPoint 1 1 (s, t)).2
  rcases le_or_gt t T with htT | hTt
  · rw [if_neg (not_lt.2 htT),
      Pinch.splice_of_mem_lower (show endPoint 1 1 (s, t) ∈ h.pinch.lower by
      change discHeight (((1 : Circle) : ℂ) * endPoint 1 1 (s, t)) ≤ α
      rw [(discHeight_endPoint hρ _ s t).2]
      exact tanh_pi_mul_le (by linarith))]
    change u₁ (discShift f 1 1 _) = _
    rw [h₁ s t (by linarith)]
    by_cases hnode : f.toFun (Real.tanh (π * (1 * t))) = -1
    · rw [← hm]
      refine congrArg u₁ (Subtype.ext ((coe_discShift f 1 1 _).trans ?_))
      rw [discShiftFun_eq_I f hnorm (by rw [(discHeight_endPoint hρ _ s t).2]; exact hnode)]
      rfl
    · have h0 := (hfa (Real.tanh (π * (1 * t)))).1
      obtain ⟨τ, hτ⟩ := exists_shiftParam_eq (abs_lt.2
        ⟨lt_of_le_of_ne (f.mem _).1 (Ne.symm hnode), h0.trans_lt zero_lt_one⟩)
      have hle : 0 ≤ τ := le_of_shiftParam_le (by
        rw [hτ]
        simpa [shiftParam] using h0)
      rw [hmove f τ hτ.symm]
      exact h₁ s _ (by linarith)
  · rw [if_pos hTt, Pinch.splice_of_mem_upper (show endPoint 1 1 (s, t) ∈ h.pinch.upper by
      change α ≤ discHeight (((1 : Circle) : ℂ) * endPoint 1 1 (s, t))
      rw [(discHeight_endPoint hρ _ s t).2]
      exact tanh_pi_mul_le (by linarith))]
    change u₂ (discShift g 1 1 _) = _
    rcases le_or_gt (T + 1) t with hfar | hnear
    · rw [hmove g (-(2 * T)) ((hga _).2.2 (tanh_pi_mul_le (by linarith))), ← sub_eq_add_neg]
    · rw [h₂ s _ (by linarith)]
      obtain ⟨hval, -, -⟩ := hga (Real.tanh (π * (1 * t)))
      rw [uIcc_comm, uIcc_of_le hc.2.le] at hval
      by_cases hnode : g.toFun (Real.tanh (π * (1 * t))) = 1
      · rw [← hm, hn]
        refine congrArg u₂ (Subtype.ext ((coe_discShift g 1 1 _).trans ?_))
        rw [discShiftFun_eq_neg_I g hnorm (by rw [(discHeight_endPoint hρ _ s t).2]; exact hnode)]
        rfl
      · obtain ⟨τ, hτ⟩ := exists_shiftParam_eq (abs_lt.2
          ⟨hc.1.trans_le hval.1, lt_of_le_of_ne hval.2 hnode⟩)
        have hle : τ ≤ -(2 * T) := le_of_shiftParam_le (hval.1.trans hτ.ge)
        rw [hmove g τ hτ.symm]
        exact h₂ s _ (by linarith)

variable {Ta Tb Tc : Set X} {x x' y y' v v' : X} {u₁ u₂ w w' : C(closedBall (0 : ℂ) 1, X)} {R : ℝ}

/-- **A disc glued in front of a triangle at the first vertex** is a map of the spliced class. -/
theorem exists_eq_spliceFirst (h₁ : IsWhitneyDisk Ta Tb x x' u₁)
    (h₂ : IsWhitneyTriangle Ta Tb Tc x' y v u₂) (hT : 1 ≤ T) (hRT : R + 1 ≤ T)
    (hs₁ : ∀ s t, t ≤ -R → u₁ (endPoint 1 (-1) (s, t)) = x')
    (hs₂ : ∀ s t, R ≤ t → u₂ (endPoint 1 (-1) (s, t)) = x') :
    ∃ (w : C(closedBall (0 : ℂ) 1, X)) (hw : IsWhitneyTriangle Ta Tb Tc x y v w),
      (Quot.mk _ ⟨w, hw⟩ : TriangleClass Ta Tb Tc x y v) =
        spliceFirst (Quot.mk _ ⟨u₁, h₁⟩) (Quot.mk _ ⟨u₂, h₂⟩) ∧
      (∀ s t, T - 1 < t → w (endPoint 1 (-1) (s, t)) =
        if T < t then u₁ (endPoint 1 (-1) (s, t - 2 * T)) else u₂ (endPoint 1 (-1) (s, t))) ∧
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ≠ -I →
        z ∉ endPoint 1 (-1) '' (univ ×ˢ Ioi (T - 1)) → w z = u₂ z := by
  obtain ⟨α, f, g, h, hsp⟩ :=
    exists_incomingNeck_splice_eq (X := X) (ρ := 1) (r := 1) (by simp) hT hRT
  have hn := h.fits_first.eq_node (boundaryIn_discBoundary.2 h₁)
    (boundaryIn_triangleBoundary.2 h₂)
  obtain ⟨hin, hoff⟩ :=
    hsp u₁ u₂ x' hn (h₁.2.1 _ (by simp [IsIncomingNeck.pinch, shiftPinch, turnedI])) hs₁ hs₂
  exact ⟨_, h.isWhitneyTriangle_first h₁ h₂ hn, (spliceFirst_eq h h₁ h₂ hn).symm, hin,
    by simpa using hoff⟩

/-- **A disc glued to a triangle at the second vertex** is a map of the spliced class. -/
theorem exists_eq_spliceSecond (h₁ : IsWhitneyDisk Tb Tc y y' u₁)
    (h₂ : IsWhitneyTriangle Ta Tb Tc x y' v u₂) (hT : 1 ≤ T) (hRT : R + 1 ≤ T)
    (hs₁ : ∀ s t, t ≤ -R → u₁ (endPoint 1 (-1) (s, t)) = y')
    (hs₂ : ∀ s t, R ≤ t → u₂ (endPoint circleNegI (-1) (s, t)) = y') :
    ∃ (w : C(closedBall (0 : ℂ) 1, X)) (hw : IsWhitneyTriangle Ta Tb Tc x y v w),
      (Quot.mk _ ⟨w, hw⟩ : TriangleClass Ta Tb Tc x y v) =
        spliceSecond (Quot.mk _ ⟨u₁, h₁⟩) (Quot.mk _ ⟨u₂, h₂⟩) ∧
      (∀ s t, T - 1 < t → w (endPoint circleNegI (-1) (s, t)) =
        if T < t then u₁ (endPoint 1 (-1) (s, t - 2 * T))
          else u₂ (endPoint circleNegI (-1) (s, t))) ∧
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ≠ -1 →
        z ∉ endPoint circleNegI (-1) '' (univ ×ˢ Ioi (T - 1)) → w z = u₂ z := by
  obtain ⟨α, f, g, h, hsp⟩ := exists_incomingNeck_splice_eq (X := X) (ρ := circleI)
    (r := circleNegI) (by simp [circleI, circleNegI]) hT hRT
  have hn := h.fits_second.eq_node (boundaryIn_discBoundary.2 h₁)
    (boundaryIn_triangleBoundary.2 h₂)
  obtain ⟨hin, hoff⟩ :=
    hsp u₁ u₂ y' hn (h₁.2.1 _ (by simp [IsIncomingNeck.pinch, shiftPinch, turnedI])) hs₁ hs₂
  have hr : ((circleNegI : Circle) : ℂ) * -I = -1 := by simp [circleNegI]
  rw [hr] at hoff
  exact ⟨_, h.isWhitneyTriangle_second h₁ h₂ hn, (spliceSecond_eq h h₁ h₂ hn).symm, hin, hoff⟩

/-- **A triangle followed by a disc at the third vertex** is a map of the spliced class. -/
theorem exists_eq_spliceThird (h₁ : IsWhitneyTriangle Ta Tb Tc x y v' u₁)
    (h₂ : IsWhitneyDisk Ta Tc v' v u₂) (hT : 1 ≤ T) (hRT : R + 1 ≤ T)
    (hs₁ : ∀ s t, R ≤ t → u₁ (endPoint 1 1 (s, t)) = v')
    (hs₂ : ∀ s t, t ≤ -R → u₂ (endPoint 1 1 (s, t)) = v') :
    ∃ (w : C(closedBall (0 : ℂ) 1, X)) (hw : IsWhitneyTriangle Ta Tb Tc x y v w),
      (Quot.mk _ ⟨w, hw⟩ : TriangleClass Ta Tb Tc x y v) =
        spliceThird (Quot.mk _ ⟨u₁, h₁⟩) (Quot.mk _ ⟨u₂, h₂⟩) ∧
      (∀ s t, T - 1 < t → w (endPoint 1 1 (s, t)) =
        if T < t then u₂ (endPoint 1 1 (s, t - 2 * T)) else u₁ (endPoint 1 1 (s, t))) ∧
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ≠ I →
        z ∉ endPoint 1 1 '' (univ ×ˢ Ioi (T - 1)) → w z = u₁ z := by
  obtain ⟨α, f, g, h, hsp⟩ := exists_outgoingNeck_splice_eq (X := X) hT hRT
  have hn := h.fits_third.eq_node (boundaryIn_triangleBoundary.2 h₁)
    (boundaryIn_discBoundary.2 h₂)
  obtain ⟨hin, hoff⟩ :=
    hsp u₁ u₂ v' hn (h₁.2.2.1 _ (by simp [IsOutgoingNeck.pinch, shiftPinch, turnedI])) hs₁ hs₂
  exact ⟨_, h.isWhitneyTriangle_third h₁ h₂ hn, (spliceThird_eq h h₁ h₂ hn).symm, hin, hoff⟩

/-- A point of an end of the unturned strip. -/
theorem endPoint_one (σ : ℝ) (s : Icc (0 : ℝ) 1) (t : ℝ) :
    endPoint 1 σ (s, t) = GLUB.stripPointIn s (σ * t) :=
  Subtype.ext (by simp [endPoint, GLUB.stripPointIn, StripPath.stripPoint, StripPath.stripPair])

/-- A point off the vertices `±i` is a point of the strip. -/
theorem exists_stripPointIn_eq {z : closedBall (0 : ℂ) 1} (h : (z : ℂ) ≠ I) (h' : (z : ℂ) ≠ -I) :
    ∃ s t, GLUB.stripPointIn s t = z := by
  obtain ⟨s, t, e⟩ := exists_endPoint_eq 1 (σ := 1) (Or.inl rfl) (z := z) (by simpa using h)
    (by simpa using h')
  exact ⟨s, t, by rw [← e, endPoint_one, one_mul]⟩

/-- The origin of the strip is the vertex `-1`. -/
theorem coe_stripPointIn_zero {s : Icc (0 : ℝ) 1} (hs : (s : ℝ) = 0) :
    (GLUB.stripPointIn s 0 : ℂ) = -1 := by
  change stripMap (StripPath.stripPair (0, s)) = -1
  have h : (1 : ℂ) + I ≠ 0 := fun e => by simpa using congrArg Complex.re e
  simp [StripPath.stripPair, hs, stripMap]
  field_simp
  linear_combination I_mul_I

/-- Triangles with the same vertices that agree on the strip without the origin are equal. -/
theorem eq_of_stripForm_eq (hw : IsWhitneyTriangle Ta Tb Tc x y v w)
    (hw' : IsWhitneyTriangle Ta Tb Tc x y v w')
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (s, t) ≠ (0 : ℝ × ℝ) →
      stripForm w (s, t) = stripForm w' (s, t)) : w = w' := by
  refine ContinuousMap.ext fun z => ?_
  by_cases h₁ : (z : ℂ) = I
  · rw [hw.2.2.1 z h₁, hw'.2.2.1 z h₁]
  by_cases h₂ : (z : ℂ) = -I
  · rw [hw.1 z h₂, hw'.1 z h₂]
  obtain ⟨s, t, rfl⟩ := exists_stripPointIn_eq h₁ h₂
  by_cases h0 : ((s : ℝ), t) = (0 : ℝ × ℝ)
  · obtain ⟨hs0, rfl⟩ := Prod.mk.injEq .. ▸ h0
    rw [hw.2.1 _ (coe_stripPointIn_zero hs0), hw'.2.1 _ (coe_stripPointIn_zero hs0)]
  · rw [GLUB.apply_stripPointIn, GLUB.apply_stripPointIn, h _ s.2 _ h0]

end FarFloer.Signs
