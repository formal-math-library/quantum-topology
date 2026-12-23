/-
The necks deep in an end, in the coordinate of the strip there.
-/
import Canon.Lemmas.FloerAnalysis.TR.TranslationAction
import Canon.Lemmas.FloerAnalysis.TRI.CornerModel
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSplice

/-!
# Necks deep in an end

In the coordinate of the strip at a vertex of the disc the height is `tanh (π t)`, so that a
height is a depth in the end and a length is a translation.  The pinch whose lengths are `0`
above the depth `d - 1`, a translation by `τ` below `d + 1` and pinched at `d` splices a disc
translated by `τ` into the end: it has the three properties of `IsSplicedEnd`.

## Main results

* `FloerAnalysis.discHeight_stripMap`: the height in the coordinate of the strip.
* `FloerAnalysis.exists_isIncomingNeck_isSplicedEnd`,
  `FloerAnalysis.exists_isOutgoingNeck_isSplicedEnd`: the necks.
-/

open Complex Filter Set Topology HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- The hyperbolic tangent is strictly increasing. -/
theorem strictMono_tanh : StrictMono Real.tanh := fun a b hab => by
  by_contra hcon
  have h := (Real.artanh_le_artanh_iff (x := Real.tanh b) (y := Real.tanh a)
    ⟨Real.neg_one_lt_tanh b, Real.tanh_lt_one b⟩ ⟨Real.neg_one_lt_tanh a, Real.tanh_lt_one a⟩).2
      (not_lt.1 hcon)
  rw [Real.artanh_tanh, Real.artanh_tanh] at h
  linarith

/-- The height of a point of the strip is the hyperbolic tangent of `π` times its second
coordinate. -/
theorem discHeight_stripMap {w : ℂ} (h : w.re ∈ Icc (0 : ℝ) 1) :
    discHeight (stripMap w) = Real.tanh (π * w.im) := by
  have hE := exp_pi_I_mul_add_I_ne_zero h.1 h.2
  have hne := one_sub_I_mul_ne_zero (stripMap_ne_neg_I hE)
  have hab : Real.exp (π * w.im) * Real.exp (-(π * w.im)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hP := congrArg normSq (halfPlanePoint_stripMap hE)
  have hexp : normSq (cexp (π * I * w)) = Real.exp (-(π * w.im)) * Real.exp (-(π * w.im)) := by
    rw [normSq_eq_norm_sq, Complex.norm_exp, pow_two]
    simp
  rw [hexp, halfPlanePoint, map_div₀, map_mul, Complex.normSq_I, one_mul,
    div_eq_iff (normSq_pos.2 hne).ne'] at hP
  rw [discHeight, Real.tanh_eq]
  have hA0 : 0 < Real.exp (π * w.im) := Real.exp_pos _
  generalize stripMap w = z at hP hne ⊢
  generalize Real.exp (-(π * w.im)) = B at hP hab ⊢
  generalize Real.exp (π * w.im) = A at hab hA0 ⊢
  have hA : A ≠ 0 := hA0.ne'
  have hB : B = A⁻¹ := eq_inv_of_mul_eq_one_right hab
  subst hB
  have hpos : (0 : ℝ) < 1 + normSq z := by linarith [normSq_nonneg z]
  have hs : A + A⁻¹ ≠ 0 := (add_pos hA0 (inv_pos.2 hA0)).ne'
  simp only [normSq_apply, add_re, sub_re, one_re, mul_re, I_re, I_im, zero_mul, one_mul, add_im,
    sub_im, one_im, mul_im, zero_add, zero_sub] at hP hpos ⊢
  rw [div_eq_div_iff hpos.ne' hs]
  field_simp at hP ⊢
  linarith

/-- A point of the disc off the two vertices of an end has coordinates there. -/
theorem exists_endPoint_eq (r : Circle) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {z : Metric.closedBall (0 : ℂ) 1} (h : (z : ℂ) ≠ (r : ℂ) * (σ * I))
    (h' : (z : ℂ) ≠ (r : ℂ) * -(σ * I)) :
    ∃ (s : Icc (0 : ℝ) 1) (t : ℝ), endPoint r σ (s, t) = z := by
  have hr0 : (r : ℂ) ≠ 0 := Circle.coe_ne_zero r
  set w := stripInv ((r : ℂ)⁻¹ * z) with hw
  have hn : ‖(r : ℂ)⁻¹ * z‖ ≤ 1 := by
    rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
    exact mem_closedBall_zero_iff.1 z.2
  have hnI : (r : ℂ)⁻¹ * z ≠ -I ∧ (r : ℂ)⁻¹ * z ≠ I := by
    constructor <;> intro e <;> rw [inv_mul_eq_iff_eq_mul₀ hr0] at e <;>
      rcases hσ with rfl | rfl <;> simp_all
  refine ⟨⟨w.re, re_stripInv_mem hn hnI.1 hnI.2⟩, σ * w.im, Subtype.ext ?_⟩
  have h2 : σ * (σ * w.im) = w.im := by rcases hσ with rfl | rfl <;> ring
  simp only [endPoint, h2, re_add_im]
  rw [hw, stripMap_stripInv_of_ne hn hnI.1 hnI.2, mul_inv_cancel_left₀ hr0]

/-- The height of a point of an end, in the coordinate turned back. -/
theorem discHeight_endPoint {ρ r : Circle} (hρ : (ρ : ℂ) * r = 1) (σ : ℝ)
    (s : Icc (0 : ℝ) 1) (t : ℝ) :
    (ρ : ℂ) * endPoint r σ (s, t) = stripMap ((s : ℝ) + (σ * t : ℝ) * I) ∧
      discHeight ((ρ : ℂ) * endPoint r σ (s, t)) = Real.tanh (π * (σ * t)) := by
  have e : (ρ : ℂ) * endPoint r σ (s, t) = stripMap ((s : ℝ) + (σ * t : ℝ) * I) := by
    simp only [endPoint]
    rw [← mul_assoc, hρ, one_mul]
  refine ⟨e, ?_⟩
  rw [e, discHeight_stripMap (by simp)]
  simp

namespace ShiftProfile

/-- The length that is `c` up to `a` and `c'` from `b` on, linear between. -/
def ramp (c c' a b : ℝ) (hab : a < b) (hc : c ∈ Ioc (-1 : ℝ) 1) (hc' : c' ∈ Ico (-1 : ℝ) 1)
    (ha : -1 ≤ a) (hb : b ≤ 1) : ShiftProfile where
  toFun := ⟨fun t => c + (c' - c) * (projIcc (0 : ℝ) 1 zero_le_one ((t - a) / (b - a)) : ℝ),
    by fun_prop⟩
  mem t := by
    have h := (projIcc (0 : ℝ) 1 zero_le_one ((t - a) / (b - a))).2
    simp only [ContinuousMap.coe_mk]
    constructor <;> nlinarith [h.1, h.2, hc.1, hc.2, hc'.1, hc'.2]
  lt_one := by
    simp [projIcc_of_right_le zero_le_one
      ((one_le_div (sub_pos.2 hab)).2 (by linarith : b - a ≤ 1 - a)), hc'.2]
  neg_one_lt := by
    simp [projIcc_of_le_left zero_le_one
      (div_nonpos_of_nonpos_of_nonneg (by linarith : -1 - a ≤ 0) (sub_pos.2 hab).le), hc.1]

/-- The values of `ramp` lie between the two given ones, the first up to `a` and the second from
`b` on. -/
theorem ramp_apply (c c' a b : ℝ) (hab : a < b) (hc : c ∈ Ioc (-1 : ℝ) 1)
    (hc' : c' ∈ Ico (-1 : ℝ) 1) (ha : -1 ≤ a) (hb : b ≤ 1) (t : ℝ) :
    (ramp c c' a b hab hc hc' ha hb).toFun t ∈ uIcc c c' ∧
      (t ≤ a → (ramp c c' a b hab hc hc' ha hb).toFun t = c) ∧
      (b ≤ t → (ramp c c' a b hab hc hc' ha hb).toFun t = c') := by
  refine ⟨?_, fun ht => ?_, fun ht => ?_⟩
  · have h := (projIcc (0 : ℝ) 1 zero_le_one ((t - a) / (b - a))).2
    rw [mem_uIcc]
    simp only [ramp, ContinuousMap.coe_mk]
    rcases le_total c c' with hle | hle
    · exact Or.inl ⟨by nlinarith [h.1, h.2], by nlinarith [h.1, h.2]⟩
    · exact Or.inr ⟨by nlinarith [h.1, h.2], by nlinarith [h.1, h.2]⟩
  · simp [ramp, projIcc_of_le_left zero_le_one
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 hab).le)]
  · simp [ramp, projIcc_of_right_le zero_le_one
      ((one_le_div (sub_pos.2 hab)).2 (by linarith : b - a ≤ t - a))]

end ShiftProfile

/-- The hyperbolic tangent is monotone, seen on translation parameters. -/
theorem shiftParam_le_shiftParam {a b : ℝ} (h : a ≤ b) : shiftParam b ≤ shiftParam a :=
  neg_le_neg (strictMono_tanh.monotone (by nlinarith [Real.pi_pos]))

/-- A length strictly between `-1` and `1` is a translation. -/
theorem exists_shiftParam_eq {c : ℝ} (hc : |c| < 1) : ∃ τ, shiftParam τ = c :=
  ⟨_, shiftParam_artanh hc⟩

/-- The order of translations is that of their parameters reversed. -/
theorem le_of_shiftParam_le {a b : ℝ} (h : shiftParam b ≤ shiftParam a) : a ≤ b :=
  le_of_mul_le_mul_left (a := π) (by
    linarith [strictMono_tanh.le_iff_le.1 (neg_le_neg_iff.1 h)]) Real.pi_pos

/-- The heights of the depths `u ≤ v` decrease. -/
theorem tanh_pi_mul_le {u v : ℝ} (h : u ≤ v) : Real.tanh (π * u) ≤ Real.tanh (π * v) :=
  strictMono_tanh.monotone (mul_le_mul_of_nonneg_left h Real.pi_pos.le)

/-- The translation of varying length at a point of an end whose length is a translation. -/
theorem discShiftFun_stripMap {f : ShiftProfile} {τ : ℝ} (s : Icc (0 : ℝ) 1) (t : ℝ)
    (h : f.toFun (Real.tanh (π * t)) = shiftParam τ) :
    discShiftFun f 1 (stripMap ((s : ℝ) + (t : ℝ) * I)) =
      stripMap ((s : ℝ) + ((t + τ : ℝ) : ℂ) * I) := by
  have hm : (((s : ℝ) : ℂ) + (t : ℝ) * I).re ∈ Icc (0 : ℝ) 1 := by simp
  have e := stripMap_add_mul_I τ hm.1 hm.2
  rw [discShiftFun, one_mul, discHeight_stripMap hm,
    show (((s : ℝ) : ℂ) + (t : ℝ) * I).im = t by simp, h, shiftParam, ← e]
  push_cast
  ring_nf

variable {X : Type*} [MetricSpace X] {α : ℝ} {f g : ShiftProfile}

/-- The vertex value of a slice path bounded near an arc is near it. -/
theorem dist_vertex_le {r : Circle} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (p : C(Metric.closedBall (0 : ℂ) 1, X)) {a : C(Icc (0 : ℝ) 1, X)} {T η : ℝ}
    (h : ∀ u, T ≤ u → dist (endSlice r σ p u) a ≤ η) (s : Icc (0 : ℝ) 1) :
    dist (p (endVertex r σ hσ)) (a s) ≤ η :=
  (ContinuousMap.dist_apply_le_dist (f := ContinuousMap.const _ (p (endVertex r σ hσ)))
    (g := a) s).trans
      (le_of_tendsto ((tendsto_endSlice r hσ p).dist tendsto_const_nhds)
        ((eventually_ge_atTop T).mono h))

/-- Slices in the opposite direction. -/
theorem endSlice_neg (r : Circle) (σ : ℝ) (p : C(Metric.closedBall (0 : ℂ) 1, X)) (t : ℝ) :
    endSlice r σ p (-t) = endSlice r (-σ) p t := by
  refine ContinuousMap.ext fun s => congrArg p (Subtype.ext ?_)
  simp [endPoint]

/-- **The incoming neck at the depth `d`.**  It splices a disc translated by `τ` into the end
`-i`, turned by `r`. -/
theorem exists_isIncomingNeck_isSplicedEnd {ρ r : Circle} (hρ : (ρ : ℂ) * r = 1) {d : ℝ}
    (hd : 1 ≤ d) (τ : ℝ) :
    ∃ (α : ℝ) (f g : ShiftProfile) (h : IsIncomingNeck α f g),
      (∀ t ∈ Icc (Real.tanh (π * -(d - 1))) 1, g.toFun t = 0) ∧
      (∀ t, f.toFun t ≤ shiftParam τ ∧
        (t ≤ Real.tanh (π * -(d + 1)) → f.toFun t = shiftParam τ)) ∧
      ∀ (D M : C(Metric.closedBall (0 : ℂ) 1, X))
        (hn : D (h.pinch ρ r).node₁ = M (h.pinch ρ r).node₂),
        IsSplicedEnd r (-1) M (endSlice 1 (-1) D) ((h.pinch ρ r).splice D M hn) d τ := by
  set a := Real.tanh (π * -(d + 1)) with ha
  set α := Real.tanh (π * -d) with hα
  set b := Real.tanh (π * -(d - 1)) with hb
  have haα : a < α := strictMono_tanh (by nlinarith [Real.pi_pos])
  have hαb : α < b := strictMono_tanh (by nlinarith [Real.pi_pos])
  have hb0 : b ≤ 0 := by
    simpa [hb] using tanh_pi_mul_le (show -(d - 1) ≤ 0 by linarith)
  have hc := abs_lt.1 (abs_shiftParam_lt τ)
  set f := ShiftProfile.ramp (shiftParam τ) (-1) a α haα ⟨hc.1, hc.2.le⟩ ⟨le_rfl, by norm_num⟩
    (Real.neg_one_lt_tanh _).le (Real.tanh_lt_one _).le with hf
  set g := ShiftProfile.rampUp α b hαb (hb0.trans zero_le_one) with hg
  have hfa := ShiftProfile.ramp_apply (shiftParam τ) (-1) a α haα ⟨hc.1, hc.2.le⟩
    ⟨le_rfl, by norm_num⟩ (Real.neg_one_lt_tanh _).le (Real.tanh_lt_one _).le
  have hga := ShiftProfile.rampUp_apply α b hαb (hb0.trans zero_le_one)
  have h : IsIncomingNeck α f g := ⟨fun t ht => (hfa t).2.2 ht.1, fun t ht => (hga t).2.1 ht.2,
    fun t => (hga t).1, fun t ht => (hga t).2.2 (hb0.trans ht.1)⟩
  refine ⟨α, f, g, h, fun t ht => (hga t).2.2 ht.1, fun t => ⟨?_, fun ht => (hfa t).2.1 ht⟩,
    fun D M hn => ?_⟩
  · have hm := (hfa t).1
    rw [uIcc_comm, uIcc_of_le hc.1.le] at hm
    exact hm.2
  have hlow : ∀ (s : Icc (0 : ℝ) 1) (u : ℝ), d ≤ u →
      endPoint r (-1) (s, u) ∈ (h.pinch ρ r).lower := fun s u hu => by
    change discHeight ((ρ : ℂ) * endPoint r (-1) (s, u)) ≤ α
    rw [(discHeight_endPoint hρ _ s u).2]
    exact tanh_pi_mul_le (by linarith)
  have hup : ∀ (s : Icc (0 : ℝ) 1) (u : ℝ), u ≤ d →
      endPoint r (-1) (s, u) ∈ (h.pinch ρ r).upper := fun s u hu => by
    change α ≤ discHeight ((ρ : ℂ) * endPoint r (-1) (s, u))
    rw [(discHeight_endPoint hρ _ s u).2]
    exact tanh_pi_mul_le (by linarith)
  -- the values of the two maps in the coordinates of the ends
  have hfst : ∀ (s : Icc (0 : ℝ) 1) (u τ' : ℝ), f.toFun (Real.tanh (π * (-1 * u))) = shiftParam τ' →
      (h.pinch ρ r).fst (endPoint r (-1) (s, u)) = endPoint 1 (-1) (s, u - τ') := fun s u τ' e => by
    refine Subtype.ext ((coe_discShift f ρ 1 _).trans ?_)
    rw [(discHeight_endPoint hρ _ s u).1, discShiftFun_stripMap s _ e, Circle.coe_one, one_mul]
    simp only [endPoint, Circle.coe_one, one_mul]
    ring_nf
  have hsnd : ∀ (s : Icc (0 : ℝ) 1) (u τ' : ℝ), g.toFun (Real.tanh (π * (-1 * u))) = shiftParam τ' →
      (h.pinch ρ r).snd (endPoint r (-1) (s, u)) = endPoint r (-1) (s, u - τ') := fun s u τ' e => by
    refine Subtype.ext ((coe_discShift g ρ r _).trans ?_)
    rw [(discHeight_endPoint hρ _ s u).1, discShiftFun_stripMap s _ e]
    simp only [endPoint]
    ring_nf
  refine ⟨fun z hz hzd => ?_, fun a' η hM hD u hu => ?_, fun u hu => ?_⟩
  · -- outside the end
    have hh : b ≤ discHeight ((ρ : ℂ) * z) := by
      by_cases hz' : (z : ℂ) = (r : ℂ) * -((-1 : ℝ) * I)
      · rw [hz', ← mul_assoc, hρ, one_mul]
        simpa [discHeight_I] using (Real.tanh_lt_one _).le
      · obtain ⟨s, t, rfl⟩ := exists_endPoint_eq r (Or.inr rfl) hz hz'
        rw [(discHeight_endPoint hρ _ s t).2]
        refine tanh_pi_mul_le ?_
        have := not_lt.1 fun hlt : d - 1 < t => hzd ⟨(s, t), ⟨mem_univ _, hlt⟩, rfl⟩
        linarith
    rw [Pinch.splice_of_mem_upper (show z ∈ (h.pinch ρ r).upper from hαb.le.trans hh)]
    refine congrArg M (Subtype.ext ((coe_discShift g ρ r z).trans ?_))
    rw [discShiftFun_eq_self g ((hga _).2.2 hh), ← mul_assoc, mul_comm (r : ℂ), hρ, one_mul]
  · -- in the neck
    refine (ContinuousMap.dist_le ((dist_nonneg).trans (hM _ le_rfl))).2 fun s => ?_
    change dist ((h.pinch ρ r).splice D M hn (endPoint r (-1) (s, u))) (a' s) ≤ η
    rcases le_total d u with hdu | hud
    · rw [Pinch.splice_of_mem_lower (hlow s u hdu)]
      obtain ⟨hm, -, -⟩ := hfa (Real.tanh (π * (-1 * u)))
      rw [uIcc_comm, uIcc_of_le hc.1.le] at hm
      by_cases hval : f.toFun (Real.tanh (π * (-1 * u))) = -1
      · have e : (h.pinch ρ r).fst (endPoint r (-1) (s, u)) = endVertex 1 1 (Or.inl rfl) := by
          refine Subtype.ext ((coe_discShift f ρ 1 _).trans ?_)
          rw [discShiftFun_eq_I f (by
            rw [norm_mul, Circle.norm_coe, one_mul]
            exact mem_closedBall_zero_iff.1 (endPoint r (-1) (s, u)).2) (by
              rw [(discHeight_endPoint hρ _ s u).2]; exact hval)]
          simp [endVertex]
        rw [e]
        refine dist_vertex_le (Or.inl rfl) D (T := τ - (d + 1)) (fun t ht => ?_) s
        have := hD (-t) (by linarith)
        rwa [endSlice_neg, neg_neg] at this
      · obtain ⟨τ', hτ'⟩ := exists_shiftParam_eq (abs_lt.2
          ⟨lt_of_le_of_ne hm.1 (Ne.symm hval), hm.2.trans_lt hc.2⟩)
        rw [hfst s u τ' hτ'.symm]
        have hττ' : τ ≤ τ' := le_of_shiftParam_le (hτ'.le.trans hm.2)
        exact (ContinuousMap.dist_apply_le_dist (f := endSlice 1 (-1) D (u - τ')) (g := a') s).trans
          (hD _ (by linarith [hu.2]))
    · rw [Pinch.splice_of_mem_upper (hup s u hud)]
      by_cases hval : g.toFun (Real.tanh (π * (-1 * u))) = 1
      · have e : (h.pinch ρ r).snd (endPoint r (-1) (s, u)) = endVertex r (-1) (Or.inr rfl) := by
          refine Subtype.ext ((coe_discShift g ρ r _).trans ?_)
          rw [discShiftFun_eq_neg_I g (by
            rw [norm_mul, Circle.norm_coe, one_mul]
            exact mem_closedBall_zero_iff.1 (endPoint r (-1) (s, u)).2) (by
              rw [(discHeight_endPoint hρ _ s u).2]; exact hval)]
          simp [endVertex]
        rw [e]
        exact dist_vertex_le (Or.inr rfl) M hM s
      · have h0 := (hga (Real.tanh (π * (-1 * u)))).1
        obtain ⟨τ', hτ'⟩ := exists_shiftParam_eq (abs_lt.2
          ⟨(show (-1 : ℝ) < 0 by norm_num).trans_le h0, lt_of_le_of_ne (g.mem _).2 hval⟩)
        rw [hsnd s u τ' hτ'.symm]
        have hττ' : τ' ≤ 0 := le_of_shiftParam_le (by
          rw [hτ']
          simpa [shiftParam] using h0)
        exact (ContinuousMap.dist_apply_le_dist (f := endSlice r (-1) M (u - τ')) (g := a') s).trans
          (hM _ (by linarith [hu.1]))
  · -- beyond the neck
    refine ContinuousMap.ext fun s => ?_
    change (h.pinch ρ r).splice D M hn (endPoint r (-1) (s, u)) = _
    rw [Pinch.splice_of_mem_lower (hlow s u (by linarith)),
      hfst s u τ ((hfa _).2.1 (tanh_pi_mul_le (by linarith)))]
    rfl

/-- **The outgoing neck at the depth `d`.**  It splices a disc translated by `τ` into the end
`i`. -/
theorem exists_isOutgoingNeck_isSplicedEnd {d : ℝ} (hd : 1 ≤ d) (τ : ℝ) :
    ∃ (α : ℝ) (f g : ShiftProfile) (h : IsOutgoingNeck α f g),
      (∀ t ∈ Icc (-1) (Real.tanh (π * (d - 1))), f.toFun t = 0) ∧
      (∀ t, shiftParam (-τ) ≤ g.toFun t ∧
        (Real.tanh (π * (d + 1)) ≤ t → g.toFun t = shiftParam (-τ))) ∧
      ∀ (D M : C(Metric.closedBall (0 : ℂ) 1, X))
        (hn : M h.pinch.node₁ = D h.pinch.node₂),
        IsSplicedEnd 1 1 M (endSlice 1 1 D) (h.pinch.splice M D hn) d τ := by
  set a := Real.tanh (π * (d - 1)) with ha
  set α := Real.tanh (π * d) with hα
  set b := Real.tanh (π * (d + 1)) with hb
  have haα : a < α := strictMono_tanh (by nlinarith [Real.pi_pos])
  have hαb : α < b := strictMono_tanh (by nlinarith [Real.pi_pos])
  have ha0 : 0 ≤ a := by
    simpa [ha] using tanh_pi_mul_le (show 0 ≤ d - 1 by linarith)
  have hc := abs_lt.1 (abs_shiftParam_lt (-τ))
  set f := ShiftProfile.rampDown a α haα ((by norm_num : (-1 : ℝ) ≤ 0).trans ha0) with hf
  set g := ShiftProfile.ramp 1 (shiftParam (-τ)) α b hαb ⟨by norm_num, le_rfl⟩ ⟨hc.1.le, hc.2⟩
    (Real.neg_one_lt_tanh _).le (Real.tanh_lt_one _).le with hg
  have hga := ShiftProfile.ramp_apply 1 (shiftParam (-τ)) α b hαb ⟨by norm_num, le_rfl⟩
    ⟨hc.1.le, hc.2⟩ (Real.neg_one_lt_tanh _).le (Real.tanh_lt_one _).le
  have hfa := ShiftProfile.rampDown_apply a α haα ((by norm_num : (-1 : ℝ) ≤ 0).trans ha0)
  have h : IsOutgoingNeck α f g := ⟨fun t ht => (hfa t).2.2 ht.1, fun t ht => (hga t).2.1 ht.2,
    fun t => (hfa t).1, fun t ht => (hfa t).2.1 (ht.2.trans ha0)⟩
  refine ⟨α, f, g, h, fun t ht => (hfa t).2.1 ht.2, fun t => ⟨?_, (hga t).2.2⟩, fun D M hn => ?_⟩
  · have hm := (hga t).1
    rw [uIcc_comm, uIcc_of_le hc.2.le] at hm
    exact hm.1
  have hρ : ((1 : Circle) : ℂ) * (1 : Circle) = 1 := by simp
  have hlow : ∀ (s : Icc (0 : ℝ) 1) (u : ℝ), u ≤ d →
      endPoint 1 1 (s, u) ∈ h.pinch.lower := fun s u hu => by
    change discHeight (((1 : Circle) : ℂ) * endPoint 1 1 (s, u)) ≤ α
    rw [(discHeight_endPoint hρ _ s u).2]
    exact tanh_pi_mul_le (by linarith)
  have hup : ∀ (s : Icc (0 : ℝ) 1) (u : ℝ), d ≤ u →
      endPoint 1 1 (s, u) ∈ h.pinch.upper := fun s u hu => by
    change α ≤ discHeight (((1 : Circle) : ℂ) * endPoint 1 1 (s, u))
    rw [(discHeight_endPoint hρ _ s u).2]
    exact tanh_pi_mul_le (by linarith)
  -- the values of the two maps in the coordinates of the ends
  have hval' : ∀ (k : ShiftProfile) (s : Icc (0 : ℝ) 1) (u τ' : ℝ),
      k.toFun (Real.tanh (π * (1 * u))) = shiftParam τ' →
      discShift k 1 1 (endPoint 1 1 (s, u)) = endPoint 1 1 (s, u + τ') := fun k s u τ' e => by
    refine Subtype.ext ((coe_discShift k 1 1 _).trans ?_)
    rw [(discHeight_endPoint hρ _ s u).1, discShiftFun_stripMap s _ e]
    simp only [endPoint]
    ring_nf
  have hnorm : ∀ (s : Icc (0 : ℝ) 1) (u : ℝ),
      ‖((1 : Circle) : ℂ) * endPoint 1 1 (s, u)‖ ≤ 1 := fun s u => by
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 (endPoint 1 1 (s, u)).2
  refine ⟨fun z hz hzd => ?_, fun a' η hM hD u hu => ?_, fun u hu => ?_⟩
  · -- outside the end
    have hh : discHeight (((1 : Circle) : ℂ) * z) ≤ a := by
      by_cases hz' : (z : ℂ) = ((1 : Circle) : ℂ) * -((1 : ℝ) * I)
      · rw [hz', ← mul_assoc, hρ, one_mul]
        simpa [discHeight_neg_I] using (show (-1 : ℝ) ≤ 0 by norm_num).trans ha0
      · obtain ⟨s, t, rfl⟩ := exists_endPoint_eq 1 (Or.inl rfl) hz hz'
        rw [(discHeight_endPoint hρ _ s t).2]
        refine tanh_pi_mul_le ?_
        have := not_lt.1 fun hlt : d - 1 < t => hzd ⟨(s, t), ⟨mem_univ _, hlt⟩, rfl⟩
        linarith
    rw [Pinch.splice_of_mem_lower (show z ∈ h.pinch.lower from hh.trans haα.le)]
    refine congrArg M (Subtype.ext ((coe_discShift f 1 1 z).trans ?_))
    rw [discShiftFun_eq_self f ((hfa _).2.1 hh), ← mul_assoc, hρ, one_mul]
  · -- in the neck
    refine (ContinuousMap.dist_le ((dist_nonneg).trans (hM _ le_rfl))).2 fun s => ?_
    change dist (h.pinch.splice M D hn (endPoint 1 1 (s, u))) (a' s) ≤ η
    rcases le_total u d with hud | hdu
    · rw [Pinch.splice_of_mem_lower (hlow s u hud)]
      change dist (M (discShift f 1 1 _)) (a' s) ≤ η
      by_cases hval : f.toFun (Real.tanh (π * (1 * u))) = -1
      · have e : discShift f 1 1 (endPoint 1 1 (s, u)) = endVertex 1 1 (Or.inl rfl) := by
          refine Subtype.ext ((coe_discShift f 1 1 _).trans ?_)
          rw [discShiftFun_eq_I f (hnorm s u) (by
            rw [(discHeight_endPoint hρ _ s u).2]; exact hval)]
          simp [endVertex]
        rw [e]
        exact dist_vertex_le (Or.inl rfl) M hM s
      · have h0 := (hfa (Real.tanh (π * (1 * u)))).1
        obtain ⟨τ', hτ'⟩ := exists_shiftParam_eq (abs_lt.2
          ⟨lt_of_le_of_ne (f.mem _).1 (Ne.symm hval), h0.trans_lt zero_lt_one⟩)
        rw [hval' f s u τ' hτ'.symm]
        have hττ' : 0 ≤ τ' := le_of_shiftParam_le (by
          rw [hτ']
          simpa [shiftParam] using h0)
        exact (ContinuousMap.dist_apply_le_dist (f := endSlice 1 1 M (u + τ')) (g := a') s).trans
          (hM _ (by linarith [hu.1]))
    · rw [Pinch.splice_of_mem_upper (hup s u hdu)]
      change dist (D (discShift g 1 1 _)) (a' s) ≤ η
      obtain ⟨hm, -, -⟩ := hga (Real.tanh (π * (1 * u)))
      rw [uIcc_comm, uIcc_of_le hc.2.le] at hm
      by_cases hval : g.toFun (Real.tanh (π * (1 * u))) = 1
      · have e : discShift g 1 1 (endPoint 1 1 (s, u)) = endVertex 1 (-1) (Or.inr rfl) := by
          refine Subtype.ext ((coe_discShift g 1 1 _).trans ?_)
          rw [discShiftFun_eq_neg_I g (hnorm s u) (by
            rw [(discHeight_endPoint hρ _ s u).2]; exact hval)]
          simp [endVertex]
        rw [e]
        refine dist_vertex_le (Or.inr rfl) D (T := τ - (d + 1)) (fun t ht => ?_) s
        have := hD (-t) (by linarith)
        rwa [endSlice_neg] at this
      · obtain ⟨τ', hτ'⟩ := exists_shiftParam_eq (abs_lt.2
          ⟨hc.1.trans_le hm.1, lt_of_le_of_ne hm.2 hval⟩)
        rw [hval' g s u τ' hτ'.symm]
        have hττ' : τ' ≤ -τ := le_of_shiftParam_le (hm.1.trans hτ'.ge)
        exact (ContinuousMap.dist_apply_le_dist (f := endSlice 1 1 D (u + τ')) (g := a') s).trans
          (hD _ (by linarith [hu.2]))
  · -- beyond the neck
    refine ContinuousMap.ext fun s => ?_
    change h.pinch.splice M D hn (endPoint 1 1 (s, u)) = _
    rw [Pinch.splice_of_mem_upper (hup s u (by linarith))]
    change D (discShift g 1 1 _) = _
    rw [hval' g s u (-τ) ((hga _).2.2 (tanh_pi_mul_le (by linarith)))]
    rfl

end FloerAnalysis
