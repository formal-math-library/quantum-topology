/-
Concatenations of strips represent the juxtaposition of classes.
-/
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk

/-!
# Concatenated strips and juxtaposition

Juxtaposition of classes is the composition of paths of arcs.  If the strip form of `u` is `y`
from the time `T₁` on and that of `v` is `y` up to the time `-T₂`, the strip that is `u` moved back
by `T₁` up to the time `0` and `v` moved on by `T₂` afterwards is a Whitney disk, and its class is
the juxtaposition of the two classes, for any such times.

## Main results

* `FloerAnalysis.GLUB.exists_whitneyDisk_concat`, `FloerAnalysis.GLUB.mk_eq_juxtapose_of_concat`.
-/

noncomputable section

open Complex Metric Set Filter Topology
open scoped Real unitInterval

namespace FloerAnalysis.GLUB

open HeegaardFloer

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y z : X}

/-- The map `f` moved back by `T₁` up to the time `0`, followed by `g` moved on by `T₂`. -/
def stripConcat {Y : Type*} (T₁ T₂ : ℝ) (f g : ℝ × ℝ → Y) (p : ℝ × ℝ) : Y :=
  if p.2 ≤ 0 then f (p.1, p.2 + T₁) else g (p.1, p.2 - T₂)

/-- The concatenation of two disks that are `y` beyond the two times is a Whitney disk. -/
theorem exists_whitneyDisk_concat {u v : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ x y u) (hv : IsWhitneyDisk Tα Tβ y z v)
    (hx : x ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ) {T₁ T₂ : ℝ}
    (hu' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, T₁ ≤ t → stripForm u (s, t) = y)
    (hv' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, t ≤ -T₂ → stripForm v (s, t) = y) :
    ∃ w : C(closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x z w ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ,
        stripForm w p = stripConcat T₁ T₂ (stripForm u) (stripForm v) p := by
  refine exists_whitneyDisk_of_strip ?_ ?_ ?_ (fun t => ?_) (fun t => ?_) hx hz
  · refine ContinuousOn.if ?_ ?_ ?_
    · rintro ⟨s, t⟩ ⟨⟨hs, -⟩, hp⟩
      have ht : t = 0 := frontier_le_subset_eq continuous_snd continuous_const hp
      subst ht
      simp only [zero_add, zero_sub]
      rw [hu' s hs T₁ le_rfl, hv' s hs (-T₂) le_rfl]
    · exact (StripDisc.continuousOn_stripForm u).comp (by fun_prop)
        fun p hp => ⟨hp.1.1, mem_univ _⟩
    · exact (StripDisc.continuousOn_stripForm v).comp (by fun_prop)
        fun p hp => ⟨hp.1.1, mem_univ _⟩
  · have h : Tendsto (fun p : ℝ × ℝ => (p.1, p.2 + T₁)) stripBot stripBot := by
      rw [stripBot, tendsto_inf, tendsto_comap_iff, tendsto_principal]
      refine ⟨tendsto_atBot_add_const_right _ T₁ (tendsto_comap.mono_left inf_le_left), ?_⟩
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with p hp using ⟨hp.1, mem_univ _⟩
    refine ((tendsto_stripForm_atBot hu).comp h).congr' ?_
    filter_upwards [mem_inf_of_left (preimage_mem_comap (Iic_mem_atBot (0 : ℝ)))] with p hp
    rw [Function.comp_apply, stripConcat, if_pos (mem_Iic.1 hp)]
  · have h : Tendsto (fun p : ℝ × ℝ => (p.1, p.2 - T₂)) stripTop stripTop := by
      rw [stripTop, tendsto_inf, tendsto_comap_iff, tendsto_principal]
      refine ⟨tendsto_atTop_add_const_right _ (-T₂) (tendsto_comap.mono_left inf_le_left), ?_⟩
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with p hp using ⟨hp.1, mem_univ _⟩
    refine ((tendsto_stripForm_atTop hv).comp h).congr' ?_
    filter_upwards [mem_inf_of_left (preimage_mem_comap (Ioi_mem_atTop (0 : ℝ)))] with p hp
    rw [Function.comp_apply, stripConcat, if_neg (not_le.2 (mem_Ioi.1 hp))]
  · simp only [stripConcat]
    split_ifs
    exacts [StripDisc.stripForm_mem_of_zero hu _, StripDisc.stripForm_mem_of_zero hv _]
  · simp only [stripConcat]
    split_ifs
    exacts [StripDisc.stripForm_mem_of_one hu _, StripDisc.stripForm_mem_of_one hv _]

/-- The number `c / (c + (1 - c) e^{πT})`, whose time is that of `c` less `T`. -/
def shiftTime (T c : ℝ) : ℝ :=
  c / (c + (1 - c) * Real.exp (π * T))

/-- The denominator of `shiftTime` is positive on the unit interval. -/
theorem shiftTime_denom_pos (T : ℝ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    0 < c + (1 - c) * Real.exp (π * T) := by
  rcases hc.1.eq_or_lt with h | h
  · simp [← h, Real.exp_pos]
  · nlinarith [mul_nonneg (sub_nonneg.2 hc.2) (Real.exp_pos (π * T)).le]

/-- In the open interval `shiftTime T` moves the time back by `T`. -/
theorem shiftTime_eq (T : ℝ) {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    shiftTime T c = squareTime (stripTime c - T) := by
  have hq : 0 < c / (1 - c) := div_pos h0 (sub_pos.2 h1)
  have he : Real.exp (-(π * (stripTime c - T))) = (1 - c) / c * Real.exp (π * T) := by
    rw [show -(π * (stripTime c - T)) = -(π * stripTime c) + π * T by ring, Real.exp_add,
      stripTime, mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_neg, Real.exp_log hq, inv_div]
  rw [shiftTime, squareTime, he]
  field_simp

/-- The point `squareTime t` lies below the middle exactly for `t ≤ 0`. -/
theorem squareTime_le_half {t : ℝ} : squareTime t ≤ 1 / 2 ↔ t ≤ 0 := by
  rw [squareTime, one_div_le_one_div (by positivity) two_pos]
  constructor
  · intro h
    have h1 : (1 : ℝ) ≤ Real.exp (-(π * t)) := by linarith
    rw [Real.one_le_exp_iff] at h1
    nlinarith [Real.pi_pos]
  · intro h
    have : (1 : ℝ) ≤ Real.exp (-(π * t)) :=
      Real.one_le_exp_iff.2 (by nlinarith [Real.pi_pos])
    linarith

/-- The reparametrisation that turns the path of a concatenation into a composite of paths. -/
def concatTime (T₁ T₂ : ℝ) (τ : ℝ) : ℝ :=
  if τ ≤ 1 / 2 then min (1 / 2) (shiftTime T₁ (2 * τ))
  else max (1 / 2) (shiftTime (-T₂) (2 * τ - 1))

/-- The value of `shiftTime` lies in the unit interval. -/
theorem shiftTime_mem (T : ℝ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    shiftTime T c ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg hc.1 (shiftTime_denom_pos T hc).le, ?_⟩
  rw [shiftTime, div_le_one (shiftTime_denom_pos T hc)]
  nlinarith [mul_nonneg (sub_nonneg.2 hc.2) (Real.exp_pos (π * T)).le]

/-- The reparametrisation keeps the unit interval. -/
theorem concatTime_mem (T₁ T₂ : ℝ) (τ : I) : concatTime T₁ T₂ τ ∈ Icc (0 : ℝ) 1 := by
  unfold concatTime
  split_ifs with h
  · exact ⟨le_min (by norm_num) (shiftTime_mem _ ⟨by linarith [τ.2.1], by linarith⟩).1,
      (min_le_left _ _).trans (by norm_num)⟩
  · exact ⟨le_trans (by norm_num) (le_max_left _ _),
      max_le (by norm_num) (shiftTime_mem _ ⟨by linarith, by linarith [τ.2.2]⟩).2⟩

/-- The reparametrisation is continuous. -/
theorem continuous_concatTime (T₁ T₂ : ℝ) :
    Continuous fun τ : I => (⟨concatTime T₁ T₂ τ, concatTime_mem T₁ T₂ τ⟩ : I) := by
  refine Continuous.subtype_mk ?_ _
  have hc : ∀ T : ℝ, ContinuousOn (shiftTime T) (Icc 0 1) := fun T =>
    continuousOn_id.div (by fun_prop) fun c hc => (shiftTime_denom_pos T hc).ne'
  have h : ContinuousOn (concatTime T₁ T₂) (Icc 0 1) := by
    refine ContinuousOn.if ?_ ?_ ?_
    · intro τ hτ
      have : τ = 1 / 2 := frontier_le_subset_eq continuous_id continuous_const hτ.2
      subst this
      norm_num [shiftTime]
    · refine continuousOn_const.inf ((hc T₁).comp (by fun_prop) fun τ hτ => ?_)
      have h2 : τ ∈ Iic (1 / 2 : ℝ) :=
        closure_minimal (fun a ha => ha) isClosed_Iic hτ.2
      exact ⟨by linarith [hτ.1.1], by linarith [mem_Iic.1 h2]⟩
    · refine continuousOn_const.sup ((hc (-T₂)).comp (by fun_prop) fun τ hτ => ?_)
      have h2 : τ ∈ Ici (1 / 2 : ℝ) :=
        closure_minimal (fun a ha => mem_Ici.2 (not_le.1 ha).le) isClosed_Ici hτ.2
      exact ⟨by linarith [mem_Ici.1 h2], by linarith [hτ.1.2]⟩
  exact h.comp_continuous continuous_subtype_val fun τ => τ.2

/-- A concatenation of two disks that are `y` beyond the two times has the class of their
juxtaposition. -/
theorem mk_eq_juxtapose_of_concat
    {u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}}
    {v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v}}
    {w : {w : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x z w}}
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ) {T₁ T₂ : ℝ}
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, T₁ ≤ t → stripForm u.1 (s, t) = y)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, t ≤ -T₂ → stripForm v.1 (s, t) = y)
    (hw : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ,
      stripForm w.1 p = stripConcat T₁ T₂ (stripForm u.1) (stripForm v.1) p) :
    (Quot.mk _ w : WhitneyClass Tα Tβ x z) = juxtapose (Quot.mk _ u) (Quot.mk _ v) := by
  apply (WhitneyPath.classEquiv hx hz).injective
  refine ((classEquiv_mk (hx := hx) (hy := hz) w).trans ?_).trans
    (classEquiv_juxtapose hx hy hz (Quot.mk _ u) (Quot.mk _ v)).symm
  refine Eq.trans ?_ (congrArg₂ Path.Homotopic.Quotient.trans
    (classEquiv_mk (hx := hx) (hy := hy) u) (classEquiv_mk (hx := hy) (hy := hz) v)).symm
  rw [← Path.Homotopic.Quotient.mk_trans]
  have h0 : (⟨concatTime T₁ T₂ (0 : I), concatTime_mem _ _ _⟩ : I) = 0 :=
    Subtype.ext (by simp [concatTime, shiftTime])
  have h1 : (⟨concatTime T₁ T₂ (1 : I), concatTime_mem _ _ _⟩ : I) = 1 := by
    refine Subtype.ext ?_
    norm_num [concatTime, shiftTime]
  have key : (squarePath (hx := hx) (hy := hy) u).trans (squarePath (hx := hy) (hy := hz) v) =
      (squarePath (hx := hx) (hy := hz) w).reparam
        (fun τ => ⟨concatTime T₁ T₂ τ, concatTime_mem T₁ T₂ τ⟩)
        (continuous_concatTime T₁ T₂) h0 h1 := by
    refine Path.ext (funext fun τ => Subtype.ext (ContinuousMap.ext fun s => ?_))
    rw [Path.trans_apply, Path.coe_reparam, Function.comp_apply]
    have hmid : stripTime (1 / 2) = 0 := by norm_num [stripTime]
    have hwS : ∀ t : ℝ, stripForm w.1 ((s : ℝ), t) =
        stripConcat T₁ T₂ (stripForm u.1) (stripForm v.1) ((s : ℝ), t) :=
      fun t => hw _ ⟨s.2, mem_univ _⟩
    split_ifs with hτ
    · change u.1 (squarePoint _) = w.1 (squarePoint (_, s))
      rw [apply_squarePoint u.2, apply_squarePoint w.2]
      simp only [squareExtend, concatTime, if_pos hτ]
      rcases (mul_nonneg two_pos.le τ.2.1 : (0 : ℝ) ≤ 2 * τ).eq_or_lt with e | e
      · simp [← e, shiftTime]
      rcases (show 2 * (τ : ℝ) ≤ 1 by linarith).eq_or_lt with e1 | e1
      · rw [if_neg e.ne', if_pos e1, e1,
          show shiftTime T₁ 1 = 1 by simp [shiftTime], min_eq_left (by norm_num)]
        rw [if_neg (by norm_num), if_neg (by norm_num), hmid, hwS, stripConcat, if_pos le_rfl,
          zero_add, hu s s.2 T₁ le_rfl]
      rw [if_neg e.ne', if_neg e1.ne, shiftTime_eq T₁ e e1]
      rcases le_total (stripTime (2 * τ) - T₁) 0 with hle | hle
      · have hm := squareTime_mem (stripTime (2 * (τ : ℝ)) - T₁)
        rw [min_eq_right (squareTime_le_half.2 hle), if_neg hm.1.ne', if_neg hm.2.ne,
          stripTime_squareTime, hwS, stripConcat, if_pos hle, sub_add_cancel]
      · have hge : (1 : ℝ) / 2 ≤ squareTime (stripTime (2 * τ) - T₁) := by
          rcases hle.eq_or_lt with h | h
          · rw [← h]; norm_num [squareTime]
          · exact (not_le.1 (mt squareTime_le_half.1 (not_le.2 h))).le
        rw [min_eq_left hge, if_neg (by norm_num), if_neg (by norm_num), hmid, hwS, stripConcat,
          if_pos le_rfl, zero_add, hu s s.2 T₁ le_rfl, hu s s.2 _ (by linarith)]
    · change v.1 (squarePoint _) = w.1 (squarePoint (_, s))
      rw [apply_squarePoint v.2, apply_squarePoint w.2]
      simp only [squareExtend, concatTime, if_neg hτ]
      have e : (0 : ℝ) < 2 * τ - 1 := by linarith [not_le.1 hτ]
      rcases (show 2 * (τ : ℝ) - 1 ≤ 1 by linarith [τ.2.2]).eq_or_lt with e1 | e1
      · rw [if_neg e.ne', if_pos e1, e1, show shiftTime (-T₂) 1 = 1 by simp [shiftTime],
          max_eq_right (by norm_num)]
        simp
      rw [if_neg e.ne', if_neg e1.ne, shiftTime_eq (-T₂) e e1]
      rcases le_or_gt (stripTime (2 * τ - 1) - -T₂) 0 with hle | hle
      · rw [max_eq_left (squareTime_le_half.2 hle), if_neg (by norm_num), if_neg (by norm_num),
          hmid, hwS, stripConcat, if_pos le_rfl, zero_add, hu s s.2 T₁ le_rfl,
          hv s s.2 _ (by linarith)]
      · have hm := squareTime_mem (stripTime (2 * (τ : ℝ) - 1) - -T₂)
        rw [max_eq_right (not_le.1 (mt squareTime_le_half.1 (not_le.2 hle))).le, if_neg hm.1.ne',
          if_neg hm.2.ne, stripTime_squareTime, hwS, stripConcat, if_neg (not_le.2 hle),
          sub_neg_eq_add, add_sub_cancel_right]
  rw [key]
  exact Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.reparam _ _ _ _ _⟩

end FloerAnalysis.GLUB
