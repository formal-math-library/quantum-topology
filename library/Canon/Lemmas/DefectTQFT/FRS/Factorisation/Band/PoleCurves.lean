/-
The plane curves of the piece at a pole: the leg and the two moved halves of the half circle.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.MarkPiece
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.CapCollar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.PoleLeg

/-!
# The curves of the piece at a pole

The line of the band over the pole, parametrised by the unit interval up to the bottom of the
rectangle, and the curve of depth `1` over the two halves of the half circle at the pole, which
run out of the rectangle through the two bases.

## Main definitions

* `DefectTQFT.FRS.CapBand.legCurve B`: the leg.
* `DefectTQFT.FRS.poleSide j`, `DefectTQFT.FRS.CapBand.poleRay B j`: the moved halves.

## Main results

* `DefectTQFT.FRS.CapBand.legCurve_descends`, `DefectTQFT.FRS.CapBand.legCurve_eq_poleSquare`.
* `DefectTQFT.FRS.CapBand.exists_slots`, `DefectTQFT.FRS.CapBand.exists_velocity`.
-/

open Set Filter
open RibbonGraphB (level unitSquare)
open scoped ContDiff Topology Real

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane)

/-- The two senses along the half circle: away from the angle `0`, and towards it. -/
def poleSide (j : Fin 2) : ℝ := if j = 0 then 1 else -1

theorem poleSide_eq (j : Fin 2) : poleSide j = 1 ∨ poleSide j = -1 := by
  fin_cases j <;> simp [poleSide]

/-- The height over the diameter at which a moved half leaves the rectangle. -/
def turnHeight (b : Bool) (j : Fin 2) : ℝ := if j = 0 then 3 / 8 else poleLow b

/-- The base through which a moved half leaves the rectangle. -/
def turnBase (b : Bool) (j : Fin 2) : Bool := if j = 0 then !b else b

theorem turnHeight_eq (b : Bool) (j : Fin 2) :
    (if turnBase b j then poleTop b else poleBottom b) = turnHeight b j := by
  cases b <;> fin_cases j <;> simp [turnBase, turnHeight, poleTop, poleBottom, poleLow]

theorem strictMono_slotAngle : StrictMono slotAngle := fun u v h =>
  Real.arctan_strictMono (by linarith)

namespace CapBand

variable {b : Bool} {r : ℝ → ℝ} {δ κ : ℝ} (B : CapBand b r δ κ)

/-- The leg, up to the bottom of the rectangle. -/
def legCurve (s : ℝ) : Plane :=
  !₂[(B.legPoint (s * legTime b)).1, (B.legPoint (s * legTime b)).2]

theorem legTime_mem (b : Bool) : legTime b ∈ Ioo (7 / 10 : ℝ) 1 := by
  cases b <;> norm_num [legTime]

theorem mul_legTime_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s * legTime b ∈ Icc (0 : ℝ) (legTime b) ∧ s * legTime b ∈ Icc (0 : ℝ) 1 := by
  have h := legTime_mem b
  refine ⟨⟨by nlinarith [hs.1, h.1], mul_le_of_le_one_left (by linarith [h.1]) hs.2⟩,
    ⟨by nlinarith [hs.1, h.1], ?_⟩⟩
  exact (mul_le_of_le_one_left (by linarith [h.1]) hs.2).trans h.2.le

theorem contDiff_legCurve : ContDiff ℝ ∞ B.legCurve := by
  have h : ContDiff ℝ ∞ fun s => B.legPoint (s * legTime b) :=
    B.contDiff_legPoint.comp (contDiff_id.mul contDiff_const)
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact h.fst
  · exact h.snd

theorem legCurve_mem {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (B.legPoint (s * legTime b)).1 ^ 2 + (B.legPoint (s * legTime b)).2 ^ 2 ≤ 1 ∧
      -ε < side b * (B.legPoint (s * legTime b)).2 := by
  have ht := (mul_legTime_mem (b := b) hs).2
  have hψ := B.leg_mem _ ht
  have hle : B.radius (s * legTime b) (B.angle (s * legTime b) (π / 2)) ≤ 1 := by
    rw [← B.radius_zero (B.angle (s * legTime b) (π / 2))]
    exact (B.radius_anti _).antitoneOn (left_mem_Icc.2 (by norm_num))
      ⟨ht.1, by linarith [ht.2]⟩ ht.1
  refine ⟨capPolar_mem_disc b _ ⟨(B.radius_pos _ _).le, hle⟩, ?_⟩
  rw [legPoint, side_mul_capPolar_snd]
  exact lt_of_lt_of_le (neg_lt_zero.2 hε) (mul_nonneg (B.radius_pos _ _).le
    (Real.sin_nonneg_of_nonneg_of_le_pi hψ.1.le (by linarith [hψ.2, Real.pi_pos])))

theorem legCurve_regular (hr : IsLineRadius r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin B.legCurve (Icc 0 1) s ≠ 0 := by
  have h1 := (B.contDiff_legPoint.differentiable (by simp) (s * legTime b)).differentiableWithinAt
    (s := Icc 0 1) |>.hasDerivWithinAt
  have h2 : HasDerivWithinAt (B.legPoint ∘ fun s => s * legTime b)
      (legTime b • derivWithin B.legPoint (Icc 0 1) (s * legTime b)) (Icc 0 1) s :=
    h1.scomp s (by simpa using (hasDerivWithinAt_id s (Icc (0 : ℝ) 1)).mul_const (legTime b))
      fun s' hs' => (mul_legTime_mem (b := b) hs').2
  have hd : HasDerivWithinAt B.legCurve _ (Icc 0 1) s := hasDerivWithinAt_pair
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s h2)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s h2)
  rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
  intro e
  refine smul_ne_zero (show legTime b ≠ 0 by linarith [(legTime_mem b).1])
    (B.legPoint_regular hr (mul_legTime_mem (b := b) hs).2) (Prod.ext ?_ ?_)
  · exact congrArg (fun w : Plane => w 0) e
  · exact congrArg (fun w : Plane => w 1) e

theorem legCurve_injOn : InjOn B.legCurve (Icc 0 1) := fun s hs s' hs' e =>
  mul_right_cancel₀ (show legTime b ≠ 0 by linarith [(legTime_mem b).1])
    (B.legPoint_injOn (mul_legTime_mem (b := b) hs).2 (mul_legTime_mem (b := b) hs').2
      (Prod.ext (congrArg (fun w : Plane => w 0) e) (congrArg (fun w : Plane => w 1) e)))

theorem legCurve_one (hr : IsLineRadius r) : B.legCurve 1 = poleSquare b (legPlace b, 0) := by
  simp only [legCurve, one_mul, B.legPoint_end hr]
  ext i
  fin_cases i <;> rfl

/-- **The leg meets the rectangle only at its end.** -/
theorem legCurve_eq_poleSquare (hr : IsLineRadius r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) (he : B.legCurve s = poleSquare b q) :
    s = 1 ∧ q = (legPlace b, 0) := by
  have hsT := B.eq_legTime_of_mem hr (mul_legTime_mem (b := b) hs).1 ⟨q, hq, he.symm⟩
  have hs1 : s = 1 := mul_right_cancel₀ (show legTime b ≠ 0 by linarith [(legTime_mem b).1])
    (by rw [hsT, one_mul])
  subst hs1
  refine ⟨rfl, affineSquare_injective (fun h => ?_) (he.symm.trans (B.legCurve_one hr))⟩
  have := poleSquare_positive b
  rw [h, mul_zero] at this
  exact lt_irrefl _ this

/-- **The leg goes down where it ends.** -/
theorem legCurve_descends (hr : IsLineRadius r) :
    derivWithin B.legCurve (Icc 0 1) 1 1 < 0 := by
  obtain ⟨hT, hT1⟩ := legTime_mem b
  have hd := hasDerivWithinAt_iff_tendsto_slope.1
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp_hasDerivWithinAt (1 : ℝ)
      ((B.contDiff_legCurve.differentiable (by simp) 1).differentiableWithinAt
        (s := Icc 0 1)).hasDerivWithinAt)
  have hnb : (𝓝[Icc (0 : ℝ) 1 \ {1}] (1 : ℝ)).NeBot := by
    rw [Icc_sdiff_right]
    exact right_nhdsWithin_Ico_neBot zero_lt_one
  refine lt_of_le_of_lt (le_of_tendsto hd ?_) (show -(legTime b / 4) < 0 by linarith)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Ici_mem_nhds (show (20 / 21 : ℝ) < 1 by norm_num))] with s hs hs9
  have hs9' : (20 / 21 : ℝ) ≤ s := hs9
  have hslt : s < 1 := lt_of_le_of_ne hs.1.2 hs.2
  have := B.legPoint_descend hr (t := s * legTime b)
    ⟨by nlinarith, (mul_legTime_mem (b := b) hs.1).1.2⟩
  rw [slope_def_field, div_le_iff_of_neg (by linarith)]
  show -(legTime b / 4) * (s - 1) ≤ B.legCurve s 1 - B.legCurve 1 1
  simp only [legCurve, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at this ⊢
  linarith

/-- The curve of depth `1` over a half of the half circle at the pole. -/
def poleRay (j : Fin 2) (ρ : ℝ) : Plane :=
  !₂[(capPolar b (r (B.angle 1 (π / 2 + poleSide j * ρ))) (B.angle 1 (π / 2 + poleSide j * ρ))).1,
    (capPolar b (r (B.angle 1 (π / 2 + poleSide j * ρ))) (B.angle 1 (π / 2 + poleSide j * ρ))).2]

theorem contDiff_poleRay (hr : IsLineRadius r) (j : Fin 2) : ContDiff ℝ ∞ (B.poleRay j) := by
  have hA : ContDiff ℝ ∞ fun ρ => B.angle 1 (π / 2 + poleSide j * ρ) :=
    B.angle_smooth.comp (contDiff_const.prodMk (by fun_prop))
  have := hr.smooth
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i <;> simp [poleRay, capPolar] <;> fun_prop

theorem angle_one_pole : B.angle 1 (π / 2) = slotAngle (3 / 10) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [slotAngle, show (5 / 2 * (3 / 10) : ℝ) = 3 / 4 by norm_num]
  cases b
  · obtain ⟨h0, h2⟩ := B.leg_mem 1 h1
    have htan := (B.leg_lower rfl).1 1 ⟨by norm_num, le_rfl⟩
    rw [show (3 / 4 - 5 / 3 * (1 - 1) : ℝ) = 3 / 4 by norm_num] at htan
    rw [← htan, Real.arctan_tan (by linarith [Real.pi_pos]) (lt_of_le_of_ne h2 fun e => by
      rw [e, Real.tan_pi_div_two] at htan
      norm_num at htan)]
  · exact (B.leg_upper rfl).1 1 ⟨by norm_num, le_rfl⟩

/-- **The slots**: the radii at which the moved halves pass the bases, up to which they are in
the rectangle, and beyond which they are not. -/
theorem exists_slots (hr : IsLineRadius r) : ∃ a : Fin 2 → ℝ,
    (∀ j, a j ∈ Ioo 0 (π / 2 - 1 / 200)) ∧
    (∀ j, B.angle 1 (π / 2 + poleSide j * a j) = slotAngle (turnHeight b j)) ∧
    (∀ j, B.poleRay j (a j) = poleSquare b (poleSlot b, level (turnBase b j))) ∧
    (∀ j, ∀ ρ ∈ Icc 0 (a j), B.poleRay j ρ ∈ poleSquare b '' unitSquare) ∧
    ∀ φ ∈ Icc 0 π, (!₂[(capPolar b (r (B.angle 1 φ)) (B.angle 1 φ)).1,
        (capPolar b (r (B.angle 1 φ)) (B.angle 1 φ)).2] : Plane) ∈ poleSquare b '' unitSquare →
      φ ∈ Icc (π / 2 - a 1) (π / 2 + a 0) := by
  have hπ := Real.two_le_pi
  obtain ⟨-, -, -, hlo, hlohi⟩ := pole_heights b
  have hlo3 : poleLow b < 3 / 10 := by cases b <;> norm_num [poleLow]
  have hsa := strictMono_slotAngle
  have hmono := B.angle_mono 1
  have hlow0 : 1 / 200 < slotAngle (poleLow b) := by
    refine lt_of_lt_of_le ?_ (hsa.monotone hlo)
    rw [slotAngle]
    linarith [BandProfile.one_tenth_le_arctan (p := 5 / 2 * (3 / 20 : ℝ)) (by norm_num)]
  have hhi1 : slotAngle (3 / 8) < π - 1 / 200 := by
    rw [slotAngle]
    linarith [Real.arctan_lt_pi_div_two (5 / 2 * (3 / 8 : ℝ))]
  have hR0 : (0 : ℝ) ≤ π / 2 - 1 / 200 := by linarith
  have hc : ∀ j, ContinuousOn (fun a => B.angle 1 (π / 2 + poleSide j * a))
      (Icc 0 (π / 2 - 1 / 200)) := fun j =>
    ((B.continuous_angle 1).comp (by fun_prop)).continuousOn
  have h0 : ∀ j, B.angle 1 (π / 2 + poleSide j * 0) = slotAngle (3 / 10) := fun j => by
    rw [mul_zero, add_zero, B.angle_one_pole]
  have hend : ∀ j, B.angle 1 (π / 2 + poleSide j * (π / 2 - 1 / 200)) =
      π / 2 + poleSide j * (π / 2 - 1 / 200) := fun j => B.angle_eq 1 _ fun h => by
    rcases poleSide_eq j with e | e <;> simp only [e] at h <;> linarith [h.1, h.2]
  have hex : ∀ j, ∃ a ∈ Ioo 0 (π / 2 - 1 / 200),
      B.angle 1 (π / 2 + poleSide j * a) = slotAngle (turnHeight b j) := fun j => by
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
    · obtain ⟨a, ha, he⟩ := intermediate_value_Ioo hR0 (hc 0)
        (show slotAngle (3 / 8) ∈ Ioo _ _ from ⟨by rw [h0]; exact hsa (by norm_num),
          by rw [hend]; simp [poleSide]; linarith⟩)
      exact ⟨a, ha, by simpa [turnHeight] using he⟩
    · obtain ⟨a, ha, he⟩ := intermediate_value_Ioo' hR0 (hc 1)
        (show slotAngle (poleLow b) ∈ Ioo _ _ from ⟨by rw [hend]; simp [poleSide]; linarith,
          by rw [h0]; exact hsa hlo3⟩)
      exact ⟨a, ha, by simpa [turnHeight] using he⟩
  choose a ha hang using hex
  have hlohi' : B.angle 1 (π / 2 - a 1) = slotAngle (poleLow b) ∧
      B.angle 1 (π / 2 + a 0) = slotAngle (3 / 8) :=
    ⟨by simpa [poleSide, turnHeight, ← sub_eq_add_neg] using hang 1,
      by simpa [poleSide, turnHeight] using hang 0⟩
  refine ⟨a, ha, hang, fun j => ?_, fun j ρ hρ => ?_, fun φ hφ hmem => ?_⟩
  · have h := line_base b hr (turnBase b j)
    rw [turnHeight_eq, ← hang] at h
    simp only [poleRay, h]
    ext i
    fin_cases i <;> rfl
  · have hj := ha j
    have hχ : π / 2 + poleSide j * ρ ∈ Icc 0 π := by
      rcases poleSide_eq j with e | e <;> rw [e] <;> constructor <;>
        linarith [hρ.1, hρ.2, hj.1, hj.2]
    refine (line_mem_poleSquare_iff b hr (B.angle_mem hχ)).2 ⟨?_, ?_⟩
    · rw [← hlohi'.1]
      refine hmono.monotone ?_
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
        simp [poleSide] <;> linarith [hρ.1, hρ.2, (ha 1).1]
    · rw [← hlohi'.2]
      refine hmono.monotone ?_
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
        simp [poleSide] <;> linarith [hρ.1, hρ.2, (ha 0).1]
  · have h := (line_mem_poleSquare_iff b hr (B.angle_mem hφ)).1 hmem
    rw [← hlohi'.1, ← hlohi'.2] at h
    exact ⟨hmono.le_iff_le.1 h.1, hmono.le_iff_le.1 h.2⟩

/-- **The velocity at a slot** is vertical, in the sense of the half. -/
theorem exists_velocity (hr : IsLineRadius r) (j : Fin 2) {a : ℝ}
    (hang : B.angle 1 (π / 2 + poleSide j * a) = slotAngle (turnHeight b j)) :
    ∃ w > (0 : ℝ), HasDerivAt (B.poleRay j) (w • (!₂[0, side b * poleSide j] : Plane)) a := by
  set ang := slotAngle (turnHeight b j) with hangdef
  have hh : turnHeight b j ∈ Icc (3 / 20 : ℝ) (3 / 8) := by
    obtain ⟨-, -, -, hlo, hlohi⟩ := pole_heights b
    unfold turnHeight
    split_ifs <;> constructor <;> linarith
  have hcos : 1 / 2 < Real.cos ang := by
    rw [hangdef, slotAngle, Real.cos_arctan, lt_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
    have : √(1 + (5 / 2 * turnHeight b j) ^ 2) ≤ 7 / 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [hh.1, hh.2]
    linarith
  set A' := deriv (B.angle 1) (π / 2 + poleSide j * a) with hA'
  have hA'pos : 0 < A' := B.angle_deriv 1 _
  have hAd : HasDerivAt (fun ρ => B.angle 1 (π / 2 + poleSide j * ρ)) (A' * poleSide j) a := by
    have hs1 : ContDiff ℝ ∞ (B.angle 1) :=
      B.angle_smooth.comp (contDiff_const.prodMk contDiff_id)
    refine (hs1.differentiable (by simp) _).hasDerivAt.comp a ?_
    simpa using ((hasDerivAt_id a).const_mul (poleSide j)).const_add (π / 2)
  refine ⟨2 / 5 * (A' / Real.cos ang ^ 2), by
    have : 0 < Real.cos ang := by linarith
    positivity, ?_⟩
  have hev : ∀ᶠ ρ in 𝓝 a, B.poleRay j ρ = !₂[2 / 5,
      side b * (2 / 5 * Real.tan (B.angle 1 (π / 2 + poleSide j * ρ)))] := by
    have hc : ContinuousAt (fun ρ => Real.cos (B.angle 1 (π / 2 + poleSide j * ρ))) a :=
      Real.continuous_cos.continuousAt.comp hAd.continuousAt
    filter_upwards [hc.eventually (eventually_gt_nhds (show 1 / 2 <
      Real.cos (B.angle 1 (π / 2 + poleSide j * a)) by rw [hang]; exact hcos))] with ρ hρ
    simp only [poleRay, line_eq b hr hρ.le]
  have ht := (Real.hasDerivAt_tan (show Real.cos (B.angle 1 (π / 2 + poleSide j * a)) ≠ 0 by
    rw [hang]; linarith)).comp a hAd
  have hd := ((hasDerivWithinAt_pair (hasDerivWithinAt_const a univ (2 / 5 : ℝ))
    ((ht.const_mul (2 / 5)).const_mul (side b)).hasDerivWithinAt).hasDerivAt
      univ_mem).congr_of_eventuallyEq hev
  refine hd.congr_deriv ?_
  rw [hang]
  ext i
  fin_cases i <;> simp
  ring

end CapBand

end DefectTQFT.FRS

end
