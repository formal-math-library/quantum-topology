/-
The shift of the angle that carries four places of a circle each onto the next.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.AngleShift
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Finger
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Four places on a circle

Above the places of the slots, in thousandths, lie four points `(±20, 57)`, `(±7, 60)` of one
circle about the origin.  A periodic amount of angle is constant near each and turns each onto the
next, the last round the bottom onto the first; the shifted angle increases with the angle, so the
scaled shift is a homeomorphism.

## Main definitions

* `Canon.CraneYetter.slotTop`, `slotAngle`: the points and their angles;
* `Canon.CraneYetter.rotGain`, `rotAmount`: the turn of a point and the periodic amount.

## Main results

* `Canon.CraneYetter.rotAmount_eq`: it is constant in the sector of a point;
* `Canon.CraneYetter.strictMono_rotAmount`: the scaled shifted angle increases;
* `Canon.CraneYetter.angleShift_of_sector`: in a sector the shift is a rotation.
-/

open Set Function Real

noncomputable section

namespace Canon.CraneYetter

/-- The four points above the slots, in thousandths. -/
def slotTop : Fin 4 → ℂ :=
  ![⟨-20, 57⟩, ⟨-7, 60⟩, ⟨7, 60⟩, ⟨20, 57⟩]

/-- Their angles from the top. -/
def slotAngle : Fin 4 → ℝ :=
  ![-arctan (20 / 57), -arctan (7 / 60), arctan (7 / 60), arctan (20 / 57)]

/-- The half width of the sector of each point. -/
def sectorWidth : ℝ :=
  arctan (6 / √3649)

/-- How far a point turns onto the next. -/
def rotGain (m : Fin 4) : ℝ :=
  if m = 3 then slotAngle 0 + 2 * π - slotAngle 3 else slotAngle (m + 1) - slotAngle m

/-- The gap after the sector of a point. -/
def sectorGap (m : Fin 4) : ℝ :=
  rotGain m - 2 * sectorWidth

/-- A part of the range of the angle, from its start. -/
def rampPart (e f ψ : ℝ) : ℝ :=
  max e (min f ψ) - e

/-- The amount on one period from the first sector on. -/
def rotBase (ψ : ℝ) : ℝ :=
  rotGain 0 + ∑ k, (rotGain (k + 1) - rotGain k) / sectorGap k *
    rampPart (slotAngle k + sectorWidth) (slotAngle k + sectorWidth + sectorGap k) ψ

/-- The periodic amount of the turn. -/
def rotAmount (ψ : ℝ) : ℝ :=
  rotBase (toIcoMod Real.two_pi_pos (slotAngle 0 - sectorWidth) ψ)

theorem le_arctan_of_sq {x : ℝ} (hx : 0 ≤ x) : x / (1 + x ^ 2) ≤ arctan x ∧ arctan x ≤ x := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope arctan (fun y => 1 / (1 + y ^ 2)) hx'
    continuous_arctan.continuousOn fun y _ => hasDerivAt_arctan y
  rw [arctan_zero, sub_zero, sub_zero, eq_div_iff hx'.ne'] at e
  rw [← e]
  have h1 : c ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hc.1.le hc.2.le 2
  constructor
  · rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith

theorem sqrt_circle_bounds : (60 : ℝ) < √3649 ∧ √3649 < 61 :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num),
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

theorem sectorWidth_mem : sectorWidth ∈ Ioc (0 : ℝ) (1 / 10) := by
  have h := sqrt_circle_bounds.1
  refine ⟨arctan_pos.2 (by positivity), (le_arctan_of_sq (by positivity)).2.trans ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem sectorGap_pos (m : Fin 4) : 0 < sectorGap m := by
  obtain ⟨hw, hw'⟩ := sectorWidth_mem
  have ha := le_arctan_of_sq (show (0 : ℝ) ≤ 20 / 57 by norm_num)
  have hb := le_arctan_of_sq (show (0 : ℝ) ≤ 7 / 60 by norm_num)
  have hc := le_arctan_of_sq (show (0 : ℝ) ≤ 801 / 3560 by norm_num)
  have e : arctan (801 / 3560) + arctan (7 / 60) = arctan (20 / 57) := by
    rw [arctan_add (by norm_num)]
    norm_num
  have h1 := Real.pi_gt_three
  norm_num at ha hb hc
  fin_cases m <;> simp [sectorGap, rotGain, slotAngle] <;> linarith

theorem rampPart_add {e f g ψ : ℝ} (hef : e ≤ f) (hfg : f ≤ g) :
    rampPart e f ψ + rampPart f g ψ = rampPart e g ψ := by
  rcases le_total ψ f with h | h
  · simp [rampPart, min_eq_right h, min_eq_right (h.trans hfg), max_eq_left h]
  · simp [rampPart, min_eq_left h, max_eq_right hef, max_eq_right (le_min hfg h),
      max_eq_right (hef.trans (le_min hfg h))]

theorem rampPart_of_le {e f ψ : ℝ} (h : ψ ≤ e) : rampPart e f ψ = 0 := by
  simp [rampPart, max_eq_left ((min_le_right _ _).trans h)]

theorem rampPart_of_ge {e f ψ : ℝ} (hef : e ≤ f) (h : f ≤ ψ) : rampPart e f ψ = f - e := by
  simp [rampPart, min_eq_left h, max_eq_right hef]

theorem monotone_rampPart (e f : ℝ) : Monotone (rampPart e f) := fun _ _ h =>
  sub_le_sub_right (max_le_max le_rfl (min_le_min le_rfl h)) _

theorem rampPart_sub_le (e f : ℝ) {x y : ℝ} (h : x ≤ y) :
    rampPart e f y - rampPart e f x ≤ y - x := by
  simp only [rampPart, sub_sub_sub_cancel_right]
  rcases le_total (max e (min f x)) (max e (min f y)) with c | c
  · refine (le_abs_self _).trans ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa) ?_))
    exact (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (by simpa) (abs_of_nonneg (sub_nonneg.2 h)).le)
  · linarith

/-- The sector after a gap begins where the next point's does. -/
theorem slotAngle_succ (m : Fin 4) (hm : m ≠ 3) :
    slotAngle m + sectorWidth + sectorGap m = slotAngle (m + 1) - sectorWidth := by
  rw [sectorGap, rotGain, if_neg hm]; ring

theorem strictMonoOn_rotBase :
    StrictMonoOn (fun ψ => ψ + rotBase ψ) univ := by
  intro x _ y _ hxy
  obtain ⟨hw, -⟩ := sectorWidth_mem
  set e : Fin 4 → ℝ := fun k => slotAngle k + sectorWidth with he
  set f : Fin 4 → ℝ := fun k => slotAngle k + sectorWidth + sectorGap k
  have hef : ∀ k, e k ≤ f k := fun k => by simp only [e, f]; linarith [sectorGap_pos k]
  have hfe : ∀ k, k ≠ 3 → f k ≤ e (k + 1) := fun k hk => by
    simp only [e, f, slotAngle_succ k hk]; linarith
  have a1 := hfe 0 (by decide)
  have a2 := hfe 1 (by decide)
  have a3 := hfe 2 (by decide)
  set Δ : ℝ → ℝ → ℝ := fun a b => rampPart a b y - rampPart a b x
  have hΔ : ∀ a b, 0 ≤ Δ a b := fun a b => sub_nonneg.2 (monotone_rampPart a b hxy.le)
  have hadd : ∀ a b c, a ≤ b → b ≤ c → Δ a b + Δ b c = Δ a c := fun a b c h h' => by
    simp only [Δ, ← rampPart_add h h']; ring
  have htot : Δ (e 0) (f 0) + Δ (e 1) (f 1) + Δ (e 2) (f 2) + Δ (e 3) (f 3) ≤ y - x := by
    have h0 := hef 0
    have h1 := hef 1
    have h2 := hef 2
    have h3 := hef 3
    simp only [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
      show (2 : Fin 4) + 1 = 3 from rfl] at a1 a2 a3
    linarith [hadd _ _ _ h0 a1, hadd _ _ _ (h0.trans a1) h1,
      hadd _ _ _ ((h0.trans a1).trans h1) a2, hadd _ _ _ (((h0.trans a1).trans h1).trans a2) h2,
      hadd _ _ _ ((((h0.trans a1).trans h1).trans a2).trans h2) a3,
      hadd _ _ _ (((((h0.trans a1).trans h1).trans a2).trans h2).trans a3) h3,
      rampPart_sub_le (e 0) (f 3) hxy.le, hΔ (f 0) (e 1), hΔ (f 1) (e 2), hΔ (f 2) (e 3)]
  have hsum : rotBase y - rotBase x =
      ∑ k, (rotGain (k + 1) - rotGain k) / sectorGap k * Δ (e k) (f k) := by
    simp only [rotBase, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Δ, mul_sub, e, f]
  have hpos : ∀ k, 0 < 1 + (rotGain (k + 1) - rotGain k) / sectorGap k := fun k => by
    have h' := sectorGap_pos (k + 1)
    have e' : rotGain (k + 1) - rotGain k = sectorGap (k + 1) - sectorGap k := by
      simp [sectorGap]
    rw [e', one_add_div (sectorGap_pos k).ne', add_sub_cancel]
    exact div_pos h' (sectorGap_pos k)
  have hkey : 0 < (y - x) + (rotBase y - rotBase x) := by
    rw [hsum]
    simp only [Fin.sum_univ_four]
    rcases htot.eq_or_lt with c | c
    · by_contra! hn
      have hz : ∀ k, 0 ≤ (1 + (rotGain (k + 1) - rotGain k) / sectorGap k) * Δ (e k) (f k) :=
        fun k => mul_nonneg (hpos k).le (hΔ _ _)
      have z : ∀ k, Δ (e k) (f k) = 0 := fun k => by
        have hk := hz 0
        have hk1 := hz 1
        have hk2 := hz 2
        have hk3 := hz 3
        have : (1 + (rotGain (k + 1) - rotGain k) / sectorGap k) * Δ (e k) (f k) = 0 := by
          fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith
        exact (mul_eq_zero.1 this).resolve_left (hpos k).ne'
      simp only [z] at c
      linarith
    · nlinarith [mul_nonneg (hpos 0).le (hΔ (e 0) (f 0)), mul_nonneg (hpos 1).le (hΔ (e 1) (f 1)),
        mul_nonneg (hpos 2).le (hΔ (e 2) (f 2)), mul_nonneg (hpos 3).le (hΔ (e 3) (f 3))]
  show x + rotBase x < y + rotBase y
  linarith

theorem rotBase_ends :
    rotBase (slotAngle 0 - sectorWidth + 2 * π) = rotBase (slotAngle 0 - sectorWidth) := by
  obtain ⟨hw, -⟩ := sectorWidth_mem
  have g := sectorGap_pos
  have s0 := slotAngle_succ 0 (by decide)
  have s1 := slotAngle_succ 1 (by decide)
  have s2 := slotAngle_succ 2 (by decide)
  simp only [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
    show (2 : Fin 4) + 1 = 3 from rfl] at s0 s1 s2
  have e3 : slotAngle 3 + sectorWidth + sectorGap 3 = slotAngle 0 - sectorWidth + 2 * π := by
    rw [sectorGap, rotGain, if_pos rfl]; ring
  have low : ∀ k : Fin 4, slotAngle 0 - sectorWidth ≤ slotAngle k + sectorWidth := fun k => by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [g 0, g 1, g 2]
  have high : ∀ k : Fin 4,
      slotAngle k + sectorWidth + sectorGap k ≤ slotAngle 0 - sectorWidth + 2 * π := fun k => by
    rw [← e3]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [g 0, g 1, g 2, g 3]
  have top : ∀ k : Fin 4, rampPart (slotAngle k + sectorWidth)
      (slotAngle k + sectorWidth + sectorGap k) (slotAngle 0 - sectorWidth + 2 * π) = sectorGap k :=
    fun k => by rw [rampPart_of_ge (by linarith [g k]) (high k), add_sub_cancel_left]
  have bot : ∀ k : Fin 4, rampPart (slotAngle k + sectorWidth)
      (slotAngle k + sectorWidth + sectorGap k) (slotAngle 0 - sectorWidth) = 0 :=
    fun k => rampPart_of_le (low k)
  simp only [rotBase, top, bot, mul_zero, Finset.sum_const_zero,
    fun k : Fin 4 => div_mul_cancel₀ (rotGain (k + 1) - rotGain k) (g k).ne']
  simp [Fin.sum_univ_four]
  ring

theorem periodic_rotAmount : Periodic rotAmount (2 * π) := fun ψ => by
  simp [rotAmount, toIcoMod_add_right]

theorem continuous_rotAmount : Continuous rotAmount := by
  have hb : Continuous rotBase := by unfold rotBase rampPart; fun_prop
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have h := AddCircle.liftIco_continuous (f := rotBase) rotBase_ends.symm hb.continuousOn
  have e : rotAmount = AddCircle.liftIco (2 * π) (slotAngle 0 - sectorWidth) rotBase ∘
      ((↑) : ℝ → AddCircle (2 * π)) := by
    funext ψ
    rw [comp_apply, ← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (slotAngle 0 - sectorWidth) ψ,
      AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero,
      AddCircle.liftIco_coe_apply (toIcoMod_mem_Ico _ _ _)]
    simp [rotAmount]
  rw [e]
  exact h.comp (AddCircle.continuous_mk' _)

/-- The shifted angle, scaled by a share, increases with the angle. -/
theorem strictMono_rotAmount {χ : ℝ} (hχ : χ ∈ Icc (0 : ℝ) 1) :
    StrictMono fun ψ => ψ + χ * rotAmount ψ := by
  have hF : StrictMono fun ψ => ψ + rotAmount ψ := fun x y hxy => by
    set a := slotAngle 0 - sectorWidth
    have dx := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos a x
    have dy := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos a y
    simp only [zsmul_eq_mul] at dx dy
    have mx := toIcoMod_mem_Ico Real.two_pi_pos a x
    have my := toIcoMod_mem_Ico Real.two_pi_pos a y
    simp only [rotAmount]
    set x' := toIcoMod Real.two_pi_pos a x
    set y' := toIcoMod Real.two_pi_pos a y
    set nx := toIcoDiv Real.two_pi_pos a x
    set ny := toIcoDiv Real.two_pi_pos a y
    rcases lt_trichotomy nx ny with h | h | h
    · have h' : (nx : ℝ) + 1 ≤ ny := by exact_mod_cast h
      have := strictMonoOn_rotBase trivial trivial (show x' < a + 2 * π from mx.2)
      have := strictMonoOn_rotBase.monotoneOn trivial trivial (show a ≤ y' from my.1)
      have := mul_le_mul_of_nonneg_right h' Real.two_pi_pos.le
      simp only [rotBase_ends, a] at *
      linarith
    · rw [h] at dx
      have := strictMonoOn_rotBase trivial trivial (show x' < y' by linarith)
      linarith
    · have h' : (ny : ℝ) + 1 ≤ nx := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right h' Real.two_pi_pos.le
      linarith [mx.1, my.2]
  intro x y hxy
  have := hF hxy
  rcases hχ.1.eq_or_lt with h | h
  · simp only [← h, zero_mul, add_zero]; exact hxy
  · nlinarith [mul_lt_mul_of_pos_left this h, mul_le_mul_of_nonneg_left hxy.le
      (sub_nonneg.2 hχ.2)]

/-- The inner product with a point above a slot. -/
def topDot (m : Fin 4) (w : ℂ) : ℝ :=
  w.re * (slotTop m).re + w.im * (slotTop m).im

/-- The points in the sector of a point above a slot. -/
def InSector (m : Fin 4) (w : ℂ) : Prop :=
  0 < topDot m w ∧ |w.re * (slotTop m).im - w.im * (slotTop m).re| * √3649 ≤ 6 * topDot m w

theorem sq_norm_slotTop (m : Fin 4) : (slotTop m).re ^ 2 + (slotTop m).im ^ 2 = 3649 := by
  fin_cases m <;> norm_num [slotTop]

theorem slotTop_eq (m : Fin 4) :
    slotTop m = Complex.I * ((√3649 : ℂ) * Complex.exp ((-slotAngle m : ℝ) * Complex.I)) := by
  have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3649 by norm_num)
  have h0 : (0 : ℝ) < √3649 := by positivity
  have e20 : √(1 + (20 / 57 : ℝ) ^ 2) = √3649 / 57 := by
    rw [show (1 : ℝ) + (20 / 57) ^ 2 = 3649 / 57 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have e7 : √(1 + (7 / 60 : ℝ) ^ 2) = √3649 / 60 := by
    rw [show (1 : ℝ) + (7 / 60) ^ 2 = 3649 / 60 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  apply Complex.ext <;> fin_cases m <;>
    simp [slotTop, slotAngle, Complex.exp_re, Complex.exp_im, sin_arctan, cos_arctan, e20, e7] <;>
    field_simp

/-- Turning a point above a slot by its gain gives the next. -/
theorem slotTop_mul_gain (m : Fin 4) :
    slotTop m * Complex.exp ((-rotGain m : ℝ) * Complex.I) = slotTop (m + 1) := by
  rw [slotTop_eq, slotTop_eq, mul_assoc, mul_assoc, ← Complex.exp_add]
  congr 2
  rw [Complex.exp_eq_exp_iff_exists_int]
  rcases eq_or_ne m 3 with rfl | h
  · exact ⟨-1, by simp [rotGain, show (3 : Fin 4) + 1 = 0 from rfl]; ring⟩
  · exact ⟨0, by simp [rotGain, if_neg h]; ring⟩

/-- The amount is the gain of a point in its sector. -/
theorem rotAmount_eq (m : Fin 4) {ψ : ℝ} (h : |ψ - slotAngle m| ≤ sectorWidth) :
    rotAmount ψ = rotGain m := by
  obtain ⟨hw, -⟩ := sectorWidth_mem
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have g := sectorGap_pos
  have s0 := slotAngle_succ 0 (by decide)
  have s1 := slotAngle_succ 1 (by decide)
  have s2 := slotAngle_succ 2 (by decide)
  simp only [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
    show (2 : Fin 4) + 1 = 3 from rfl] at s0 s1 s2
  have e3 : slotAngle 3 + sectorWidth + sectorGap 3 = slotAngle 0 - sectorWidth + 2 * π := by
    rw [sectorGap, rotGain, if_pos rfl]; ring
  have hmem : ψ ∈ Ico (slotAngle 0 - sectorWidth) (slotAngle 0 - sectorWidth + 2 * π) := by
    fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1 h2 ⊢ <;>
      constructor <;> linarith [g 0, g 1, g 2, g 3]
  rw [rotAmount, (toIcoMod_eq_self Real.two_pi_pos).2 hmem, rotBase]
  have lo : ∀ k : Fin 4, m ≤ k → rampPart (slotAngle k + sectorWidth)
      (slotAngle k + sectorWidth + sectorGap k) ψ = 0 := fun k hk => by
    refine rampPart_of_le ?_
    fin_cases m <;> fin_cases k <;> simp at hk <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h2 ⊢ <;>
      linarith [g 0, g 1, g 2, g 3]
  have hi : ∀ k : Fin 4, k < m → rampPart (slotAngle k + sectorWidth)
      (slotAngle k + sectorWidth + sectorGap k) ψ = sectorGap k := fun k hk => by
    rw [rampPart_of_ge (by linarith [g k]) ?_, add_sub_cancel_left]
    fin_cases m <;> fin_cases k <;> simp at hk <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1 ⊢ <;>
      linarith [g 0, g 1, g 2, g 3]
  have e : ∀ k : Fin 4, (rotGain (k + 1) - rotGain k) / sectorGap k * sectorGap k =
      rotGain (k + 1) - rotGain k := fun k => div_mul_cancel₀ _ (g k).ne'
  rw [Fin.sum_univ_four]
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  · rw [lo 0 le_rfl, lo 1 (by decide), lo 2 (by decide), lo 3 (by decide)]; ring
  · rw [hi 0 (by decide), lo 1 le_rfl, lo 2 (by decide), lo 3 (by decide), e]
    simp only [show (0 : Fin 4) + 1 = 1 from rfl]; ring
  · rw [hi 0 (by decide), hi 1 (by decide), lo 2 le_rfl, lo 3 (by decide), e, e]
    simp only [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl]; ring
  · rw [hi 0 (by decide), hi 1 (by decide), hi 2 (by decide), lo 3 le_rfl, e, e, e]
    simp only [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
      show (2 : Fin 4) + 1 = 3 from rfl]; ring

/-- A point of a sector at a representative of its angle. -/
theorem exists_angle_of_sector {m : Fin 4} {w : ℂ} (h : InSector m w) :
    ∃ ψ, |ψ - slotAngle m| ≤ sectorWidth ∧ ∃ k : ℤ, topAngle w = ψ + k * (2 * π) := by
  obtain ⟨hdot, hcross⟩ := h
  set θ : Real.Angle := ((topAngle w - slotAngle m : ℝ) : Real.Angle) with hθ
  set d := θ.toReal
  obtain ⟨k, hk⟩ : ∃ k : ℤ, topAngle w - slotAngle m - d = 2 * π * k :=
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (by simp [d, hθ])
  refine ⟨slotAngle m + d, ?_, k, by linarith⟩
  rw [add_sub_cancel_left]
  have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3649 by norm_num)
  have hρ : (0 : ℝ) < √3649 := by positivity
  have hw0 : w ≠ 0 := fun e => by simp [e, topDot] at hdot
  have hcos : Real.cos d = Real.cos (topAngle w - slotAngle m) := by
    rw [← Real.Angle.cos_coe (topAngle w - slotAngle m), ← hθ, ← Real.Angle.cos_toReal]
  have hsin : Real.sin d = Real.sin (topAngle w - slotAngle m) := by
    rw [← Real.Angle.sin_coe (topAngle w - slotAngle m), ← hθ, ← Real.Angle.sin_toReal]
  have ew := eq_topAngle w
  have eq' := slotTop_eq m
  have wre : w.re = ‖w‖ * Real.sin (topAngle w) := by
    conv_lhs => rw [ew]
    simp [Complex.exp_re, Complex.exp_im]
  have wim : w.im = ‖w‖ * Real.cos (topAngle w) := by
    conv_lhs => rw [ew]
    simp [Complex.exp_re, Complex.exp_im]
  have qre : (slotTop m).re = √3649 * Real.sin (slotAngle m) := by
    rw [eq']; simp [Complex.exp_re, Complex.exp_im]
  have qim : (slotTop m).im = √3649 * Real.cos (slotAngle m) := by
    rw [eq']; simp [Complex.exp_re, Complex.exp_im]
  have e1 : topDot m w = ‖w‖ * √3649 * Real.cos d := by
    rw [hcos, Real.cos_sub, topDot, wre, wim, qre, qim]; ring
  have e2 : w.re * (slotTop m).im - w.im * (slotTop m).re = ‖w‖ * √3649 * Real.sin d := by
    rw [hsin, Real.sin_sub, wre, wim, qre, qim]; ring
  have hn : 0 < ‖w‖ * √3649 := mul_pos (norm_pos_iff.2 hw0) hρ
  rw [e1] at hdot hcross
  rw [e2, abs_mul, abs_of_pos hn] at hcross
  have hc : 0 < Real.cos d := pos_of_mul_pos_right hdot hn.le
  have hd : |d| < π / 2 := by
    by_contra! hd
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := |d|) hd
      (by linarith [abs_le.2 ⟨(Real.Angle.neg_pi_lt_toReal θ).le, Real.Angle.toReal_le_pi θ⟩,
        Real.pi_pos])
    rw [Real.cos_abs] at this
    linarith
  have ht : |Real.tan d| ≤ 6 / √3649 := by
    rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hc, div_le_div_iff₀ hc hρ]
    nlinarith
  obtain ⟨d1, d2⟩ := abs_lt.1 hd
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  rw [← arctan_tan d1 d2, sectorWidth, abs_le, ← arctan_neg]
  exact ⟨arctan_strictMono.monotone t1, arctan_strictMono.monotone t2⟩

/-- In a sector the shift is a rotation. -/
theorem angleShift_of_sector {m : Fin 4} {w : ℂ} (h : InSector m w) (χ : ℝ → ℝ) :
    angleShift rotAmount χ w = w * Complex.exp ((-(χ ‖w‖ * rotGain m) : ℝ) * Complex.I) := by
  obtain ⟨ψ, hψ, hk⟩ := exists_angle_of_sector h
  exact angleShift_rigid periodic_rotAmount hk (rotAmount_eq m hψ)

/-- The disc of a point above a slot lies in its sector. -/
theorem inSector_of_near {m : Fin 4} {e : ℂ} (he : ‖e‖ ≤ 4) : InSector m (slotTop m + e) := by
  have hρ := sqrt_circle_bounds
  have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3649 by norm_num)
  have hq := sq_norm_slotTop m
  set a := (slotTop m).re
  set b := (slotTop m).im
  have hsq : e.re * e.re + e.im * e.im ≤ 16 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg e]
  have hd : |e.re * a + e.im * b| ≤ 4 * √3649 :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (e.re * b - e.im * a)]) (by positivity)
  have hc : |e.re * b - e.im * a| ≤ 4 * √3649 :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (e.re * a + e.im * b)]) (by positivity)
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have ed : topDot m (slotTop m + e) = 3649 + (e.re * a + e.im * b) := by
    simp only [topDot, Complex.add_re, Complex.add_im]; linear_combination hq
  refine ⟨by rw [ed]; linarith, ?_⟩
  rw [ed]
  simp only [Complex.add_re, Complex.add_im]
  rw [show (a + e.re) * b - (b + e.im) * a = e.re * b - e.im * a by ring]
  nlinarith [mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg 3649)]

end Canon.CraneYetter

end
