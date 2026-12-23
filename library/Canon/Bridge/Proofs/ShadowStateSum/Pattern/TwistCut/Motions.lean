/-
The shift at the bottom and the rotation above it as motions of four discs.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.Gauge
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.ShiftPicture

/-!
# Two motions with the same effect

The shift at the bottom and the conjugate by the lift of the rotation along the circle above the
slots, undone in small collars, move the four discs by translations along paths in which the last
strand stays below the other three.  So the one followed by the inverse of the other is isotopic to
the identity holding the discs.

## Main definitions

* `Canon.CraneYetter.partShift`, `collarTurn`: the rotation and the turns undoing it;
* `Canon.CraneYetter.arcTwist`: the conjugated rotation.

## Main results

* `Canon.CraneYetter.exists_shiftIsotopy`: the isotopy.
-/

open Set Function Metric unitInterval
open BordismPresentation.GenusZero
open Surface

noncomputable section

namespace Canon.CraneYetter

/-- One motion after another and a third, by thirds of the time. -/
theorem exists_threeStage {ι : Type*} {R d : ℝ} {cA cB cC : I → ι → ℂ} {F G H : I → ℂ ≃ₜ ℂ}
    (hF : IsDiscMotion R d cA F) (hG : IsDiscMotion R d cB G) (hH : IsDiscMotion R d cC H)
    (hd : 0 ≤ d) (e e' : ι → ι) (he : ∀ i, cA 1 i = cB 0 (e i))
    (he' : ∀ i, cB 1 i = cC 0 (e' i)) :
    ∃ c N, IsDiscMotion R d c N ∧ Continuous c ∧ N 1 = H 1 * G 1 * F 1 ∧
      (∀ i, c 0 i = cA 0 i) ∧ (∀ i, c 1 i = cC 1 (e' (e i))) ∧
      ∀ t : I, (∃ a, ∀ i, c t i = cA a i) ∨ (∃ a, ∀ i, c t i = cB a (e i)) ∨
        ∃ a, ∀ i, c t i = cC a (e' (e i)) := by
  let τ : ℝ → I → I := fun k t => projIcc 0 1 zero_le_one (3 * (t : ℝ) - k)
  have hτ : ∀ k, Continuous (τ k) := fun k => continuous_projIcc.comp (by fun_prop)
  have τ0 : ∀ k (t : I), 3 * (t : ℝ) ≤ k → τ k t = 0 := fun k t h =>
    projIcc_of_le_left _ (by linarith)
  have τ1 : ∀ k (t : I), k + 1 ≤ 3 * (t : ℝ) → τ k t = 1 := fun k t h =>
    projIcc_of_right_le _ (by linarith)
  let N : I → ℂ ≃ₜ ℂ := fun t => H (τ 2 t) * G (τ 1 t) * F (τ 0 t)
  let c : I → ι → ℂ := fun t i => N t (cA 0 i)
  have hN : Continuous fun q : I × ℂ => N q.1 q.2 :=
    hH.continuous.comp (((hτ 2).comp continuous_fst).prodMk
      (hG.continuous.comp (((hτ 1).comp continuous_fst).prodMk
        (hF.continuous.comp (((hτ 0).comp continuous_fst).prodMk continuous_snd)))))
  have hcase : ∀ t : I, (∀ i w, ‖w‖ ≤ d → N t (cA 0 i + w) = cA (τ 0 t) i + w) ∨
      (∀ i w, ‖w‖ ≤ d → N t (cA 0 i + w) = cB (τ 1 t) (e i) + w) ∨
      ∀ i w, ‖w‖ ≤ d → N t (cA 0 i + w) = cC (τ 2 t) (e' (e i)) + w := fun t => by
    rcases le_or_gt (3 * (t : ℝ)) 1 with h1 | h1
    · refine .inl fun i w hw => ?_
      simp only [N, Homeomorph.mul_apply, τ0 2 t (by linarith), τ0 1 t h1, hH.zero, hG.zero,
        Homeomorph.one_apply, hF.disc _ i w hw]
    have a1 : τ 0 t = 1 := τ1 0 t (by linarith)
    rcases le_or_gt (3 * (t : ℝ)) 2 with h2 | h2
    · refine .inr (.inl fun i w hw => ?_)
      simp only [N, Homeomorph.mul_apply, τ0 2 t h2, hH.zero, Homeomorph.one_apply, a1,
        hF.disc _ i w hw, he, hG.disc _ _ w hw]
    · refine .inr (.inr fun i w hw => ?_)
      simp only [N, Homeomorph.mul_apply, a1, τ1 1 t (by linarith), hF.disc _ i w hw, he,
        hG.disc _ _ w hw, he', hH.disc _ _ w hw]
  have hz : ∀ {t i} {x : ℂ}, (∀ w, ‖w‖ ≤ d → N t (cA 0 i + w) = x + w) → c t i = x :=
    fun {t i x} h => by simpa [c] using h 0 (by simpa using hd)
  refine ⟨c, N, ⟨hN, ?_, fun t z hz' => ?_, fun t i w hw => ?_⟩, ?_, ?_, fun i => ?_, fun i => ?_,
    fun t => ?_⟩
  · simp only [N, τ0 2 0 (by norm_num), τ0 1 0 (by norm_num), τ0 0 0 (by norm_num), hF.zero,
      hG.zero, hH.zero, mul_one]
  · simp only [N, Homeomorph.mul_apply, hF.outside _ z hz', hG.outside _ z hz',
      hH.outside _ z hz']
  · have hc0 : c 0 i = cA 0 i := by
      simp only [c, N, τ0 2 0 (by norm_num), τ0 1 0 (by norm_num), τ0 0 0 (by norm_num),
        hF.zero, hG.zero, hH.zero, mul_one, Homeomorph.one_apply]
    rw [hc0]
    rcases hcase t with h | h | h <;> rw [h i w hw, hz (h i)]
  · refine continuous_pi fun i => ?_
    have hi : Continuous fun t : I => ((t, cA 0 i) : I × ℂ) := Continuous.prodMk_left _
    simpa only [comp_def] using hN.comp hi
  · simp only [N, τ1 2 1 (by norm_num), τ1 1 1 (by norm_num), τ1 0 1 (by norm_num)]
  · simp only [c, N, τ0 2 0 (by norm_num), τ0 1 0 (by norm_num), τ0 0 0 (by norm_num),
      hF.zero, hG.zero, hH.zero, mul_one, Homeomorph.one_apply]
  · have h0 : ‖(0 : ℂ)‖ ≤ d := by simpa using hd
    have := hF.disc 1 i 0 h0
    have := hG.disc 1 (e i) 0 h0
    have := hH.disc 1 (e' (e i)) 0 h0
    simp_all [c, N, τ1 2 1 (by norm_num), τ1 1 1 (by norm_num), τ1 0 1 (by norm_num)]
  · rcases hcase t with h | h | h
    exacts [.inl ⟨_, fun i => hz (h i)⟩, .inr (.inl ⟨_, fun i => hz (h i)⟩),
      .inr (.inr ⟨_, fun i => hz (h i)⟩)]

theorem exchangeCentre_one (p : Fin 3) (lay : Fin 4 → ℤ) (m : Fin 4) :
    exchangeCentre p lay (unitClamp (2 * ((1 : I) : ℝ))) m =
      slotCentre (Equiv.swap p.castSucc p.succ m) := by
  simp only [exchangeCentre, exchangePlace, slotCentre, show ((1 : I) : ℝ) = 1 from rfl,
    unitClamp_of_one_le (show (1 : ℝ) ≤ 2 * 1 by norm_num),
    unitClamp_of_one_le (show (1 : ℝ) ≤ 3 * 1 - 1 by norm_num),
    unitClamp_of_one_le (show (1 : ℝ) ≤ 3 * 1 - 2 by norm_num),
    unitClamp_of_one_le (show (1 : ℝ) ≤ 3 * 1 by norm_num)]
  apply Complex.ext <;> simp

theorem exchangeCentre_start (p : Fin 3) (lay : Fin 4 → ℤ) (m : Fin 4) :
    exchangeCentre p lay (unitClamp (2 * ((0 : I) : ℝ))) m = slotCentre m := by
  rw [show ((0 : I) : ℝ) = 0 from rfl, mul_zero, unitClamp_of_nonpos le_rfl,
    exchangeCentre_zero]
  rfl

/-- The columns in which the strands stand before the exchanges. -/
def stageColumn : Fin 3 → Fin 4 → Fin 4 :=
  ![![0, 2, 3, 1], ![0, 1, 3, 2], ![0, 1, 2, 3]]

theorem isBelowThree_exchange (p : Fin 3) (t : ℝ) :
    IsBelowThree (fun i => exchangeCentre p (shiftLayer p) t (stageColumn p i)) ∧
      ∀ i, ‖exchangeCentre p (shiftLayer p) t i‖ ≤ 2500 := by
  obtain ⟨u0, u1⟩ := unitClamp_mem (3 * t - 1)
  obtain ⟨a0, a1⟩ := unitClamp_mem (3 * t)
  obtain ⟨b0, b1⟩ := unitClamp_mem (3 * t - 2)
  refine ⟨⟨?_, ?_, fun i hi hre => ?_⟩, fun i => ?_⟩
  · fin_cases p <;>
      simp [exchangeCentre, exchangePlace, stageColumn, strandPlace, Equiv.swap_apply_def] <;>
      linarith
  · fin_cases p <;>
      simp [exchangeCentre, exchangePlace, stageColumn, strandPlace, Equiv.swap_apply_def] <;>
      linarith
  · have hmid : unitClamp (3 * t - 1) ≠ 0 ∧ unitClamp (3 * t - 1) ≠ 1 := by
      constructor <;> intro e <;>
      · fin_cases p <;> fin_cases i <;>
          simp [exchangeCentre, exchangePlace, stageColumn, strandPlace, Equiv.swap_apply_def, e]
            at hi hre <;>
          norm_num at hre
    have ha : unitClamp (3 * t) = 1 := unitClamp_of_one_le (by
      by_contra! h; exact hmid.1 (unitClamp_of_nonpos (by linarith)))
    have hb : unitClamp (3 * t - 2) = 0 := unitClamp_of_nonpos (by
      by_contra! h; exact hmid.2 (unitClamp_of_one_le (by linarith)))
    fin_cases p <;> fin_cases i <;>
      simp [exchangeCentre, exchangePlace, stageColumn, strandPlace, Equiv.swap_apply_def,
        shiftLayer, ha, hb] at hi hre ⊢ <;>
      linarith
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hl : |(shiftLayer p i : ℝ)| ≤ 2 := by
      fin_cases p <;> fin_cases i <;> simp [shiftLayer]
    have hx : ∀ j, |(strandPlace j).1| ≤ 1 / 50 := fun j => by
      fin_cases j <;> norm_num [strandPlace, abs_le]
    have hy : ∀ j, |(strandPlace j).2| ≤ 3 / 125 := fun j => by
      fin_cases j <;> norm_num [strandPlace, abs_le]
    set j := Equiv.swap p.castSucc p.succ i
    obtain ⟨l1, l2⟩ := abs_le.1 hl
    obtain ⟨x1, x2⟩ := abs_le.1 (hx i)
    obtain ⟨x3, x4⟩ := abs_le.1 (hx j)
    obtain ⟨y1, y2⟩ := abs_le.1 (hy i)
    obtain ⟨y3, y4⟩ := abs_le.1 (hy j)
    have e1 : |(exchangeCentre p (shiftLayer p) t i).re| ≤ 100 := by
      simp only [exchangeCentre, exchangePlace, abs_le]
      constructor <;> nlinarith
    have e2 : |(exchangeCentre p (shiftLayer p) t i).im| ≤ 2400 := by
      simp only [exchangeCentre, exchangePlace, abs_le]
      constructor <;> nlinarith
    linarith

/-- **The shift at the bottom is a motion below three.** -/
theorem exists_twistMotion : ∃ (c : I → Fin 4 → ℂ) (N : I → ℂ ≃ₜ ℂ),
    IsDiscMotion 20000 4 c N ∧ Continuous c ∧ (∀ t, IsBelowThree (c t)) ∧
      (∀ t i, ‖c t i‖ ≤ 2500) ∧
      (∀ i, c 0 i = slotCentre i ∧ c 1 i = slotCentre (i + 1)) ∧
      ∀ w, shiftMove (bottomPoint w) = bottomPoint (N 1 w) := by
  obtain ⟨F2, hF2, e2⟩ := exists_bottomMotion (isSplitPair_shiftLayer 2)
  obtain ⟨F1, hF1, e1⟩ := exists_bottomMotion (isSplitPair_shiftLayer 1)
  obtain ⟨F0, hF0, e0⟩ := exists_bottomMotion (isSplitPair_shiftLayer 0)
  obtain ⟨c, N, hN, hc, h1, h0, hend, hst⟩ := exists_threeStage hF2 hF1 hF0 (by norm_num)
    (Equiv.swap (Fin.castSucc (2 : Fin 3)) (Fin.succ (2 : Fin 3)))
    (Equiv.swap (Fin.castSucc (1 : Fin 3)) (Fin.succ (1 : Fin 3)))
    (fun i => by rw [exchangeCentre_one, exchangeCentre_start])
    (fun i => by rw [exchangeCentre_one, exchangeCentre_start])
  have col : ∀ i, i = stageColumn 2 i ∧
      Equiv.swap (Fin.castSucc (2 : Fin 3)) (Fin.succ (2 : Fin 3)) i = stageColumn 1 i ∧
      Equiv.swap (Fin.castSucc (1 : Fin 3)) (Fin.succ (1 : Fin 3))
        (Equiv.swap (Fin.castSucc (2 : Fin 3)) (Fin.succ (2 : Fin 3)) i) = stageColumn 0 i := by
    decide
  refine ⟨c, N, hN, hc, fun t => ?_, fun t i => ?_, fun i => ⟨?_, ?_⟩, fun w => ?_⟩
  · rcases hst t with ⟨a, h⟩ | ⟨a, h⟩ | ⟨a, h⟩
    all_goals rw [funext h]
    · convert (isBelowThree_exchange 2 _).1 using 2 with i
      rw [← (col i).1]
    · convert (isBelowThree_exchange 1 _).1 using 2 with i
      rw [← (col i).2.1]
    · convert (isBelowThree_exchange 0 _).1 using 2 with i
      rw [← (col i).2.2]
  · rcases hst t with ⟨a, h⟩ | ⟨a, h⟩ | ⟨a, h⟩ <;> rw [h i] <;>
      exact (isBelowThree_exchange _ _).2 _
  · rw [h0, exchangeCentre_start]
  · rw [hend, exchangeCentre_one]
    congr 1
    revert i; decide
  · rw [h1, Homeomorph.mul_apply, Homeomorph.mul_apply, ← e0, ← e1, ← e2]
    rfl

/-- The share of the rotation: all within radius `80`, none from `100` on. -/
def innerShare (r : ℝ) : ℝ := unitClamp ((100 - r) / 20)

theorem innerShare_of_le {r : ℝ} (h : r ≤ 80) : innerShare r = 1 :=
  unitClamp_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

theorem exists_partShift (χ : I → ℝ → ℝ) (hχ : Continuous fun q : I × ℝ => χ q.1 q.2)
    (hmem : ∀ u r, χ u r ∈ Icc (0 : ℝ) 1) :
    ∃ R : I → ℂ ≃ₜ ℂ, (Continuous fun q : I × ℂ => R q.1 q.2) ∧
      ∀ u w, R u w = angleShift rotAmount (χ u) w := by
  have h : ∀ u, ∃ Φ : ℂ ≃ₜ ℂ, ∀ w, Φ w = angleShift rotAmount (χ u) w := fun u =>
    exists_homeomorph_angleShift periodic_rotAmount (fun r => strictMono_rotAmount (hmem u r))
      continuous_rotAmount (hχ.comp (continuous_const.prodMk continuous_id))
  choose R hR using h
  refine ⟨R, ?_, hR⟩
  simp only [hR]
  exact continuous_angleShift periodic_rotAmount continuous_rotAmount hχ

theorem continuous_innerShare : Continuous innerShare := by unfold innerShare; fun_prop

theorem growingShare_mem (u : I) (r : ℝ) : (u : ℝ) * innerShare r ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg u.2.1 (unitClamp_mem _).1, mul_le_one₀ u.2.2 (unitClamp_mem _).1 (unitClamp_mem _).2⟩

theorem exists_growingShift : ∃ R : I → ℂ ≃ₜ ℂ, (Continuous fun q : I × ℂ => R q.1 q.2) ∧
    ∀ u w, R u w = angleShift rotAmount (fun r => (u : ℝ) * innerShare r) w :=
  exists_partShift (fun u r => (u : ℝ) * innerShare r)
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_innerShare.comp continuous_snd))
    growingShare_mem

/-- The rotation near the origin, growing. -/
def partShift : I → ℂ ≃ₜ ℂ := exists_growingShift.choose

theorem partShift_apply (u : I) (w : ℂ) :
    partShift u w = angleShift rotAmount (fun r => (u : ℝ) * innerShare r) w :=
  exists_growingShift.choose_spec.2 u w

theorem exists_collarTurn : ∃ L : I → ℂ ≃ₜ ℂ, (Continuous fun q : I × ℂ => L q.1 q.2) ∧
    L 0 = 1 ∧
    (∀ u m e, ‖e‖ ≤ 4 →
      L u (slotTop m + e) = slotTop m + e * Complex.exp ((((u : ℝ) * rotGain m : ℝ) : ℂ) *
        Complex.I)) ∧
    ∀ u z, (∀ m, 5 ≤ ‖z - slotTop m‖) → L u z = z := by
  have hd : ∀ (_ : I) (i j : Fin 4), i ≠ j →
      Disjoint (ball (slotTop i) 5) (ball (slotTop j) 5) := fun _ i j hij =>
    ball_disjoint_ball (by rw [dist_eq_norm]; linarith [slotTop_apart hij])
  have hc : ∀ m, Continuous fun q : I × ℂ =>
      Planar.turnHomeo (slotTop m) ((q.1 : ℝ) * rotGain m) 4 5 q.2 := fun m => by
    show Continuous fun q : I × ℂ => Surface.Planar.turn (slotTop m) _ 4 5 q.2
    unfold Surface.Planar.turn
    have := Surface.Planar.continuous_profile 4 5
    fun_prop
  have hf : ∀ (m : Fin 4) (u : I) (z : ℂ), z ∉ ball (slotTop m) 5 →
      Planar.turnHomeo (slotTop m) ((u : ℝ) * rotGain m) 4 5 z = z := fun m u z hz =>
    Surface.Planar.turn_of_ge (by norm_num) (by simpa [dist_eq_norm] using hz)
  obtain ⟨L, hL, hin, hout, hone⟩ := exists_disjoint_family (T := I) (ι := Fin 4)
    (fun _ => slotTop) 5 hd (fun m u => Planar.turnHomeo (slotTop m) ((u : ℝ) * rotGain m) 4 5)
    hc hf
  refine ⟨L, hL, hone 0 fun m => Homeomorph.ext fun z => ?_, fun u m e he => ?_,
    fun u z hz => hout u z fun m => by simpa [dist_eq_norm] using hz m⟩
  · show Surface.Planar.turn _ _ 4 5 z = z
    simp [Surface.Planar.turn]
  · rw [hin m u _ (by simp only [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith)]
    show Surface.Planar.turn _ _ 4 5 _ = _
    rw [Surface.Planar.turn_of_le (by norm_num) (by simpa using he), add_sub_cancel_left]

/-- The turns in the collars that undo the rotation. -/
def collarTurn : I → ℂ ≃ₜ ℂ := exists_collarTurn.choose

theorem norm_slotTop_add_le {m : Fin 4} {e : ℂ} (he : ‖e‖ ≤ 5) : ‖slotTop m + e‖ ≤ 66 := by
  have h : ‖slotTop m‖ ≤ 61 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [sq_norm_eq, sq_norm_slotTop]
    norm_num
  linarith [norm_add_le (slotTop m) e]

/-- The rotation after the turns translates each disc along the circle. -/
theorem partShift_collarTurn (u : I) (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 4) :
    partShift u (collarTurn u (slotTop m + e)) =
      slotTop m * Complex.exp ((-((u : ℝ) * rotGain m) : ℝ) * Complex.I) + e := by
  rw [show collarTurn u (slotTop m + e) = _ from exists_collarTurn.choose_spec.2.2.1 u m e he]
  set v := e * Complex.exp ((((u : ℝ) * rotGain m : ℝ) : ℂ) * Complex.I)
  have hv : ‖v‖ ≤ 4 := by
    simp only [v, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact he
  rw [partShift_apply, angleShift_of_sector (inSector_of_near hv),
    innerShare_of_le (by linarith [norm_slotTop_add_le (m := m) (e := v) (by linarith)]), mul_one,
    add_mul]
  congr 1
  simp only [v, mul_assoc, ← Complex.exp_add]
  push_cast
  simp

/-- The conjugate of the rotation by the lift. -/
def arcTwist : ℂ ≃ₜ ℂ :=
  (liftMove 1)⁻¹ * (partShift 1 * collarTurn 1) * liftMove 1

theorem liftMove_zero : liftMove 0 = 1 :=
  Homeomorph.ext fun w => by simp [liftMove_apply, unitClamp_of_nonpos]

/-- The centres along the rotation keep the condition. -/
theorem isBelowThree_arc (u : I) : IsBelowThree fun i =>
    slotTop i * Complex.exp ((-((u : ℝ) * rotGain i) : ℝ) * Complex.I) := by
  obtain ⟨u0, u1⟩ := u.2
  have hπ := Real.pi_gt_three
  obtain ⟨a0, a1⟩ := le_arctan_of_sq (show (0 : ℝ) ≤ 20 / 57 by norm_num)
  obtain ⟨b0, b1⟩ := le_arctan_of_sq (show (0 : ℝ) ≤ 7 / 60 by norm_num)
  norm_num at a0 a1 b0 b1
  set φ : Fin 4 → ℝ := fun i => slotAngle i + (u : ℝ) * rotGain i
  have hpt : ∀ i, slotTop i * Complex.exp ((-((u : ℝ) * rotGain i) : ℝ) * Complex.I) =
      ⟨√3649 * Real.sin (φ i), √3649 * Real.cos (φ i)⟩ := fun i => by
    rw [slotTop_eq, mul_assoc, mul_assoc, ← Complex.exp_add,
      show ((-slotAngle i : ℝ) : ℂ) * Complex.I +
        ((-((u : ℝ) * rotGain i) : ℝ) : ℂ) * Complex.I =
          ((-(φ i) : ℝ) : ℂ) * Complex.I by simp only [φ]; push_cast; ring]
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  have hs : 0 < √3649 := by positivity
  have gap : 0 < Real.arctan (20 / 57) - Real.arctan (7 / 60) := by linarith
  have lo : ∀ i : Fin 4, i ≠ 3 →
      slotAngle 0 ≤ φ i ∧ φ i ≤ slotAngle 3 ∧ (φ i ≤ slotAngle 0 → (u : ℝ) ≤ 0) ∧
        (slotAngle 3 ≤ φ i → 1 ≤ (u : ℝ)) := fun i hi => by
    fin_cases i <;> simp [φ, rotGain, slotAngle] at hi ⊢ <;>
      refine ⟨by nlinarith, by nlinarith,
        fun e => by nlinarith, fun e => by nlinarith⟩
  have ord : φ 0 < φ 1 ∧ φ 1 < φ 2 := by
    simp [φ, rotGain, slotAngle]
    constructor <;> nlinarith
  have e0 : slotAngle 0 = -Real.arctan (20 / 57) := rfl
  have e3 : slotAngle 3 = Real.arctan (20 / 57) := rfl
  have sin_lt : ∀ {x y : ℝ}, slotAngle 0 ≤ x → x < y → y ≤ slotAngle 3 →
      √3649 * Real.sin x < √3649 * Real.sin y := fun {x y} h1 h h2 =>
    mul_lt_mul_of_pos_left (Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith) (by linarith) h) hs
  refine ⟨?_, ?_, fun i hi hre => ?_⟩
  · simp only [hpt]
    exact sin_lt (lo 0 (by decide)).1 ord.1 (lo 1 (by decide)).2.1
  · simp only [hpt]
    exact sin_lt (lo 1 (by decide)).1 ord.2 (lo 2 (by decide)).2.1
  obtain ⟨i0, i1, iz, io⟩ := lo i hi
  simp only [hpt] at hre ⊢
  refine mul_lt_mul_of_pos_left ?_ hs
  have h3 : φ 3 = slotAngle 3 + (u : ℝ) * (slotAngle 0 + 2 * Real.pi - slotAngle 3) := by
    simp [φ, rotGain]
  have hge : slotAngle 3 ≤ φ 3 := by rw [h3]; nlinarith
  have hle : φ 3 ≤ slotAngle 0 + 2 * Real.pi := by rw [h3]; nlinarith
  have hpos : 0 < Real.cos (φ i) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  by_contra! hc
  have hsin : Real.sin (φ 3) = Real.sin (φ i) := mul_left_cancel₀ hs.ne' hre
  have hcos : Real.cos (φ 3) = Real.cos (φ i) := by
    refine (pow_left_inj₀ (hpos.le.trans hc) hpos.le two_ne_zero).1 ?_
    have := Real.sin_sq_add_cos_sq (φ 3)
    rw [hsin] at this
    linarith [Real.sin_sq_add_cos_sq (φ i)]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj hcos hsin)
  have k0 : (0 : ℝ) ≤ k := by
    by_contra! hk0
    have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (show k < 0 by exact_mod_cast hk0)
    nlinarith
  have k1 : (k : ℝ) ≤ 1 := by
    by_contra! hk1
    have : (2 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt (show 1 < k by exact_mod_cast hk1)
    nlinarith
  have hk' : k = 0 ∨ k = 1 := by
    have a : (0 : ℤ) ≤ k := by exact_mod_cast k0
    have b : k ≤ (1 : ℤ) := by exact_mod_cast k1
    omega
  rcases hk' with rfl | rfl <;> simp at hk
  · have hu : (u : ℝ) = 0 := by
      have : φ 3 = slotAngle 3 := le_antisymm (by linarith) hge
      rw [h3] at this
      rcases mul_eq_zero.1 (show (u : ℝ) * (slotAngle 0 + 2 * Real.pi - slotAngle 3) = 0 by
        linarith) with h | h
      exacts [h, absurd h (by linarith)]
    have : 1 ≤ (u : ℝ) := io (by linarith)
    linarith
  · have hu : (u : ℝ) = 1 := by
      have : φ 3 = slotAngle 0 + 2 * Real.pi := le_antisymm hle (by linarith)
      rw [h3] at this
      rcases mul_eq_zero.1 (show (1 - (u : ℝ)) * (slotAngle 0 + 2 * Real.pi - slotAngle 3) = 0 by
        linarith) with h | h
      exacts [by linarith, absurd h (by linarith)]
    have : (u : ℝ) ≤ 0 := iz (by linarith)
    linarith

/-- **The conjugated rotation is a motion below three.** -/
theorem exists_arcMotion : ∃ (c : I → Fin 4 → ℂ) (N : I → ℂ ≃ₜ ℂ),
    IsDiscMotion 20000 4 c N ∧ Continuous c ∧ (∀ t, IsBelowThree (c t)) ∧
      (∀ t i, ‖c t i‖ ≤ 2500) ∧
      (∀ i, c 0 i = slotCentre i ∧ c 1 i = slotCentre (i + 1)) ∧ N 1 = arcTwist := by
  have hsym : ∀ w : ℂ, 400 ≤ ‖w‖ → (liftMove 1).symm w = w := fun w hw =>
    (liftMove 1).symm_apply_eq.2 (liftMove_eq_self hw).symm
  let cA : I → Fin 4 → ℂ := fun u i =>
    slotCentre i + ((u : ℝ) : ℂ) * (slotTop i - slotCentre i)
  let cB : I → Fin 4 → ℂ := fun u i =>
    slotTop i * Complex.exp ((-((u : ℝ) * rotGain i) : ℝ) * Complex.I)
  let cC : I → Fin 4 → ℂ := fun u i =>
    slotCentre i + ((1 - (u : ℝ) : ℝ) : ℂ) * (slotTop i - slotCentre i)
  have hmem : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → unitClamp s = s := fun {s} h => by
    rw [unitClamp, min_eq_right h.2, max_eq_right h.1]
  have hA : IsDiscMotion 20000 4 cA fun u => liftMove (u : ℝ) := by
    refine ⟨continuous_liftMove.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd), liftMove_zero, fun u z hz => liftMove_eq_self (by linarith),
      fun u i w hw => ?_⟩
    simp only [cA, show ((0 : I) : ℝ) = 0 from rfl, Complex.ofReal_zero, zero_mul, add_zero]
    rw [liftMove_disc i _ hw, hmem u.2]
  have hB : IsDiscMotion 20000 4 cB fun u => partShift u * collarTurn u := by
    refine ⟨?_, ?_, fun u z hz => ?_, fun u i w hw => ?_⟩
    · exact exists_growingShift.choose_spec.1.comp
        (continuous_fst.prodMk exists_collarTurn.choose_spec.1)
    · show partShift 0 * collarTurn 0 = 1
      rw [show collarTurn 0 = 1 from exists_collarTurn.choose_spec.2.1, mul_one]
      exact Homeomorph.ext fun w => by simp [partShift_apply, angleShift]
    · rw [Homeomorph.mul_apply, show collarTurn u z = z from
        exists_collarTurn.choose_spec.2.2.2 u z fun m => ?_, partShift_apply]
      · have : innerShare ‖z‖ = 0 :=
          unitClamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
        simp [angleShift, this]
      · by_contra! h
        have := norm_slotTop_add_le (m := m) (e := z - slotTop m) h.le
        rw [add_sub_cancel] at this
        linarith
    · simp only [cB, show ((0 : I) : ℝ) = 0 from rfl, zero_mul, neg_zero, Complex.ofReal_zero,
        Complex.exp_zero, mul_one]
      exact partShift_collarTurn u i hw
  have hC : IsDiscMotion 20000 4 cC fun u => liftMove (1 - (u : ℝ)) * (liftMove 1)⁻¹ := by
    refine ⟨continuous_liftMove.comp (((continuous_const.sub continuous_subtype_val).comp
      continuous_fst).prodMk ((liftMove 1).symm.continuous.comp continuous_snd)), ?_,
      fun u z hz => ?_, fun u i w hw => ?_⟩
    · show liftMove (1 - ((0 : I) : ℝ)) * _ = 1
      rw [show (1 : ℝ) - ((0 : I) : ℝ) = 1 by simp, mul_inv_cancel]
    · rw [Homeomorph.mul_apply, show (liftMove 1)⁻¹ z = z from hsym z (by linarith),
        liftMove_eq_self (by linarith)]
    · have h1 : (liftMove 1)⁻¹ (slotTop i + w) = slotCentre i + w := by
        refine (liftMove 1).symm_apply_eq.2 ?_
        rw [liftMove_disc i 1 hw, unitClamp_of_one_le le_rfl]
        push_cast
        ring
      simp only [cC, show ((0 : I) : ℝ) = 0 from rfl, sub_zero, Complex.ofReal_one, one_mul,
        add_sub_cancel]
      rw [Homeomorph.mul_apply, h1, liftMove_disc i _ hw,
        hmem ⟨by linarith [u.2.2], by linarith [u.2.1]⟩]
  have hA1 : ∀ i, cA 1 i = cB 0 i := fun i => by simp [cA, cB]
  have hB1 : ∀ i, cB 1 i = cC 0 (i + 1) := fun i => by
    simp only [cB, cC, show ((1 : I) : ℝ) = 1 from rfl, show ((0 : I) : ℝ) = 0 from rfl, one_mul,
      sub_zero, Complex.ofReal_one, add_sub_cancel]
    exact slotTop_mul_gain i
  obtain ⟨c, N, hN, hc, h1, h0, hend, hst⟩ :=
    exists_threeStage hA hB hC (by norm_num) id (fun i => i + 1) hA1 hB1
  refine ⟨c, N, hN, hc, fun t => ?_, fun t i => ?_, fun i => ⟨?_, ?_⟩, ?_⟩
  · rcases hst t with ⟨a, h⟩ | ⟨a, h⟩ | ⟨a, h⟩
    all_goals rw [funext h]
    · have hre : ∀ i, (cA a i).re = (slotCentre i).re := fun i => by simp [cA, slotTop_re]
      refine ⟨?_, ?_, fun i hi e => absurd (slotCentre_injective
        (show (slotCentre 3).re = (slotCentre i).re by rw [← hre, ← hre]; exact e)) (Ne.symm hi)⟩
        <;> rw [hre, hre] <;> simp [slotCentre, strandPlace] <;> norm_num
    · exact isBelowThree_arc a
    · have hre : ∀ i, (cC a i).re = (slotCentre i).re := fun i => by simp [cC, slotTop_re]
      refine ⟨?_, ?_, fun i hi e => absurd (add_right_cancel (slotCentre_injective
        (show (slotCentre (3 + 1)).re = (slotCentre (i + 1)).re by
          rw [← hre, ← hre]; exact e))) (Ne.symm hi)⟩
        <;> simp only [id_eq, hre, show (0 : Fin 4) + 1 = 1 from rfl,
          show (1 : Fin 4) + 1 = 2 from rfl, show (2 : Fin 4) + 1 = 3 from rfl] <;>
        simp [slotCentre, strandPlace] <;> norm_num
  · have hs : ∀ j, ‖slotCentre j‖ ≤ 100 := fun j => (Complex.norm_le_abs_re_add_abs_im _).trans
      (by fin_cases j <;> norm_num [slotCentre, strandPlace])
    have ht : ∀ j, ‖slotTop j‖ ≤ 66 := fun j => by
      simpa using norm_slotTop_add_le (m := j) (e := 0) (by simp)
    have hmix : ∀ (s : ℝ) (j : Fin 4), s ∈ Icc (0 : ℝ) 1 →
        ‖slotCentre j + (s : ℂ) * (slotTop j - slotCentre j)‖ ≤ 2500 := fun s j hs' => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs'.1]
      have := norm_sub_le (slotTop j) (slotCentre j)
      nlinarith [hs j, ht j, hs'.2, norm_nonneg (slotTop j - slotCentre j)]
    rcases hst t with ⟨a, h⟩ | ⟨a, h⟩ | ⟨a, h⟩ <;> rw [h i]
    · exact hmix _ _ a.2
    · simp only [cB, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith [ht (id i)]
    · exact hmix _ _ ⟨by linarith [a.2.2], by linarith [a.2.1]⟩
  · rw [h0]; simp [cA]
  · rw [hend]; simp [cC]
  · rw [h1, arcTwist]
    simp only [show ((1 : I) : ℝ) = 1 from rfl, sub_self, liftMove_zero, one_mul, mul_assoc]

/-- **The isotopy.** -/
theorem exists_shiftIsotopy : ∃ T : ℂ ≃ₜ ℂ,
    (∀ w, shiftMove (bottomPoint w) = bottomPoint (T w)) ∧
    (∀ z, 20000 ≤ ‖z‖ → T z = z) ∧
    Homeomorph.IsotopicThrough (Homeomorph.fixing (heldSet slotCentre 20000 4))
      (T * arcTwist⁻¹) 1 := by
  obtain ⟨c, N, hN, hc, hb, hbd, hends, hT⟩ := exists_twistMotion
  obtain ⟨c', N', hN', hc', hb', hbd', hends', hM⟩ := exists_arcMotion
  obtain ⟨d, hd, hi⟩ := smallIsotopic_of_belowThree hN hN' (by norm_num) (by norm_num) hc hc' hb
    hb' hbd hbd' (perm := Equiv.addRight (1 : Fin 4)) (fun i => ⟨(hends i).1, (hends' i).1⟩)
    (fun i => ⟨(hends i).2, (hends' i).2⟩)
  rw [hM] at hi
  set e := min d 4
  have he : 0 < e := lt_min hd (by norm_num)
  have hT4 : N 1 ∈ translatingGroup slotCentre 20000 4 :=
    hN.mem_translatingGroup (p := slotCentre) (α := 1) (β := Equiv.addRight (1 : Fin 4))
      (fun i => (hends i).1) fun i => (hends i).2
  have hM4 : arcTwist ∈ translatingGroup slotCentre 20000 4 := hM ▸
    hN'.mem_translatingGroup (p := slotCentre) (α := 1) (β := Equiv.addRight (1 : Fin 4))
      (fun i => (hends' i).1) fun i => (hends' i).2
  have h1 : Homeomorph.IsotopicThrough (translatingGroup slotCentre 20000 e)
      (N 1 * arcTwist⁻¹) 1 := by
    have := (isotopicThrough_mono (translatingGroup_mono (min_le_left d 4)) hi).mul
      (Homeomorph.IsotopicThrough.refl (translatingGroup_mono (min_le_right d 4) (inv_mem hM4)))
    simpa only [mul_inv_cancel] using this
  refine ⟨N 1, hT, hN.outside 1, isotopicThrough_heldSet_of_le (s := 5) he (min_le_right _ _)
    (by norm_num) (fun i j hij => closedBall_disjoint_closedBall ?_) (fun i => ?_)
    (mem_fixing_heldSet_of_apply_eq (by norm_num) (mul_mem hT4 (inv_mem hM4))
      (apply_eq_of_isotopic_one he.le h1)) (one_mem _)
    (isotopicThrough_fixing_of_translating he.le h1)⟩
  · rw [dist_eq_norm]
    refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
    fin_cases i <;> fin_cases j <;> simp [slotCentre, strandPlace] at hij ⊢ <;> norm_num
  · intro z hz
    rw [mem_closedBall_iff_norm] at hz
    rw [mem_ball_zero_iff]
    have : ‖slotCentre i‖ ≤ 100 := (Complex.norm_le_abs_re_add_abs_im _).trans
      (by fin_cases i <;> norm_num [slotCentre, strandPlace])
    linarith [norm_le_norm_add_norm_sub' z (slotCentre i)]

end Canon.CraneYetter

end
