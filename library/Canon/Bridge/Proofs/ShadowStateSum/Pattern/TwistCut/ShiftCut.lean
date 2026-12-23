/-
The twist of a shift and the cut of the boundary of a cone into halves.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.Halves
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.Motions
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.FaceTurn

/-!
# The cut of a shift

Up to a map that keeps both halves of the boundary of the cone and carries the disc of each slot
onto that of the next, the twist of a shift is the end of an isotopy keeping the discs of the
slots.  Along it the circles of the slots do not turn in total, but that of the first makes one
turn: the strand that passed below the others has come to it.

## Main definitions

* `Canon.CraneYetter.coneHalf`: the halves, by side;
* `Canon.CraneYetter.TwistCut`: the data for a twist.

## Main results

* `Canon.CraneYetter.nonempty_shiftCut`: those of the shift.
-/

open Set Function unitInterval OnePoint Homeomorph
open BordismPresentation.GenusZero

noncomputable section

namespace Canon.CraneYetter

private abbrev Shell : Type := ↥(coneBoundaryModel false)

/-- The half of the boundary on a side. -/
def coneHalf (b : Bool) : Set (ℂ × ℝ) := cond b upperHalf lowerHalf

/-- A twist of the boundary, up to a map that respects the halves, as the end of an isotopy
keeping the discs of the slots, with the turns of their circles. -/
structure TwistCut (twist : ℂ × ℝ → ℂ × ℝ) (next : Fin 4 → Fin 4) (swap : Bool)
    (turn : Fin 4 → ℝ) where
  /-- The map respecting the halves. -/
  face : ℂ × ℝ → ℂ × ℝ
  /-- Its inverse. -/
  faceInv : ℂ × ℝ → ℂ × ℝ
  /-- The isotopy. -/
  isotopy : ℝ → ℂ × ℝ → ℂ × ℝ
  /-- Its inverses. -/
  isotopyInv : ℝ → ℂ × ℝ → ℂ × ℝ
  mapsTo_face : MapsTo face (coneBoundaryModel false) (coneBoundaryModel false)
  mapsTo_faceInv : MapsTo faceInv (coneBoundaryModel false) (coneBoundaryModel false)
  faceInv_face : LeftInvOn faceInv face (coneBoundaryModel false)
  face_faceInv : LeftInvOn face faceInv (coneBoundaryModel false)
  continuousOn_face : ContinuousOn face (coneBoundaryModel false)
  continuousOn_faceInv : ContinuousOn faceInv (coneBoundaryModel false)
  bijOn_half : ∀ b, BijOn face (coneHalf b) (coneHalf (xor b swap))
  face_slot : ∀ m e, ‖e‖ ≤ 1 → ∃ e' : ℂ,
    ‖e'‖ = ‖e‖ ∧ face (slotPoint m e, -1) = (slotPoint (next m) e', -1)
  mapsTo_isotopy : ∀ t, MapsTo (isotopy t) (coneBoundaryModel false) (coneBoundaryModel false)
  mapsTo_isotopyInv :
    ∀ t, MapsTo (isotopyInv t) (coneBoundaryModel false) (coneBoundaryModel false)
  isotopyInv_isotopy : ∀ t, LeftInvOn (isotopyInv t) (isotopy t) (coneBoundaryModel false)
  isotopy_isotopyInv : ∀ t, LeftInvOn (isotopy t) (isotopyInv t) (coneBoundaryModel false)
  continuousOn_isotopy : ContinuousOn (fun p : ℝ × ℂ × ℝ => isotopy p.1 p.2)
    (univ ×ˢ coneBoundaryModel false)
  continuousOn_isotopyInv : ContinuousOn (fun p : ℝ × ℂ × ℝ => isotopyInv p.1 p.2)
    (univ ×ˢ coneBoundaryModel false)
  isotopy_zero : ∀ x ∈ coneBoundaryModel false, isotopy 0 x = x
  isotopy_one : ∀ x ∈ coneBoundaryModel false, isotopy 1 x = twist (faceInv x)
  keepsSlot : ∀ t m, KeepsSlot (isotopy t) m ∧ KeepsSlot (isotopyInv t) m
  /-- The angle of a point of each circle along the isotopy. -/
  angle : Fin 4 → ℝ → ℝ
  continuous_angle : ∀ m, Continuous (angle m)
  angle_zero : ∀ m, angle m 0 = 0
  angle_one : ∀ m, angle m 1 = turn m
  isotopy_angle : ∀ m, ∀ t ∈ Icc (0 : ℝ) 1,
    isotopy t (slotPoint m 1, -1) = (slotPoint m (Complex.exp (angle m t * Complex.I)), -1)

theorem planeShell_slot (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 1) :
    (planeShell (slotCentre m + 4 * e) : ℂ × ℝ) = (slotPoint m e, -1) := by
  have hw : slotCentre m + 4 * e = 75 * slotPoint m e := by
    apply Complex.ext <;> simp [slotCentre, slotPoint, tubeRadius] <;> ring
  rw [planeShell_val, hw, planeCone_of_le (by
    rw [norm_mul, show ‖(75 : ℂ)‖ = 75 by simp]; linarith [(slotPoint_mem m he).1])]
  rw [mul_div_cancel_left₀ _ (by norm_num : (75 : ℂ) ≠ 0)]

/-- Maps translating the discs in the plane carry them on the boundary. -/
theorem carriesDiscs_planeLift {g : ℂ ≃ₜ ℂ} {a b : Fin 4 → ℂ}
    (h : ∀ m e, ‖e‖ ≤ 4 → g (a m + e) = b m + e) : CarriesDiscs (planeLift g) a b := fun m e he =>
  ⟨⟨e, rfl, by rw [planeLift_planeShell, h m e he]⟩,
    e, rfl, by rw [planeLift_planeShell, h m e he]⟩

theorem carriesDiscs_rotation {g : ℂ ≃ₜ ℂ} {a b : Fin 4 → ℂ} {u : Fin 4 → ℂ}
    (hu : ∀ m, ‖u m‖ = 1) (h : ∀ m e, ‖e‖ ≤ 4 → g (a m + e) = b m + e * u m) :
    CarriesDiscs (planeLift g) a b := fun m e he => by
  have hn : u m ≠ 0 := fun h0 => by simpa [h0] using hu m
  have hd : ‖e / u m‖ = ‖e‖ := by rw [norm_div, hu m, div_one]
  refine ⟨⟨e * u m, by rw [norm_mul, hu m, mul_one], ?_⟩, e / u m, hd, ?_⟩
  · rw [planeLift_planeShell, h m e he]
  · rw [planeLift_planeShell, h m _ (hd.trans_le he), div_mul_cancel₀ _ hn]

/-- The direction of a point sheared. -/
def shearDir (c : ℝ) (e : ℂ) : ℂ := ⟨e.re, e.im + c * e.re⟩

theorem unitClamp_of_mem {s : ℝ} (h : s ∈ Icc (0 : ℝ) 1) : unitClamp s = s := by
  rw [unitClamp, min_eq_right h.2, max_eq_right h.1]

theorem flipMove_disc (s : ℝ) (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 4) :
    flipMove s (planeShell (slotTop m + e)) = planeShell (slotTop m + e) := by
  refine Subtype.ext ?_
  show sideMove (flipPlane s) (planeShell (slotTop m + e) : ℂ × ℝ) = _
  set w := slotTop m + e
  have him : 53 ≤ w.im := by
    have := abs_le.1 ((Complex.abs_im_le_norm e).trans he)
    simp only [w, Complex.add_im]
    linarith [slotTop_im_pos m, this.1]
  have hn := norm_slotTop_add_le (m := m) (e := e) (by linarith)
  have hlow : 53 ≤ ‖w‖ := (him.trans (le_abs_self _)).trans (Complex.abs_im_le_norm w)
  have hv : flipPlane s (coneView w) = coneView w := by
    refine flipPlane_eq_self s (.inr ?_)
    rw [coneView_eq (by linarith), Complex.smul_im, smul_eq_mul, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    nlinarith
  rw [sideMove]
  split_ifs with h
  · rfl
  · rw [planeShell_val] at h ⊢
    rw [show flipPlane s (planeCone w).1 = (planeCone w).1 from hv]
    obtain ⟨e', -⟩ := shell_side (planeCone_mem w) h
    exact Prod.ext rfl (by simp only; rw [e']; ring)

/-- Above the lift the motion turns the circles as the shear does. -/
theorem cutMove_disc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 4) :
    cutMove s (planeShell (slotTop m + e)) = planeShell (slotTop m +
      (‖e‖ / ‖shearDir (s * topSlope m) e‖) • shearDir (s * topSlope m) e) := by
  rw [cutMove, Homeomorph.mul_apply, planeLift_planeShell, cornerMove, Homeomorph.mul_apply,
    squash_shearMove m s he, unitClamp_of_mem hs]
  refine flipMove_disc s m ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_norm, abs_norm]
  rcases (norm_nonneg (shearDir (s * topSlope m) e)).eq_or_lt with h | h <;>
    simp only [shearDir] at h ⊢
  · rw [← h, mul_zero]; norm_num
  · rwa [div_mul_cancel₀ _ h.ne']

theorem carriesDiscs_cutMove {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    CarriesDiscs (cutMove s) slotTop slotTop := fun m e he => by
  have hne : ∀ (c : ℝ) {v : ℂ}, v ≠ 0 → shearDir c v ≠ 0 := fun c v hv h0 => by
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h0
    simp [shearDir] at h1 h2
    exact hv (Complex.ext h1 (by simpa [h1] using h2))
  set c := s * topSlope m
  have hnorm : ∀ v : ℂ, ‖(‖v‖ / ‖shearDir c v‖) • shearDir c v‖ = ‖v‖ := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hne c hv))]
  refine ⟨⟨_, hnorm e, cutMove_disc hs m he⟩, ?_⟩
  refine ⟨(‖e‖ / ‖shearDir (-c) e‖) • shearDir (-c) e, ?_, ?_⟩
  · rcases eq_or_ne e 0 with rfl | he0
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hne (-c) he0))]
  rcases eq_or_ne e 0 with rfl | he0
  · simpa using cutMove_disc hs m (e := 0) (by norm_num)
  have hp := norm_pos_iff.2 (hne (-c) he0)
  have hp0 := norm_pos_iff.2 he0
  set l := ‖e‖ / ‖shearDir (-c) e‖
  have hl : 0 < l := div_pos hp0 hp
  have hn : ‖l • shearDir (-c) e‖ = ‖e‖ := by
    rw [norm_smul, Real.norm_of_nonneg hl.le, div_mul_cancel₀ _ hp.ne']
  rw [cutMove_disc hs m (hn.trans_le he), hn,
    show shearDir c (l • shearDir (-c) e) = l • e by
      apply Complex.ext <;> simp [shearDir]; ring,
    norm_smul, Real.norm_of_nonneg hl.le, smul_smul]
  congr 2
  convert one_smul ℝ e using 2
  field_simp

theorem exists_fadeShift : ∃ R : I → ℂ ≃ₜ ℂ, (Continuous fun q : I × ℂ => R q.1 q.2) ∧
    ∀ u w, R u w = angleShift rotAmount (fun r => (1 - (u : ℝ)) + (u : ℝ) * innerShare r) w :=
  exists_partShift _ (by have := continuous_innerShare; fun_prop) fun u r => by
    obtain ⟨u0, u1⟩ := u.2
    obtain ⟨h0, h1⟩ := unitClamp_mem ((100 - r) / 20)
    constructor <;> simp only [innerShare] <;> nlinarith

/-- The rotation, fading away far from the origin. -/
def fadeShift : I → ℂ ≃ₜ ℂ := exists_fadeShift.choose

/-- The rotation after the growing turns in the collars. -/
def fadeTurn (u : I) : ℂ ≃ₜ ℂ := fadeShift u * collarTurn u

theorem fadeTurn_disc (u : I) (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 4) :
    fadeTurn u (slotTop m + e) = slotTop (m + 1) +
      e * Complex.exp ((((u : ℝ) - 1) * rotGain m : ℝ) * Complex.I) := by
  rw [fadeTurn, Homeomorph.mul_apply,
    show collarTurn u (slotTop m + e) = _ from exists_collarTurn.choose_spec.2.2.1 u m e he]
  set v := e * Complex.exp ((((u : ℝ) * rotGain m : ℝ) : ℂ) * Complex.I)
  have hv : ‖v‖ ≤ 4 := by
    simp only [v, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact he
  rw [show fadeShift u _ = _ from exists_fadeShift.choose_spec.2 u _,
    angleShift_of_sector (inSector_of_near hv),
    innerShare_of_le (by linarith [norm_slotTop_add_le (m := m) (e := v) (by linarith)]),
    mul_one, sub_add_cancel, one_mul, add_mul, slotTop_mul_gain]
  congr 1
  simp only [v, mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

theorem fullShiftMove_disc (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 4) :
    fullShiftMove (slotTop m + e) =
      slotTop (m + 1) + e * Complex.exp ((-rotGain m : ℝ) * Complex.I) := by
  rw [fullShiftMove_apply, fullShift_of_sector (inSector_of_near he), add_mul, slotTop_mul_gain]

theorem norm_le_fadeTurn (u : I) (w : ℂ) : ‖w‖ ≤ ‖fadeTurn u w‖ + 20 := by
  rw [fadeTurn, Homeomorph.mul_apply,
    show fadeShift u _ = _ from exists_fadeShift.choose_spec.2 u _,
    norm_angleShift]
  by_cases h : ∀ m, 5 ≤ ‖w - slotTop m‖
  · rw [show collarTurn u w = w from exists_collarTurn.choose_spec.2.2.2 u w h]
    linarith
  · simp only [not_forall, not_le] at h
    obtain ⟨m, hm⟩ := h
    by_contra! hlt
    have hfix : collarTurn u (collarTurn u w) = collarTurn u w := by
      refine exists_collarTurn.choose_spec.2.2.2 u _ fun j => ?_
      by_contra! hj
      have h1 := norm_slotTop_add_le (m := m) (e := w - slotTop m) hm.le
      rw [add_sub_cancel] at h1
      have : 57 ≤ ‖slotTop j‖ :=
        ((slotTop_im_pos j).trans (le_abs_self _)).trans (Complex.abs_im_le_norm _)
      linarith [norm_le_norm_add_norm_sub' (slotTop j) (collarTurn u w),
        norm_sub_rev (slotTop j) (collarTurn u w)]
    rw [(collarTurn u).injective hfix] at hlt
    linarith

/-- The isotopy before the shift is compared with the rotation. -/
def arcCore (u : I) : Shell ≃ₜ Shell :=
  (planeLift (liftMove 1))⁻¹ * planeLift (fadeTurn u) * (cutMove (u : ℝ))⁻¹ *
    (planeLift fullShiftMove)⁻¹ * cutMove (u : ℝ) * planeLift (liftMove 1)

theorem continuous_arcCore : Continuous fun q : I × Shell => arcCore q.1 q.2 := by
  have hp : Continuous fun q : I × Shell => ((q.1 : ℝ), q.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hc : Continuous fun q : I × Shell => cutMove (q.1 : ℝ) q.2 := by
    simpa only [comp_def] using continuous_cutMove.comp hp
  have hk : ∀ G : Shell ≃ₜ Shell, Continuous fun q : I × Shell => G q.2 := fun G =>
    G.continuous.comp continuous_snd
  have hft : Continuous fun q : I × ℂ => fadeTurn q.1 q.2 :=
    continuous_family_mul (F := fadeShift) (G := collarTurn) exists_fadeShift.choose_spec.1
      exists_collarTurn.choose_spec.1
  have hf : Continuous fun q : I × Shell => planeLift (fadeTurn q.1) q.2 :=
    continuous_planeLift (g := fadeTurn) hft norm_le_fadeTurn
  have s1 := continuous_family_mul (F := fun _ : I => (planeLift (liftMove 1))⁻¹)
    (G := fun u => planeLift (fadeTurn u)) (hk _) hf
  have s2 := continuous_family_mul (F := fun u => (planeLift (liftMove 1))⁻¹ *
    planeLift (fadeTurn u))
    (G := fun u : I => (cutMove (u : ℝ))⁻¹) s1
    (continuous_family_inv (F := fun u : I => cutMove (u : ℝ)) hc)
  have s3 := continuous_family_mul (F := fun u : I => (planeLift (liftMove 1))⁻¹ *
    planeLift (fadeTurn u) * (cutMove (u : ℝ))⁻¹)
    (G := fun _ : I => (planeLift fullShiftMove)⁻¹) s2 (hk _)
  have s4 := continuous_family_mul (F := fun u : I => (planeLift (liftMove 1))⁻¹ *
    planeLift (fadeTurn u) * (cutMove (u : ℝ))⁻¹ * (planeLift fullShiftMove)⁻¹)
    (G := fun u : I => cutMove (u : ℝ)) s3 hc
  have s5 := continuous_family_mul (F := fun u : I => (planeLift (liftMove 1))⁻¹ *
    planeLift (fadeTurn u) * (cutMove (u : ℝ))⁻¹ * (planeLift fullShiftMove)⁻¹ * cutMove (u : ℝ))
    (G := fun _ : I => planeLift (liftMove 1)) s4 (hk _)
  exact s5

theorem cutMove_zero : cutMove 0 = 1 := by
  have hc : cornerMove 0 = 1 := Homeomorph.ext fun w => by
    have h0 : shearMove 0 w = w := by simp [shearMove_apply, unitClamp_of_nonpos]
    rw [cornerMove, Homeomorph.mul_apply, h0, Homeomorph.one_apply]
    by_cases h : ∀ m, 5 ≤ ‖w - slotTop m‖
    · exact squashMove_far 0 h
    · simp only [not_forall, not_le] at h
      obtain ⟨m, hm⟩ := h
      rw [squashMove_near 0 m hm.le, unitClamp_of_nonpos le_rfl, zero_mul, squashAt, squeezeMap]
      have hr : squashRadius 0 (w - slotTop m) = 4 := by
        rw [squashRadius]
        split_ifs with h'
        · rfl
        · have : shearNorm 0 (w - slotTop m) = ‖w - slotTop m‖ := by
            rw [shearNorm, Complex.norm_def, Complex.normSq_apply]; congr 1; ring
          rw [this, mul_div_assoc, div_self (norm_ne_zero_iff.2 h'), mul_one]
      rw [hr, squeezeFactor, div_self (by norm_num : (5 : ℝ) - 4 ≠ 0), one_mul, add_sub_cancel,
        div_self (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 4)).ne', one_smul, add_sub_cancel]
  rw [cutMove, hc, planeLift_one, mul_one]
  refine Homeomorph.ext fun x => Subtype.ext ?_
  show sideMove (flipPlane 0) (x : ℂ × ℝ) = x
  rw [sideMove]
  split_ifs with h
  · rfl
  · have h0 : flipPlane 0 (x : ℂ × ℝ).1 = (x : ℂ × ℝ).1 := by
      simp [flipPlane_apply, unitClamp_of_nonpos]
    obtain ⟨e', -⟩ := shell_side x.2 h
    rw [h0]
    exact Prod.ext rfl (by rw [e']; ring)

theorem arcCore_ends : arcCore 0 = 1 ∧ arcCore 1 = planeLift arcTwist * halfShift⁻¹ := by
  constructor
  · have h0 : fadeTurn 0 = fullShiftMove := Homeomorph.ext fun w => by
      rw [fadeTurn, show collarTurn 0 = 1 from exists_collarTurn.choose_spec.2.1, mul_one,
        show fadeShift 0 w = _ from exists_fadeShift.choose_spec.2 0 w, fullShiftMove_apply]
      simp [fullShift]
    rw [arcCore, show ((0 : I) : ℝ) = 0 from rfl, cutMove_zero, h0, inv_one, mul_one, mul_one,
      mul_assoc (planeLift (liftMove 1))⁻¹, mul_inv_cancel, mul_one, inv_mul_cancel]
  · have h1 : fadeTurn 1 = partShift 1 * collarTurn 1 := by
      rw [fadeTurn]
      congr 1
      refine Homeomorph.ext fun w => ?_
      rw [show fadeShift 1 w = _ from exists_fadeShift.choose_spec.2 1 w, partShift_apply]
      simp
    simp only [arcCore, show ((1 : I) : ℝ) = 1 from rfl, h1, arcTwist, halfShift, planeLift_mul,
      planeLift_inv]
    group

theorem carriesDiscs_liftMove : CarriesDiscs (planeLift (liftMove 1)) slotCentre slotTop :=
  carriesDiscs_planeLift fun m e he => by
    rw [liftMove_disc m 1 he, unitClamp_of_one_le le_rfl]
    push_cast
    ring

theorem carriesDiscs_fullShift :
    CarriesDiscs (planeLift fullShiftMove) slotTop (slotTop ∘ (· + 1)) :=
  carriesDiscs_rotation (u := fun m => Complex.exp ((-rotGain m : ℝ) * Complex.I))
    (fun _ => Complex.norm_exp_ofReal_mul_I _) fun m _ he => fullShiftMove_disc m he

theorem carriesDiscs_arcCore (u : I) : CarriesDiscs (arcCore u) slotCentre slotCentre := by
  have hf : CarriesDiscs (planeLift (fadeTurn u)) slotTop (slotTop ∘ (· + 1)) :=
    carriesDiscs_rotation
      (u := fun m => Complex.exp ((((u : ℝ) - 1) * rotGain m : ℝ) * Complex.I))
      (fun _ => Complex.norm_exp_ofReal_mul_I _) fun m _ he => fadeTurn_disc u m he
  have e : (slotTop ∘ (· + 1)) ∘ (· - (1 : Fin 4)) = slotTop := funext fun m => by simp
  have hk := carriesDiscs_cutMove u.2
  have hr := carriesDiscs_fullShift.inv.reindex (· - 1)
  have hf' := hf.reindex (· - 1)
  rw [e] at hr hf'
  exact ((((carriesDiscs_liftMove.inv.mul hf').mul (hk.inv.reindex (· - 1))).mul hr).mul hk).mul
    carriesDiscs_liftMove

theorem carriesDiscs_halfShift : CarriesDiscs halfShift slotCentre (slotCentre ∘ (· + 1)) := by
  have hk := carriesDiscs_cutMove (s := 1) (by simp)
  exact ((((carriesDiscs_liftMove.inv.reindex (· + 1)).mul (hk.inv.reindex (· + 1))).mul
    carriesDiscs_fullShift).mul hk).mul carriesDiscs_liftMove

/-- The lifted angle of the point `1` of the circle after the slot `k`. -/
def arcAngle (k : Fin 4) (s : ℝ) : ℝ :=
  (s - 1) * rotGain k + (Real.arctan (s * topSlope (k + 1)) + rotGain k) +
    Real.arctan (-(s * topSlope k) * Real.cos (Real.arctan (s * topSlope (k + 1)) + rotGain k) ^ 2 /
      (1 - s * topSlope k * Real.sin (Real.arctan (s * topSlope (k + 1)) + rotGain k) *
        Real.cos (Real.arctan (s * topSlope (k + 1)) + rotGain k)))

theorem shear_denom_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (k : Fin 4) (a : ℝ) :
    0 < 1 - s * topSlope k * Real.sin a * Real.cos a := by
  have hc := abs_slope_le k s
  rw [unitClamp_of_mem hs] at hc
  have h1 : |Real.sin a * Real.cos a| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (Real.abs_sin_le_one a) (abs_nonneg _) (Real.abs_cos_le_one a)
  have h2 : |s * topSlope k * Real.sin a * Real.cos a| ≤ 5 / 13 := by
    rw [mul_assoc, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans hc
  linarith [le_abs_self (s * topSlope k * Real.sin a * Real.cos a)]

theorem shearDir_circle (c θ : ℝ) :
    shearDir c (4 * Complex.exp (θ * Complex.I)) =
      ⟨4 * Real.cos θ, 4 * (Real.sin θ + c * Real.cos θ)⟩ := by
  apply Complex.ext <;> simp [shearDir, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

theorem polar_eq (r φ : ℝ) :
    (r : ℂ) * Complex.exp (φ * Complex.I) = ⟨r * Real.cos φ, r * Real.sin φ⟩ := by
  apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem cutMove_circle {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (m : Fin 4) {θ φ r : ℝ} (hr : 0 < r)
    (h : shearDir (s * topSlope m) (4 * Complex.exp (θ * Complex.I)) =
      r * Complex.exp (φ * Complex.I)) :
    cutMove s (planeShell (slotTop m + 4 * Complex.exp (θ * Complex.I))) =
      planeShell (slotTop m + 4 * Complex.exp (φ * Complex.I)) := by
  have h4 : ‖4 * Complex.exp ((θ : ℂ) * Complex.I)‖ = 4 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; simp
  rw [cutMove_disc hs m h4.le, h, h4, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.real_smul]
  congr 2
  push_cast
  field_simp [Complex.ofReal_ne_zero.2 hr.ne']

theorem shearDir_turned {c α : ℝ} (hX : 1 - c * Real.sin α * Real.cos α ≠ 0) :
    shearDir c (4 * Complex.exp ((α + Real.arctan (-c * Real.cos α ^ 2 /
        (1 - c * Real.sin α * Real.cos α)) : ℝ) * Complex.I)) =
      ((4 / ((1 - c * Real.sin α * Real.cos α) * √(1 + (-c * Real.cos α ^ 2 /
        (1 - c * Real.sin α * Real.cos α)) ^ 2)) : ℝ) : ℂ) * Complex.exp (α * Complex.I) := by
  set q := -c * Real.cos α ^ 2 / (1 - c * Real.sin α * Real.cos α) with hq
  have hN : 0 < √(1 + q ^ 2) := by positivity
  rw [shearDir_circle, polar_eq, Complex.mk.injEq, Real.cos_add, Real.sin_add, Real.cos_arctan,
    Real.sin_arctan]
  have hqX : q * (1 - c * Real.sin α * Real.cos α) = -c * Real.cos α ^ 2 := div_mul_cancel₀ _ hX
  clear_value q
  generalize hXe : 1 - c * Real.sin α * Real.cos α = X at hX hqX ⊢
  constructor <;> field_simp
  · linear_combination (-Real.sin α) * hqX - Real.cos α * hXe
  · linear_combination (Real.cos α + c * -Real.sin α) * hqX -
      (c * Real.cos α) * Real.sin_sq_add_cos_sq α - (Real.sin α + c * Real.cos α) * hXe

theorem arcCore_angle (k : Fin 4) (u : I) :
    arcCore u (planeShell (slotCentre (k + 1) + 4)) =
      planeShell (slotCentre (k + 1) + 4 * Complex.exp (arcAngle k u * Complex.I)) := by
  set s : ℝ := (u : ℝ)
  have hs : s ∈ Icc (0 : ℝ) 1 := u.2
  set a := Real.arctan (s * topSlope (k + 1))
  set α := a + rotGain k with hα
  set c := s * topSlope k
  set Y := -c * Real.cos α ^ 2
  set X := 1 - c * Real.sin α * Real.cos α
  have hX : 0 < X := shear_denom_pos hs k α
  set b := Real.arctan (Y / X)
  have hn4 : ∀ θ : ℝ, ‖4 * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 4 := fun θ => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; simp
  -- the lift, then the motion above it
  have hlift : ∀ (m : Fin 4) (e : ℂ), ‖e‖ ≤ 4 →
      planeLift (liftMove 1) (planeShell (slotCentre m + e)) = planeShell (slotTop m + e) :=
    fun m e he => by
    rw [planeLift_planeShell, liftMove_disc m 1 he, unitClamp_of_one_le le_rfl]
    congr 1
    push_cast
    ring
  have h1 : planeLift (liftMove 1) (planeShell (slotCentre (k + 1) + 4)) =
      planeShell (slotTop (k + 1) + 4 * Complex.exp ((0 : ℝ) * Complex.I)) := by
    rw [hlift _ _ (by simp)]
    simp
  have h2 : cutMove s (planeShell (slotTop (k + 1) + 4 * Complex.exp ((0 : ℝ) * Complex.I))) =
      planeShell (slotTop (k + 1) + 4 * Complex.exp (a * Complex.I)) := by
    refine cutMove_circle hs _ (r := 4 * √(1 + (s * topSlope (k + 1)) ^ 2)) (by positivity) ?_
    rw [shearDir_circle, polar_eq, Complex.mk.injEq]
    have h0 : 0 < √(1 + (s * topSlope (k + 1)) ^ 2) := by positivity
    simp only [a, Real.cos_arctan, Real.sin_arctan, Real.cos_zero, Real.sin_zero]
    constructor <;> field_simp; ring
  have h3 : (planeLift fullShiftMove)⁻¹
      (planeShell (slotTop (k + 1) + 4 * Complex.exp (a * Complex.I))) =
        planeShell (slotTop k + 4 * Complex.exp (α * Complex.I)) := by
    refine (planeLift fullShiftMove).symm_apply_eq.2 ?_
    rw [planeLift_planeShell, fullShiftMove_disc k (hn4 α), mul_assoc, ← Complex.exp_add, hα]
    congr 3
    push_cast
    ring_nf
  have h4 : (cutMove s)⁻¹ (planeShell (slotTop k + 4 * Complex.exp (α * Complex.I))) =
      planeShell (slotTop k + 4 * Complex.exp ((α + b : ℝ) * Complex.I)) := by
    refine (cutMove s).symm_apply_eq.2 (Eq.symm ?_)
    have hN : 0 < √(1 + (Y / X) ^ 2) := by positivity
    exact cutMove_circle hs k (by positivity) (shearDir_turned hX.ne')
  have hang : arcAngle k s = (s - 1) * rotGain k + (α + b) := by
    simp only [arcAngle, α, a, b, Y, X, c]
    ring
  have h5 : (planeLift (liftMove 1))⁻¹ (planeLift (fadeTurn u)
      (planeShell (slotTop k + 4 * Complex.exp ((α + b : ℝ) * Complex.I)))) =
        planeShell (slotCentre (k + 1) + 4 * Complex.exp (arcAngle k s * Complex.I)) := by
    refine (planeLift (liftMove 1)).symm_apply_eq.2 ?_
    rw [hlift _ _ (hn4 _), planeLift_planeShell, fadeTurn_disc u k (hn4 _), mul_assoc,
      ← Complex.exp_add, hang]
    congr 4
    simp only [s]
    push_cast
    ring
  simp only [arcCore, Homeomorph.mul_apply]
  rw [h1, h2, h3, h4, h5]

theorem continuous_arcAngle (k : Fin 4) : ContinuousOn (arcAngle k) (Icc 0 1) := by
  unfold arcAngle
  refine ContinuousOn.add (by fun_prop) (Real.continuous_arctan.comp_continuousOn
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => (shear_denom_pos hs k _).ne'))

theorem arcAngle_ends (k : Fin 4) :
    arcAngle k 0 = 0 ∧ arcAngle k 1 = if k = 3 then 2 * Real.pi else 0 := by
  refine ⟨by simp [arcAngle], ?_⟩
  have hπ := Real.pi_pos
  have hslope : ∀ j : Fin 4, Real.arctan (topSlope j) = -slotAngle j := fun j => by
    have e : topSlope j = -((slotTop j).re / (slotTop j).im) := rfl
    rw [e, Real.arctan_neg]
    congr 1
    fin_cases j <;> simp [slotTop, slotAngle, neg_div, Real.arctan_neg]
  -- the turned direction is the next slope
  set θ := Real.arctan (topSlope k)
  set N : ℝ := if k = 3 then 2 * Real.pi else 0
  have hsum : Real.arctan (topSlope (k + 1)) + rotGain k = θ + N := by
    simp only [θ, hslope, rotGain, N]
    split_ifs with h
    · subst h
      rw [show (3 : Fin 4) + 1 = 0 from rfl]; ring
    · ring
  have hcs : Real.cos (θ + N) = Real.cos θ ∧ Real.sin (θ + N) = Real.sin θ := by
    simp only [N]
    split_ifs
    · exact ⟨Real.cos_add_two_pi θ, Real.sin_add_two_pi θ⟩
    · simp
  simp only [arcAngle, one_mul, sub_self, zero_mul, zero_add]
  rw [hsum, hcs.1, hcs.2]
  have hc : 0 < Real.cos θ := Real.cos_arctan_pos _
  have ht : topSlope k = Real.tan θ := (Real.tan_arctan _).symm
  have hsc := Real.sin_sq_add_cos_sq θ
  rw [show -topSlope k * Real.cos θ ^ 2 / (1 - topSlope k * Real.sin θ * Real.cos θ) =
      -topSlope k by
    rw [ht, Real.tan_eq_sin_div_cos]
    have h1 : 1 - Real.sin θ / Real.cos θ * Real.sin θ * Real.cos θ = Real.cos θ ^ 2 := by
      field_simp
      linarith
    rw [h1]
    field_simp, Real.arctan_neg]
  show θ + N + -θ = N
  ring

theorem exists_shiftMap :
    ∃ T : Shell ≃ₜ Shell, ∀ x : Shell, (T x : ℂ × ℝ) = shiftTwist x := by
  have := compactSpace_shell
  have hb := bijOn_shiftTwist
  let f : Shell → Shell := fun x => ⟨shiftTwist x, hb.mapsTo x.2⟩
  have hf : Bijective f := ⟨fun x y e => Subtype.ext (hb.injOn x.2 y.2 (congrArg Subtype.val e)),
    fun y => (hb.surjOn y.2).elim fun x hx => ⟨⟨x, hx.1⟩, Subtype.ext hx.2⟩⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((continuous_shiftTwist.comp continuous_subtype_val).subtype_mk _), fun _ => rfl⟩

/-- On the bottom the twist is the plane map of the shift. -/
theorem shiftTwist_bottom {T : ℂ ≃ₜ ℂ}
    (hT : ∀ w, shiftMove (bottomPoint w) = bottomPoint (T w)) (z : ℂ) :
    shiftTwist (z, -1) = (T (75 * z) / 75, -1) := by
  refine fingerPoint_injective 1 ?_
  simp only [shiftTwist, comp_apply, fingerPoint_pairTwist]
  rw [fingerPoint_bottom, fingerPoint_bottom, mul_div_cancel₀ _ (by norm_num : (75 : ℂ) ≠ 0)]
  exact hT _

theorem carriesDiscs_of_fixes {F : Shell ≃ₜ Shell}
    (h : ∀ m e, ‖e‖ ≤ 4 → F (planeShell (slotCentre m + e)) = planeShell (slotCentre m + e)) :
    CarriesDiscs F slotCentre slotCentre := fun m e he =>
  ⟨⟨e, rfl, h m e he⟩, e, rfl, h m e he⟩

theorem slot_bottom (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 4) :
    (planeShell (slotCentre m + e) : ℂ × ℝ).2 = -1 := by
  have h := planeShell_slot m (e := e / 4) (by
    rw [norm_div, show ‖(4 : ℂ)‖ = 4 by simp, div_le_iff₀ (by norm_num)]; linarith)
  rw [mul_div_cancel₀ _ (by norm_num : (4 : ℂ) ≠ 0)] at h
  rw [h]

/-- The discs of the slots on the boundary, as the face maps see them. -/
theorem CarriesDiscs.slot {F : Shell ≃ₜ Shell} {k : Fin 4 → Fin 4}
    (h : CarriesDiscs F slotCentre (slotCentre ∘ k)) (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 1) :
    ∃ e' : ℂ, ‖e'‖ = ‖e‖ ∧ shellExtend F (slotPoint m e, -1) = (slotPoint (k m) e', -1) := by
  obtain ⟨⟨e', hn, hF⟩, -⟩ := h m (4 * e) (by rw [norm_mul]; simp; linarith)
  have hn' : ‖e' / 4‖ = ‖e‖ := by rw [norm_div, hn, norm_mul]; simp
  refine ⟨e' / 4, hn', ?_⟩
  rw [← planeShell_slot m he, ← planeShell_slot (k m) (e := e' / 4) (by linarith),
    shellExtend_of_mem _ (planeShell _).2, mul_div_cancel₀ _ (by norm_num : (4 : ℂ) ≠ 0)]
  exact congrArg Subtype.val hF

theorem exists_shiftFamily : ∃ (f : Shell ≃ₜ Shell) (H : I → Shell ≃ₜ Shell),
    BijOn (shellExtend f) upperHalf upperHalf ∧ BijOn (shellExtend f) lowerHalf lowerHalf ∧
    CarriesDiscs f slotCentre (slotCentre ∘ (· + 1)) ∧
    (Continuous fun q : I × Shell => H q.1 q.2) ∧ H 0 = 1 ∧
    (∀ x : Shell, (H 1 x : ℂ × ℝ) = shiftTwist (f⁻¹ x : ℂ × ℝ)) ∧
    (∀ u, CarriesDiscs (H u) slotCentre slotCentre) ∧
    ∀ k u, H u (planeShell (slotCentre (k + 1) + 4)) =
      planeShell (slotCentre (k + 1) + 4 * Complex.exp (arcAngle k u * Complex.I)) := by
  obtain ⟨T, hT, hTout, hiso⟩ := exists_shiftIsotopy
  obtain ⟨S, hS⟩ := exists_shiftMap
  have hbot : ∀ x : Shell, (x : ℂ × ℝ).2 = -1 → (S * (planeLift T)⁻¹) x = x := by
    intro x hx
    obtain ⟨y, hy⟩ := S.surjective x
    have hy2 : (y : ℂ × ℝ).2 = -1 := by
      by_contra h
      have : (x : ℂ × ℝ) = y := by rw [← hy, hS, shiftTwist_of_ne y.2 h]
      exact h (this ▸ hx)
    have hn : ‖(y : ℂ × ℝ).1‖ ≤ 1 / 2 := by
      have h := y.2
      simp only [coneBoundaryModel, sideSign, cond_false, mem_ofPred_eq, hy2] at h
      linarith [h.1]
    have hu : y = planeShell (75 * (y : ℂ × ℝ).1) := by
      refine Subtype.ext ?_
      rw [planeShell_val, planeCone_of_le (by rw [norm_mul]; simp; linarith)]
      exact Prod.ext (by simp) hy2
    have hx' : (x : ℂ × ℝ) = (T (75 * (y : ℂ × ℝ).1) / 75, -1) := by
      rw [← hy, hS, show (y : ℂ × ℝ) = ((y : ℂ × ℝ).1, -1) from Prod.ext rfl hy2,
        shiftTwist_bottom hT]
    have hx'' : planeLift T y = x := by
      refine Subtype.ext ?_
      rw [hu, planeLift_planeShell, planeShell_val, planeCone_of_le, hx']
      have h := x.2
      rw [hx'] at h
      simp only [coneBoundaryModel, sideSign, cond_false, mem_ofPred_eq, norm_div] at h
      norm_num at h
      linarith
    rw [Homeomorph.mul_apply, show (planeLift T)⁻¹ x = y from
      (planeLift T).symm_apply_eq.2 hx''.symm]
    exact hy
  obtain ⟨Ψ, hΨc, hΨ0, hΨ1, hΨ⟩ := exists_bottomFixed_family _ hbot
  obtain ⟨F, hF0, hF1, hF⟩ := isotopicThrough_iff.1 (IsotopicThrough.symm hiso)
  choose Θ hΘ hΘF using hF
  have hΘc : Continuous fun q : I × ℂ => Θ q.1 q.2 := by
    simp only [hΘF]
    exact F.continuous
  have hΘb : ∀ u w, ‖w‖ ≤ ‖Θ u w‖ + 20000 := fun u w => by
    rcases le_total 20000 ‖w‖ with h | h
    · rw [hΘ u w (mem_heldSet.2 (.inl h))]; linarith
    · linarith [norm_nonneg (Θ u w)]
  have hΘ1 : Θ 1 = T * arcTwist⁻¹ := Homeomorph.ext fun w => (hΘF 1 w).trans (hF1 w)
  have hΘ0 : Θ 0 = 1 := Homeomorph.ext fun w => (hΘF 0 w).trans (hF0 w)
  have hfix : ∀ u m e, ‖e‖ ≤ 4 →
      (Ψ u * planeLift (Θ u)) (planeShell (slotCentre m + e)) = planeShell (slotCentre m + e) :=
    fun u m e he => by
    rw [Homeomorph.mul_apply, planeLift_planeShell,
      hΘ u _ (mem_heldSet.2 (.inr ⟨m, by simpa using he⟩)), hΨ u _ (slot_bottom m he)]
  refine ⟨halfShift, fun u => Ψ u * planeLift (Θ u) * arcCore u, bijOn_halfShift.1,
    bijOn_halfShift.2, carriesDiscs_halfShift,
    continuous_family_mul (F := fun u => Ψ u * planeLift (Θ u)) (G := arcCore)
      (continuous_family_mul (F := Ψ) (G := fun u => planeLift (Θ u)) hΨc
        (continuous_planeLift (g := Θ) hΘc hΘb)) continuous_arcCore, ?_, fun x => ?_,
    fun u => (carriesDiscs_of_fixes (hfix u)).mul (carriesDiscs_arcCore u), fun k u => ?_⟩
  · show Ψ 0 * planeLift (Θ 0) * arcCore 0 = 1
    rw [hΨ0, hΘ0, planeLift_one, arcCore_ends.1, mul_one, mul_one]
  · dsimp only
    rw [show (Ψ 1 * planeLift (Θ 1) * arcCore 1) = S * halfShift⁻¹ by
      rw [hΨ1, hΘ1, arcCore_ends.2, planeLift_mul, planeLift_inv]; group]
    exact hS _
  · rw [Homeomorph.mul_apply, arcCore_angle, hfix u _ _ (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp)]

/-- **The cut of the shift.** -/
theorem nonempty_shiftCut :
    Nonempty (TwistCut shiftTwist (· + 1) false fun m => if m = 0 then 2 * Real.pi else 0) := by
  obtain ⟨f, H, hup, hlow, hfd, hHc, hH0, hH1, hHd, hHa⟩ := exists_shiftFamily
  set τ : ℝ → I := projIcc 0 1 zero_le_one
  have keeps : ∀ (F : Shell ≃ₜ Shell), CarriesDiscs F slotCentre slotCentre →
      ∀ m, KeepsSlot (shellExtend F) m := fun F hF m e he => by
    obtain ⟨e', hn, h⟩ := CarriesDiscs.slot (k := id) hF m he
    exact ⟨e', hn.trans_le he, fun he' => hn.trans he', h⟩
  refine ⟨{
    face := shellExtend f, faceInv := shellExtend f⁻¹,
    isotopy := fun t => shellExtend (H (τ t)), isotopyInv := fun t => shellExtend (H (τ t))⁻¹,
    mapsTo_face := mapsTo_shellExtend f, mapsTo_faceInv := mapsTo_shellExtend f⁻¹,
    faceInv_face := leftInvOn_shellExtend f,
    face_faceInv := by simpa using leftInvOn_shellExtend f⁻¹,
    continuousOn_face := continuousOn_shellExtend f,
    continuousOn_faceInv := continuousOn_shellExtend f⁻¹,
    bijOn_half := fun b => by cases b <;> simp [coneHalf, hup, hlow],
    face_slot := fun m e he => hfd.slot m he,
    mapsTo_isotopy := fun t => mapsTo_shellExtend _,
    mapsTo_isotopyInv := fun t => mapsTo_shellExtend _,
    isotopyInv_isotopy := fun t => leftInvOn_shellExtend _,
    isotopy_isotopyInv := fun t => by simpa using leftInvOn_shellExtend (H (τ t))⁻¹,
    continuousOn_isotopy := continuousOn_shellExtend_family hHc,
    continuousOn_isotopyInv := continuousOn_shellExtend_family (F := fun u => (H u)⁻¹)
      (continuous_family_inv (F := H) hHc),
    isotopy_zero := fun x hx => ?_,
    isotopy_one := fun x hx => ?_,
    keepsSlot := fun t m => ⟨keeps _ (hHd _) m, keeps _ (hHd _).inv m⟩,
    angle := fun m t => arcAngle (m - 1) (τ t : ℝ),
    continuous_angle := fun m => (continuous_arcAngle (m - 1)).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun t => (τ t).2,
    angle_zero := fun m => by simp [τ, (arcAngle_ends (m - 1)).1],
    angle_one := fun m => ?_,
    isotopy_angle := fun m t ht => ?_ }⟩
  · rw [shellExtend_of_mem _ hx, show τ 0 = 0 from projIcc_left _, hH0]; rfl
  · rw [shellExtend_of_mem _ hx, show τ 1 = 1 from projIcc_right _, hH1,
      shellExtend_of_mem _ hx]
  · rw [show τ 1 = 1 from projIcc_right _, show ((1 : I) : ℝ) = 1 from rfl,
      (arcAngle_ends (m - 1)).2]
    have e : ∀ j : Fin 4, j - 1 = 3 ↔ j = 0 := by decide
    simp only [e]
  · have h := hHa (m - 1) (τ t)
    rw [sub_add_cancel] at h
    have e1 := planeShell_slot m (e := 1) (by simp)
    rw [mul_one] at e1
    rw [← e1, shellExtend_of_mem _ (planeShell _).2, h,
      planeShell_slot m (by rw [Complex.norm_exp_ofReal_mul_I])]

end Canon.CraneYetter

end
