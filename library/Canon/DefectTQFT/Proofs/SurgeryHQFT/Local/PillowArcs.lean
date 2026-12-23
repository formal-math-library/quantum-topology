/-
The arcs of the figure of the pillow over the plane.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowRoom

/-!
# The arcs of the pillow

The legs of the upper cell and their images below the plane make five arcs: two run to the top
and bottom of the cube, the other three are legs continued through their feet.  Their readings
have distinct projections to the plane of the centres.

## Main definitions

* `DefectTQFT.Pillow.arc`, `DefectTQFT.Pillow.arcFraming`: the arcs and their framings.

## Main results

* `DefectTQFT.Pillow.arc_cases`: every point of an arc is one of a leg, above or below.
* `DefectTQFT.Pillow.flatLeg_injective`: legs have distinct projections.
-/

open Set Function Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.Pillow

open Flatten
open DualModel hiding height

/-! ### The two sides of the plane -/

/-- The sign of the flattened height changed. -/
def negHeight : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

@[simp] theorem negHeight_apply (q : ℝ × ℝ × ℝ) : negHeight q = (q.1, q.2.1, -q.2.2) :=
  rfl

/-- The identity above the plane, the change of sign below. -/
def onSide (up : Bool) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  if up then ContinuousLinearMap.id ℝ _ else negHeight

/-- The cube turned over. -/
def flipCube (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, 1 - p.2.2)

theorem hasFDerivAt_flipCube (p : ℝ × ℝ × ℝ) : HasFDerivAt flipCube negHeight p :=
  hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk
    ((hasFDerivAt_snd.comp p hasFDerivAt_snd).const_sub 1))

theorem readBack_negHeight (q : ℝ × ℝ × ℝ) : readBack (negHeight q) = flipCube (readBack q) :=
  readBack_neg q.1 q.2.1 q.2.2

theorem fderiv_readBack_negHeight (q d : ℝ × ℝ × ℝ) :
    fderiv ℝ readBack (negHeight q) (negHeight d) = negHeight (fderiv ℝ readBack q d) := by
  have h : ∀ p, HasFDerivAt readBack (fderiv ℝ readBack p) p := fun p =>
    (contDiff_readBack.differentiable (by simp) p).hasFDerivAt
  have e : readBack ∘ negHeight = flipCube ∘ readBack := funext readBack_negHeight
  have := ((h (negHeight q)).comp q negHeight.hasFDerivAt).unique
    (e ▸ (hasFDerivAt_flipCube (readBack q)).comp q (h q))
  exact DFunLike.congr_fun this d

theorem IsFrontal.onSide {q d e : ℝ × ℝ × ℝ} (h : IsFrontal q d e) (up : Bool) :
    IsFrontal (onSide up q) (onSide up d) (onSide up e) := by
  cases up
  · obtain ⟨h₁, h₂⟩ := h
    simp only [IsFrontal, Pillow.onSide, Bool.false_eq_true, if_false,
      fderiv_readBack_negHeight]
    refine ⟨fun h' => h₁ (Prod.ext ?_ ?_), ?_⟩
    · simpa using congrArg Prod.fst h'
    · simpa using congrArg Prod.snd h'
    · simpa [Diagram.viewerPart] using h₂
  · exact h

theorem fderiv_readBack_onSide (up : Bool) (q d : ℝ × ℝ × ℝ) :
    fderiv ℝ readBack (onSide up q) (onSide up d) = onSide up (fderiv ℝ readBack q d) := by
  cases up
  · exact fderiv_readBack_negHeight q d
  · rfl

theorem shear_onSide (up : Bool) (q : ℝ × ℝ × ℝ) : shear (onSide up q) = shear q := by
  cases up <;> simp [onSide, shear]

theorem HasRoom.onSide {q : ℝ × ℝ × ℝ} (h : HasRoom q) (up : Bool) :
    HasRoom (onSide up q) := by
  cases up <;> simpa [HasRoom, across, shear, Pillow.onSide] using h

/-- A curve continued below the plane by the image of its way back. -/
def join (f : ℝ → ℝ × ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  if s ≤ 1 / 2 then f (2 * s) else negHeight (f (2 - 2 * s))

theorem join_eventuallyEq {f : ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ᶠ t in 𝓝 (1 : ℝ), f (2 - t) = negHeight (f t)) (s : ℝ) :
    (s ≤ 1 / 2 → join f =ᶠ[𝓝 s] fun u => f (2 * u)) ∧
      (1 / 2 ≤ s → join f =ᶠ[𝓝 s] fun u => negHeight (f (2 - 2 * u))) := by
  have hhalf : ∀ᶠ u in 𝓝 (1 / 2 : ℝ), f (2 * u) = negHeight (f (2 - 2 * u)) := by
    have : Tendsto (fun u : ℝ => 2 - 2 * u) (𝓝 (1 / 2)) (𝓝 1) :=
      Continuous.tendsto' (by fun_prop) _ _ (by norm_num)
    filter_upwards [this.eventually hf] with u hu
    rwa [sub_sub_cancel] at hu
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rcases h.lt_or_eq with h | h
  · exact (eventually_lt_nhds h).mono fun u hu => if_pos hu.le
  · subst h
    filter_upwards [hhalf] with u hu
    simp only [join, hu, ite_self]
  · exact (eventually_gt_nhds h).mono fun u hu => if_neg hu.not_ge
  · subst h
    filter_upwards [hhalf] with u hu
    simp only [join, hu, ite_self]

theorem contDiff_join {f : ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ∀ᶠ t in 𝓝 (1 : ℝ), f (2 - t) = negHeight (f t)) : ContDiff ℝ ∞ (join f) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases le_total s (1 / 2) with h | h
  · exact (hf.comp (contDiff_const.mul contDiff_id)).contDiffAt.congr_of_eventuallyEq
      ((join_eventuallyEq he s).1 h)
  · exact (negHeight.contDiff.comp
      (hf.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))).contDiffAt
      |>.congr_of_eventuallyEq ((join_eventuallyEq he s).2 h)

theorem join_of_le {f : ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ∀ᶠ t in 𝓝 (1 : ℝ), f (2 - t) = negHeight (f t)) {s : ℝ} (h : s ≤ 1 / 2) :
    join f s = f (2 * s) ∧ deriv (join f) s = (2 : ℝ) • deriv f (2 * s) := by
  refine ⟨if_pos h, ?_⟩
  rw [((join_eventuallyEq he s).1 h).deriv_eq]
  have := (hf.differentiable (by simp) (2 * s)).hasDerivAt.scomp s
    ((hasDerivAt_id s).const_mul (2 : ℝ))
  simpa [Function.comp_def] using this.deriv

theorem join_of_ge {f : ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ∀ᶠ t in 𝓝 (1 : ℝ), f (2 - t) = negHeight (f t)) {s : ℝ} (h : 1 / 2 ≤ s) :
    join f s = negHeight (f (2 - 2 * s)) ∧
      deriv (join f) s = (-2 : ℝ) • negHeight (deriv f (2 - 2 * s)) := by
  refine ⟨((join_eventuallyEq he s).2 h).self_of_nhds, ?_⟩
  rw [((join_eventuallyEq he s).2 h).deriv_eq]
  have := negHeight.hasFDerivAt.comp_hasDerivAt s
    ((hf.differentiable (by simp) (2 - 2 * s)).hasDerivAt.scomp s
      (((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub 2))
  simpa [Function.comp_def, map_smul] using this.deriv

/-! ### The legs near their feet and in their linear parts -/

theorem flatLeg_near_foot (i : Fin 3) {t : ℝ} (ht : 49 / 50 ≤ t) :
    flatLeg i.castSucc t = (![-1 / 3, 0, 1 / 3] i, ![1 / 3, -2 / 3, 1 / 3] i, 17 / 80 * (1 - t)) ∧
      flatFraming i.castSucc t = (![0, 1 / 2, 1 / 2] i, ![1, -1 / 2, -1 / 2] i, 0) := by
  rw [flatLeg_eq_bend (by linarith) i rfl, flatFraming_eq_bend (by linarith) i rfl]
  have hw : footWeight (17 / 80 * (1 - t)) = 0 := footWeight_eq_zero (by linarith)
  fin_cases i <;> refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
    simp [bendPoint, bendFrame, footShift, hw] <;> ring

theorem flatLeg_turn (i : Fin 3) :
    (∀ᶠ t in 𝓝 (1 : ℝ), flatLeg i.castSucc (2 - t) = negHeight (flatLeg i.castSucc t)) ∧
      ∀ᶠ t in 𝓝 (1 : ℝ), flatFraming i.castSucc (2 - t) = negHeight (flatFraming i.castSucc t) := by
  have h : ∀ᶠ t in 𝓝 (1 : ℝ), t ∈ Icc (49 / 50 : ℝ) (51 / 50) :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  refine ⟨h.mono fun t ht => ?_, h.mono fun t ht => ?_⟩ <;>
    rw [negHeight_apply]
  · rw [(flatLeg_near_foot i (t := 2 - t) (by linarith [ht.2])).1,
      (flatLeg_near_foot i ht.1).1]
    exact Prod.ext rfl (Prod.ext rfl (by ring))
  · rw [(flatLeg_near_foot i (t := 2 - t) (by linarith [ht.2])).2,
      (flatLeg_near_foot i ht.1).2]
    simp

theorem flatLeg_eq_affine {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : j = 3 ∨ t ≤ 81 / 85) : flatLeg j t = flatAffine (legAt j (DualModel.height j t)) := by
  refine flatPoint_eq_affine _ ?_
  rcases le_or_gt t (23 / 25) with h' | h'
  · exact (least_face_leg ht (Or.inr h')).le
  by_cases hj : j = 3
  · exact (least_face_leg ht (Or.inl hj)).le
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (show j ≠ Fin.last 3 from hj)
  have hb := leg_eq_bend (show 4 / 5 ≤ t by linarith) i rfl
  have hm : 1 / 100 ≤ 17 / 80 * (1 - t) := by linarith [h.resolve_left hj]
  have key : ∀ k : Fin 3, 1 / 100 ≤ face (bary (leg i.castSucc t)) k := fun k => by
    show 1 / 100 ≤ bary (leg i.castSucc t) k.castSucc
    rw [hb]
    dsimp only
    split_ifs <;> linarith
  exact le_min (key 0) (le_min (key 1) (key 2))

theorem height_mem {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (isUpper j = true → DualModel.height j t ∈ Icc (1 / 20 : ℝ) (1 / 3)) ∧
      (isUpper j = false → DualModel.height j t ∈ Icc (-1 / 3 : ℝ) (-1 / 20) ∧
        (t ≤ 81 / 85 → -8 / 25 ≤ DualModel.height j t)) := by
  obtain ⟨h₀, h₁⟩ := ht
  constructor <;> intro h <;> simp only [DualModel.height, h, outward, if_true, Bool.false_eq_true,
    if_false]
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨⟨by linarith, by linarith⟩, fun _ => by linarith⟩

theorem flatAffine_height (j : Fin 4) (z : ℝ) : (flatAffine (legAt j z)).2.2 = (1 + z) / 4 :=
  rfl

/-- The time at which the last leg reaches the top of the cube. -/
def topTime : ℝ :=
  20790 / 21250

theorem topTime_mem : topTime ∈ Icc (0 : ℝ) 1 := by
  constructor <;> norm_num [topTime]

/-- The facts about a point of an upper leg, in its linear part or in its bend. -/
theorem flatLeg_cases {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ z, flatLeg j t = flatAffine (legAt j z) ∧ z = DualModel.height j t ∧
        (isUpper j = false → -8 / 25 ≤ z) ∧ (j = 1 → z ≤ 8 / 25)) ∨
      ∃ (i : Fin 3) (m : ℝ), j = i.castSucc ∧ m ∈ Ico (0 : ℝ) (1 / 100) ∧
        flatLeg j t = bendPoint i m ∧ m = 17 / 80 * (1 - t) := by
  by_cases h : j = 3 ∨ t ≤ 81 / 85
  · refine Or.inl ⟨_, flatLeg_eq_affine ht h, rfl, fun hu => ?_, fun hj => ?_⟩
    · refine ((height_mem ht).2 hu).2 (h.resolve_left fun hj => ?_)
      simp [hj, isUpper] at hu
    · subst hj
      simp [DualModel.height, isUpper, outward]
      linarith [h.resolve_left (by decide)]
  · rw [not_or, not_le] at h
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (show j ≠ Fin.last 3 from h.1)
    exact Or.inr ⟨i, _, rfl, ⟨by linarith [ht.2], by linarith⟩,
      flatLeg_eq_bend (by linarith) i rfl, rfl⟩

theorem flatLeg_room {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasRoom (flatLeg j t) ∧ 0 < side j * across (flatLeg j t) ∧ 0 ≤ (flatLeg j t).2.2 := by
  rcases flatLeg_cases (j := j) ht with ⟨z, e, rfl, hl, -⟩ | ⟨i, m, rfl, hm, e, -⟩ <;> rw [e]
  · cases hu : isUpper j
    · obtain ⟨h₁, h₂, -⟩ := lower_room hu ((height_mem ht).2 hu).1.2 (hl hu)
      exact ⟨h₁, h₂, by rw [flatAffine_height]; linarith [((height_mem ht).2 hu).1.1]⟩
    · obtain ⟨hz, hz'⟩ := (height_mem ht).1 hu
      obtain ⟨h₁, h₂, -⟩ := upper_room hu hz hz'
      exact ⟨h₁, h₂, by rw [flatAffine_height]; linarith⟩
  · obtain ⟨h₁, h₂, -⟩ := bend_room ⟨hm.1, hm.2.le⟩ i
    exact ⟨h₁, h₂, hm.1.trans (bend_height ⟨hm.1, hm.2.le⟩ i).1⟩

/-- The height of a leg over the plane: zero exactly at the feet. -/
theorem flatLeg_height {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((t < 1 ∨ j = 3) → 0 < (flatLeg j t).2.2) ∧
      ((j = 3 → t < topTime) → (flatLeg j t).2.2 < cubeLevel) := by
  rcases flatLeg_cases (j := j) ht with ⟨z, e, rfl, hl, hl'⟩ | ⟨i, m, rfl, hm, e, rfl⟩ <;> rw [e]
  · rw [flatAffine_height, cubeLevel]
    obtain ⟨hU, hL⟩ := height_mem (j := j) ht
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · cases hu : isUpper j
      · linarith [(hL hu).1.1]
      · linarith [(hU hu).1]
    · fin_cases j <;>
        simp [DualModel.height, isUpper, outward, topTime] at h hl' ⊢ <;> linarith [ht.1]
  · obtain ⟨h₁, h₂, -⟩ := bend_height ⟨hm.1, hm.2.le⟩ i
    refine ⟨fun h => ?_, fun _ => h₂⟩
    rcases h with h | h
    · linarith
    · exact absurd h (Fin.castSucc_lt_last i).ne

theorem flatLeg_top : (flatLeg 3 topTime).2.2 = cubeLevel := by
  rw [flatLeg_eq_affine topTime_mem (Or.inl rfl), flatAffine_height]
  simp [DualModel.height, isUpper, outward, topTime, cubeLevel]
  norm_num

/-- Bends of the same leg have distinct projections. -/
theorem bendPoint_injective {i : Fin 3} {m m' : ℝ} (hm : m ∈ Icc (0 : ℝ) (1 / 100))
    (hm' : m' ∈ Icc (0 : ℝ) (1 / 100)) (hG : (bendPoint i m).2.2 = (bendPoint i m').2.2)
    (hv : shear (bendPoint i m) = shear (bendPoint i m')) : m = m' := by
  wlog h : m ≤ m' generalizing m m'
  · exact (this hm' hm hG.symm hv.symm (le_of_not_ge h)).symm
  rcases h.eq_or_lt with h | h
  · exact h
  exfalso
  obtain ⟨hw₀, hw₁⟩ := footWeight_mem m
  have hw := monotone_footWeight h.le
  by_cases hi : i = 1
  · subst hi
    simp [bendPoint, shear, footShift] at hv hG
    have e : m * footWeight m = m' * footWeight m' := by linarith
    have hz : footWeight m' = 0 := by
      by_contra hne
      have := lt_of_le_of_ne (footWeight_mem m').1 (Ne.symm hne)
      nlinarith [mul_le_mul_of_nonneg_left hw hm.1]
    rw [hz, le_antisymm (hz ▸ hw) hw₀] at hG
    linarith
  · have := mul_nonneg (sub_nonneg.2 hw) (show (0 : ℝ) ≤ 1 - 4 * m' by linarith [hm'.2])
    have := mul_le_mul_of_nonneg_right hw₁ (sub_nonneg.2 h.le)
    fin_cases i <;> simp at hi <;> simp [bendPoint] at hG <;> linarith

theorem affine_ne_bend {j : Fin 4} {i : Fin 3} {t m : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hl : isUpper j = false → -8 / 25 ≤ DualModel.height j t)
    (hl' : j = 1 → DualModel.height j t ≤ 8 / 25) (hm : m ∈ Ico (0 : ℝ) (1 / 100))
    (hG : (flatAffine (legAt j (DualModel.height j t))).2.2 = (bendPoint i m).2.2)
    (hv : shear (flatAffine (legAt j (DualModel.height j t))) = shear (bendPoint i m)) : False := by
  obtain ⟨hU, hL⟩ := height_mem (j := j) ht
  obtain ⟨-, hs', hlo, -⟩ := bend_room ⟨hm.1, hm.2.le⟩ i
  by_cases hi : i = 1
  · subst hi
    have hlo' := (hlo rfl).2 hm.2
    cases hu : isUpper j
    · linarith [(lower_room hu (hL hu).1.2 (hl hu)).2.2]
    · obtain ⟨-, hs, hb⟩ := upper_room hu (hU hu).1 (hU hu).2
      by_cases hj : j = 1
      · rw [max_eq_left (hl' hj)] at hb
        linarith
      · have hj3 : j = 3 := by fin_cases j <;> simp [isUpper] at hu hj ⊢
        subst hj3
        simp only [across, hG, hv] at hs
        simp [side, across] at hs hs'
        linarith
  · have := (bend_height ⟨hm.1, hm.2.le⟩ i).2.2.1 hi hm.2
    rw [flatAffine_height] at hG
    cases hu : isUpper j
    · linarith [hl hu]
    · linarith [(hU hu).1]

/-- **Legs have distinct projections.** -/
theorem flatLeg_injective {j j' : Fin 4} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (hG : (flatLeg j t).2.2 = (flatLeg j' t').2.2)
    (hv : shear (flatLeg j t) = shear (flatLeg j' t')) : j = j' ∧ t = t' := by
  obtain ⟨-, hs, -⟩ := flatLeg_room (j := j) ht
  obtain ⟨-, hs', -⟩ := flatLeg_room (j := j') ht'
  have hside : side j = side j' := by
    simp only [across, hG, hv] at hs hs'
    rcases (abs_eq one_pos.le).1 (abs_side j) with e | e <;>
      rcases (abs_eq one_pos.le).1 (abs_side j') with e' | e' <;> rw [e] at hs <;>
        rw [e'] at hs' <;> linarith
  rcases flatLeg_cases (j := j) ht with ⟨z, e, rfl, hl, hl'⟩ | ⟨i, m, rfl, hm, e, rfl⟩ <;>
    rcases flatLeg_cases (j := j') ht' with ⟨z', e', rfl, hk, hk'⟩ | ⟨i', m', rfl, hm', e', rfl⟩ <;>
      rw [e, e'] at hG hv
  · rw [flatAffine_height, flatAffine_height] at hG
    have hz : DualModel.height j t = DualModel.height j' t' := by linarith
    have hup : isUpper j = isUpper j' := by
      obtain ⟨hU, hL⟩ := height_mem (j := j) ht
      obtain ⟨hU', hL'⟩ := height_mem (j := j') ht'
      cases hu : isUpper j <;> cases hu' : isUpper j'
      · rfl
      · linarith [(hL hu).1.2, (hU' hu').1]
      · linarith [(hU hu).1, (hL' hu').1.2]
      · rfl
    have hj : j = j' := by
      fin_cases j <;> fin_cases j' <;> simp [isUpper, side] at hup hside ⊢ <;> linarith
    subst hj
    refine ⟨rfl, ?_⟩
    cases hu : isUpper j <;> simp [DualModel.height, hu, outward] at hz <;> linarith
  · exact (affine_ne_bend ht hl hl' hm' hG hv).elim
  · exact (affine_ne_bend ht' hk hk' hm hG.symm hv.symm).elim
  · obtain rfl : i = i' := by
      obtain ⟨-, -, ha, hb⟩ := bend_room ⟨hm.1, hm.2.le⟩ i
      obtain ⟨-, -, ha', hb'⟩ := bend_room ⟨hm'.1, hm'.2.le⟩ i'
      by_cases h : i = 1 <;> by_cases h' : i' = 1
      · rw [h, h']
      · linarith [(ha h).1, hb' h']
      · linarith [(ha' h').1, hb h]
      · fin_cases i <;> fin_cases i' <;> simp [side] at h h' hside ⊢ <;> linarith
    refine ⟨rfl, ?_⟩
    linarith [bendPoint_injective ⟨hm.1, hm.2.le⟩ ⟨hm'.1, hm'.2.le⟩ hG hv]

/-- A leg meets the coupon only at its start. -/
theorem flatLeg_eq_square {j : Fin 4} {t : ℝ} {q : ℝ × ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ unitSquare) (hG : (flatLeg j t).2.2 = (flatAffine (square q)).2.2)
    (hv : shear (flatLeg j t) = shear (flatAffine (square q))) :
    t = 0 ∧ q.2 = level (isUpper j) := by
  obtain ⟨-, hlo, hz, -⟩ := square_room hq
  obtain ⟨-, h₂, h₃⟩ := hq
  rcases flatLeg_cases (j := j) ht with ⟨z, e, rfl, -, -⟩ | ⟨i, m, rfl, hm, e, -⟩ <;>
    rw [e] at hG hv
  · rw [flatAffine_height] at hG
    cases hu : isUpper j <;> simp [DualModel.height, hu, outward, RibbonGraphB.level] at hG ⊢ <;>
      constructor <;> linarith [ht.1]
  · obtain ⟨-, -, h, -⟩ := bend_room ⟨hm.1, hm.2.le⟩ i
    by_cases hi : i = 1
    · linarith [(h hi).1]
    · linarith [(bend_height ⟨hm.1, hm.2.le⟩ i).2.2.2 hi]

/-! ### The arcs -/

/-- The five arcs: from the bottom to the lower coupon, the loop, the two middle arcs, and from
the upper coupon to the top. -/
def arc (r : Fin 5) : ℝ → ℝ × ℝ × ℝ :=
  ![fun s => negHeight (flatLeg 3 (topTime * (1 - s))), join (flatLeg 1),
    fun s => negHeight (join (flatLeg 2) s), fun s => negHeight (join (flatLeg 0) s),
    fun s => flatLeg 3 (topTime * s)] r

/-- Their framings. -/
def arcFraming (r : Fin 5) : ℝ → ℝ × ℝ × ℝ :=
  ![fun s => negHeight (flatFraming 3 (topTime * (1 - s))), join (flatFraming 1),
    fun s => negHeight (join (flatFraming 2) s), fun s => negHeight (join (flatFraming 0) s),
    fun s => flatFraming 3 (topTime * s)] r

theorem contDiff_arc (r : Fin 5) : ContDiff ℝ ∞ (arc r) ∧ ContDiff ℝ ∞ (arcFraming r) := by
  have h := fun i : Fin 3 => contDiff_join (contDiff_flatLeg i.castSucc) (flatLeg_turn i).1
  have h' := fun i : Fin 3 => contDiff_join (contDiff_flatFraming i.castSucc) (flatLeg_turn i).2
  fin_cases r <;> refine ⟨?_, ?_⟩
  · exact negHeight.contDiff.comp ((contDiff_flatLeg 3).comp (by fun_prop))
  · exact negHeight.contDiff.comp ((contDiff_flatFraming 3).comp (by fun_prop))
  · exact h 1
  · exact h' 1
  · exact negHeight.contDiff.comp (h 2)
  · exact negHeight.contDiff.comp (h' 2)
  · exact negHeight.contDiff.comp (h 0)
  · exact negHeight.contDiff.comp (h' 0)
  · exact (contDiff_flatLeg 3).comp (by fun_prop)
  · exact (contDiff_flatFraming 3).comp (by fun_prop)

/-- The arc of a leg above or below the plane. -/
def arcOfLeg (up : Bool) (j : Fin 4) : Fin 5 :=
  ![3, 1, 2, if up then 4 else 0] j

/-- The parameter on the arc of a time on a leg. -/
def arcTime (up : Bool) (j : Fin 4) (t : ℝ) : ℝ :=
  if j = 3 then (if up then t / topTime else 1 - t / topTime)
  else if (up == isUpper j) then t / 2 else 1 - t / 2

/-- The factor of the velocities. -/
def arcRate (up : Bool) (j : Fin 4) : ℝ :=
  outward (up == isUpper j) * (if j = 3 then topTime else 2)

/-- **Every point of an arc is a point of a leg above or below the plane.** -/
theorem arc_cases (r : Fin 5) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ (up : Bool) (j : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧ (j = 3 → t ≤ topTime) ∧
      r = arcOfLeg up j ∧ s = arcTime up j t ∧ arc r s = onSide up (flatLeg j t) ∧
      deriv (arc r) s = arcRate up j • onSide up (deriv (flatLeg j) t) ∧
      arcFraming r s = onSide up (flatFraming j t) := by
  obtain ⟨h₀, h₁⟩ := hs
  have ht₀ : 0 ≤ topTime := topTime_mem.1
  have ht : topTime ≠ 0 := by norm_num [topTime]
  have hmul : ∀ u ∈ Icc (0 : ℝ) 1, topTime * u ∈ Icc (0 : ℝ) 1 ∧ topTime * u ≤ topTime :=
    fun u hu => ⟨⟨mul_nonneg ht₀ hu.1, (mul_le_of_le_one_right ht₀ hu.2).trans topTime_mem.2⟩,
      mul_le_of_le_one_right ht₀ hu.2⟩
  have hid : ∀ v : ℝ × ℝ × ℝ, negHeight (negHeight v) = v := fun v => by simp
  have hdneg : ∀ {f : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f →
      deriv (fun u => negHeight (f u)) s = negHeight (deriv f s) := fun hf =>
    (negHeight.hasFDerivAt.comp_hasDerivAt s (hf.differentiable (by simp) s).hasDerivAt).deriv
  have hJ := fun i : Fin 3 => contDiff_join (contDiff_flatLeg i.castSucc) (flatLeg_turn i).1
  fin_cases r
  · obtain ⟨hI, hle⟩ := hmul (1 - s) ⟨by linarith, by linarith⟩
    refine ⟨false, 3, _, hI, fun _ => hle, rfl, ?_, rfl, ?_, rfl⟩
    · simp [arcTime, mul_div_cancel_left₀ _ ht]
    · exact (negHeight.hasFDerivAt.comp_hasDerivAt s
        (((contDiff_flatLeg 3).differentiable (by simp) _).hasDerivAt.scomp s
          (((hasDerivAt_id s).const_sub (1 : ℝ)).const_mul topTime))).deriv.trans
        (by simp [arcRate, isUpper, onSide, outward])
  pick_goal 4
  · obtain ⟨hI, hle⟩ := hmul s ⟨h₀, h₁⟩
    refine ⟨true, 3, _, hI, fun _ => hle, rfl, ?_, rfl, ?_, rfl⟩
    · simp [arcTime, mul_div_cancel_left₀ _ ht]
    · exact (((contDiff_flatLeg 3).differentiable (by simp) _).hasDerivAt.scomp s
          ((hasDerivAt_id s).const_mul topTime)).deriv.trans
        (by simp [arcRate, isUpper, onSide, outward])
  all_goals rcases le_total s (1 / 2) with hle | hle
  · obtain ⟨e₁, e₂⟩ := join_of_le (contDiff_flatLeg 1) (flatLeg_turn 1).1 hle
    exact ⟨true, 1, 2 * s, ⟨by linarith, by linarith⟩, by simp, rfl, by simp [arcTime, isUpper],
      e₁, e₂.trans (by simp [arcRate, isUpper, onSide, outward]), if_pos hle⟩
  · obtain ⟨e₁, e₂⟩ := join_of_ge (contDiff_flatLeg 1) (flatLeg_turn 1).1 hle
    refine ⟨false, 1, 2 - 2 * s, ⟨by linarith, by linarith⟩, by simp, rfl,
      by simp [arcTime, isUpper]; ring, e₁, e₂.trans (by simp [arcRate, isUpper, onSide, outward]),
      ((join_eventuallyEq (flatLeg_turn 1).2 s).2 hle).self_of_nhds⟩
  · obtain ⟨e₁, e₂⟩ := join_of_le (contDiff_flatLeg 2) (flatLeg_turn 2).1 hle
    refine ⟨false, 2, 2 * s, ⟨by linarith, by linarith⟩, by simp, rfl,
      by simp [arcTime, isUpper], congrArg negHeight e₁, ?_, congrArg negHeight (if_pos hle)⟩
    exact (hdneg (hJ 2)).trans (by
      rw [show Fin.castSucc (2 : Fin 3) = 2 from rfl, e₂]
      simp [arcRate, isUpper, onSide, outward])
  · obtain ⟨e₁, e₂⟩ := join_of_ge (contDiff_flatLeg 2) (flatLeg_turn 2).1 hle
    refine ⟨true, 2, 2 - 2 * s, ⟨by linarith, by linarith⟩, by simp, rfl,
      by simp [arcTime, isUpper]; ring, (congrArg negHeight e₁).trans (hid _), ?_,
      (congrArg negHeight ((join_eventuallyEq (flatLeg_turn 2).2 s).2 hle).self_of_nhds).trans
        (hid _)⟩
    exact (hdneg (hJ 2)).trans (by
      rw [show Fin.castSucc (2 : Fin 3) = 2 from rfl, e₂]
      simp [arcRate, isUpper, onSide, outward, Prod.ext_iff])
  · obtain ⟨e₁, e₂⟩ := join_of_le (contDiff_flatLeg 0) (flatLeg_turn 0).1 hle
    refine ⟨false, 0, 2 * s, ⟨by linarith, by linarith⟩, by simp, rfl,
      by simp [arcTime, isUpper], congrArg negHeight e₁, ?_, congrArg negHeight (if_pos hle)⟩
    exact (hdneg (hJ 0)).trans (by
      rw [show Fin.castSucc (0 : Fin 3) = 0 from rfl, e₂]
      simp [arcRate, isUpper, onSide, outward])
  · obtain ⟨e₁, e₂⟩ := join_of_ge (contDiff_flatLeg 0) (flatLeg_turn 0).1 hle
    refine ⟨true, 0, 2 - 2 * s, ⟨by linarith, by linarith⟩, by simp, rfl,
      by simp [arcTime, isUpper]; ring, (congrArg negHeight e₁).trans (hid _), ?_,
      (congrArg negHeight ((join_eventuallyEq (flatLeg_turn 0).2 s).2 hle).self_of_nhds).trans
        (hid _)⟩
    exact (hdneg (hJ 0)).trans (by
      rw [show Fin.castSucc (0 : Fin 3) = 0 from rfl, e₂]
      simp [arcRate, isUpper, onSide, outward, Prod.ext_iff])

end DefectTQFT.Pillow

end
