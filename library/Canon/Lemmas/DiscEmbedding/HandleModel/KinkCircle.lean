/-
The circle of the twisted child, parametrised so as to follow the fold.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.SlabSpin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The circle of the twisted child

The upper child, twisted over the lower one, runs once forward and back along the circle of the
back. We parametrise its circle, separately over each point of its disc, so that off the windows
at `0`, `1 / 2` and `1` this is at uniform speed.
-/

open Set Metric Filter Topology
open scoped Real

namespace DiscEmbedding

namespace StageHandle

noncomputable section

/-- The clamp of a number to `[0, 1]`. -/
def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

/-- The coordinate along the removed curve at a time, on the side turned by the twist, when the
detour is shifted by `d`. -/
def sidePath (d t : ℝ) : ℝ :=
  1 - (5 / 8 - d) * clampUnit (8 * (t - 3 / 16)) -
    3 / 4 * clampUnit (8 / 3 * (t - 5 / 16)) - (5 / 8 + d) * clampUnit (8 * (t - 11 / 16))

/-- The angle of the upper child at a time. -/
def kinkTime (d t : ℝ) : ℝ :=
  2 * min t (3 / 16) + (1 / 8 - Real.arctan (sidePath d t) / (2 * π)) + 2 * max 0 (t - 13 / 16)

theorem clampUnit_mem (x : ℝ) : clampUnit x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clampUnit_of_le {x : ℝ} (h : x ≤ 0) : clampUnit x = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem clampUnit_of_ge {x : ℝ} (h : 1 ≤ x) : clampUnit x = 1 := by
  rw [clampUnit, min_eq_left h, max_eq_right zero_le_one]

theorem clampUnit_of_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : clampUnit x = x := by
  rw [clampUnit, min_eq_right h.2, max_eq_right h.1]

theorem sidePath_pieces (d t : ℝ) :
    (t ≤ 3 / 16 → sidePath d t = 1) ∧
    (t ∈ Icc (3 / 16 : ℝ) (5 / 16) → sidePath d t = 1 - (5 / 8 - d) * (8 * (t - 3 / 16))) ∧
    (t ∈ Icc (5 / 16 : ℝ) (11 / 16) → sidePath d t = 1 - 2 * t + d) ∧
    (t ∈ Icc (11 / 16 : ℝ) (13 / 16) →
      sidePath d t = -(3 / 8) + d - (5 / 8 + d) * (8 * (t - 11 / 16))) ∧
    (13 / 16 ≤ t → sidePath d t = -1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> unfold sidePath
  · rw [clampUnit_of_le (by linarith), clampUnit_of_le (by linarith),
      clampUnit_of_le (by linarith)]
    ring
  · rw [clampUnit_of_mem ⟨by linarith [h.1], by linarith [h.2]⟩,
      clampUnit_of_le (by linarith [h.2]), clampUnit_of_le (by linarith [h.2])]
    ring
  · rw [clampUnit_of_ge (by linarith [h.1]),
      clampUnit_of_mem ⟨by linarith [h.1], by linarith [h.2]⟩,
      clampUnit_of_le (by linarith [h.2])]
    ring
  · rw [clampUnit_of_ge (by linarith [h.1]), clampUnit_of_ge (by linarith [h.1]),
      clampUnit_of_mem ⟨by linarith [h.1], by linarith [h.2]⟩]
    ring
  · rw [clampUnit_of_ge (by linarith), clampUnit_of_ge (by linarith), clampUnit_of_ge (by linarith)]
    ring

theorem sidePath_lt {d : ℝ} (hd : |d| ≤ 1 / 4) {s t : ℝ} (hs : 3 / 16 ≤ s) (hst : s < t)
    (ht : t ≤ 13 / 16) : sidePath d t < sidePath d s := by
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  have m : ∀ {a b : ℝ}, a ≤ b → clampUnit a ≤ clampUnit b := fun h =>
    max_le_max le_rfl (min_le_min le_rfl h)
  have a1 := m (show 8 * (s - 3 / 16) ≤ 8 * (t - 3 / 16) by linarith)
  have a2 := m (show 8 / 3 * (s - 5 / 16) ≤ 8 / 3 * (t - 5 / 16) by linarith)
  have a3 := m (show 8 * (s - 11 / 16) ≤ 8 * (t - 11 / 16) by linarith)
  obtain ⟨-, p1, p2, p3, -⟩ := sidePath_pieces d s
  obtain ⟨-, q1, q2, q3, -⟩ := sidePath_pieces d t
  rcases le_total t (5 / 16) with h | h
  · rw [p1 ⟨hs, by linarith⟩, q1 ⟨by linarith, h⟩]
    nlinarith
  rcases le_total s (11 / 16) with h' | h'
  · rcases lt_or_ge s (5 / 16) with h'' | h''
    · have : clampUnit (8 * (s - 3 / 16)) < clampUnit (8 * (t - 3 / 16)) := by
        rw [clampUnit_of_mem ⟨by linarith, by linarith⟩, clampUnit_of_ge (x := 8 * (t - 3 / 16))
          (by linarith)]
        linarith
      simp only [sidePath]
      nlinarith
    · rcases le_total t (11 / 16) with h3 | h3
      · rw [p2 ⟨h'', h'⟩, q2 ⟨h, h3⟩]
        linarith
      · rcases lt_or_eq_of_le h' with h4 | h4
        · have : clampUnit (8 / 3 * (s - 5 / 16)) < clampUnit (8 / 3 * (t - 5 / 16)) := by
            rw [clampUnit_of_mem ⟨by linarith, by linarith⟩,
              clampUnit_of_ge (x := 8 / 3 * (t - 5 / 16)) (by linarith)]
            linarith
          simp only [sidePath]
          nlinarith
        · rw [p3 ⟨h4.ge, by linarith⟩, q3 ⟨h3, ht⟩]
          nlinarith
  · rw [p3 ⟨h', by linarith⟩, q3 ⟨by linarith, ht⟩]
    nlinarith

theorem abs_sidePath_le {d : ℝ} (hd : |d| ≤ 1 / 4) (t : ℝ) : |sidePath d t| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  obtain ⟨a1, a2⟩ := clampUnit_mem (8 * (t - 3 / 16))
  obtain ⟨b1, b2⟩ := clampUnit_mem (8 / 3 * (t - 5 / 16))
  obtain ⟨c1, c2⟩ := clampUnit_mem (8 * (t - 11 / 16))
  exact abs_le.2 ⟨by simp only [sidePath]; nlinarith, by simp only [sidePath]; nlinarith⟩

theorem kinkTime_pieces (d t : ℝ) :
    (t ≤ 3 / 16 → kinkTime d t = 2 * t) ∧
    (t ∈ Icc (3 / 16 : ℝ) (13 / 16) →
      kinkTime d t = 1 / 2 - Real.arctan (sidePath d t) / (2 * π)) ∧
    (13 / 16 ≤ t → kinkTime d t = 2 * t - 1) := by
  have hpi := Real.pi_ne_zero
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [kinkTime]
  · rw [(sidePath_pieces d t).1 h, Real.arctan_one, min_eq_left h, max_eq_left (by linarith)]
    field_simp
    ring
  · rw [min_eq_right h.1, max_eq_left (by linarith [h.2])]
    ring
  · rw [(sidePath_pieces d t).2.2.2.2 h, Real.arctan_neg, Real.arctan_one,
      min_eq_right (by linarith), max_eq_right (by linarith)]
    field_simp
    ring

theorem strictMonoOn_kinkTime {d : ℝ} (hd : |d| ≤ 1 / 4) :
    StrictMonoOn (kinkTime d) (Icc 0 1) := by
  intro s _ t _ hst
  have hm : Real.arctan (sidePath d t) ≤ Real.arctan (sidePath d s) := by
    refine Real.arctan_mono ?_
    rcases le_total t (3 / 16) with h | h
    · rw [(sidePath_pieces d t).1 h, (sidePath_pieces d s).1 (by linarith)]
    rcases le_total (13 / 16) s with h' | h'
    · rw [(sidePath_pieces d t).2.2.2.2 (by linarith), (sidePath_pieces d s).2.2.2.2 h']
    · refine le_trans ?_ (le_of_eq (show sidePath d (max s (3 / 16)) = sidePath d s by
        rcases le_total s (3 / 16) with h'' | h''
        · rw [max_eq_right h'', (sidePath_pieces d s).1 h'', (sidePath_pieces d _).1 le_rfl]
        · rw [max_eq_left h'']))
      have e : sidePath d (min t (13 / 16)) = sidePath d t := by
        rcases le_total t (13 / 16) with h'' | h''
        · rw [min_eq_left h'']
        · rw [min_eq_right h'', (sidePath_pieces d t).2.2.2.2 h'',
            (sidePath_pieces d _).2.2.2.2 le_rfl]
      rw [← e]
      rcases eq_or_lt_of_le (show max s (3 / 16) ≤ min t (13 / 16) from
        max_le (le_min hst.le h') (le_min h (by norm_num))) with e' | e'
      · rw [e']
      · exact (sidePath_lt hd (le_max_right _ _) e' (min_le_right _ _)).le
  have hpi : (0 : ℝ) < 2 * π := by positivity
  simp only [kinkTime]
  rcases lt_or_ge s (3 / 16) with h | h
  · have : min s (3 / 16) < min t (3 / 16) := by
      rw [min_eq_left h.le]; exact lt_min hst h
    linarith [div_le_div_of_nonneg_right hm hpi.le,
      max_le_max (le_refl (0 : ℝ)) (show s - 13 / 16 ≤ t - 13 / 16 by linarith)]
  rcases lt_or_ge (13 / 16) t with h' | h'
  · have : max 0 (s - 13 / 16) < max 0 (t - 13 / 16) := by
      rw [max_eq_right (show 0 ≤ t - 13 / 16 by linarith)]
      exact max_lt (by linarith) (by linarith)
    linarith [div_le_div_of_nonneg_right hm hpi.le, min_le_min_right (3 / 16 : ℝ) hst.le]
  · linarith [div_lt_div_of_pos_right (Real.arctan_strictMono (sidePath_lt hd h hst h')) hpi,
      max_le_max (le_refl (0 : ℝ)) (show s - 13 / 16 ≤ t - 13 / 16 by linarith),
      min_le_min_right (3 / 16 : ℝ) hst.le]

theorem kinkTime_zero (d : ℝ) : kinkTime d 0 = 0 := by
  rw [(kinkTime_pieces d 0).1 (by norm_num)]; norm_num

theorem kinkTime_one (d : ℝ) : kinkTime d 1 = 1 := by
  rw [(kinkTime_pieces d 1).2.2 (by norm_num)]; norm_num

theorem continuous_kinkTime : Continuous fun p : ℝ × ℝ => kinkTime p.1 p.2 := by
  unfold kinkTime sidePath clampUnit
  refine Continuous.add (Continuous.add (by fun_prop) (continuous_const.sub
    ((Real.continuous_arctan.comp (by fun_prop)).div_const _))) (by fun_prop)

/-- The circle of the upper child, reparametrised. -/
def kinkCircle (d : ℝ) : UnitAddCircle → ℂ :=
  AddCircle.liftIco 1 0 fun t => unitPoint (kinkTime d t)

theorem kinkCircle_coe (d : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    kinkCircle d (t : UnitAddCircle) = unitPoint (kinkTime d t) := by
  rcases ht.2.lt_or_eq with h | rfl
  · rw [kinkCircle, AddCircle.liftIco_coe_apply ⟨ht.1, by linarith⟩]
  · rw [AddCircle.coe_period, ← AddCircle.coe_zero, kinkCircle,
      AddCircle.liftIco_coe_apply ⟨le_rfl, by norm_num⟩, kinkTime_zero, kinkTime_one,
      show (1 : ℝ) = 0 + (1 : ℤ) by norm_num, unitPoint_add_int]

theorem norm_kinkCircle (d : ℝ) (θ : UnitAddCircle) : ‖kinkCircle d θ‖ = 1 := norm_unitPoint _

theorem continuous_unitPoint : Continuous unitPoint :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (AddCircle.continuous_mk' 1))

theorem continuous_kinkCircle : Continuous fun p : ℝ × UnitAddCircle => kinkCircle p.1 p.2 := by
  have h : Continuous fun p : ℝ × ℝ => unitPoint (kinkTime p.1 (Int.fract p.2)) :=
    ContinuousOn.comp_fract' (f := fun d t => unitPoint (kinkTime d t))
      (continuous_unitPoint.comp continuous_kinkTime).continuousOn
      fun d => by rw [kinkTime_zero, kinkTime_one, show (1 : ℝ) = 0 + (1 : ℤ) by norm_num,
        unitPoint_add_int]
  rw [← (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff]
  refine h.congr fun p => ?_
  show _ = kinkCircle p.1 ((p.2 : ℝ) : UnitAddCircle)
  rw [← kinkCircle_coe p.1 ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩]
  refine congrArg (kinkCircle p.1) ?_
  rw [Int.fract, AddCircle.coe_sub, show (((⌊p.2⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 from
    (AddCircle.coe_eq_zero_iff 1).2 ⟨⌊p.2⌋, zsmul_one _⟩, sub_zero]

theorem kinkCircle_injective {d : ℝ} (hd : |d| ≤ 1 / 4) : Function.Injective (kinkCircle d) := by
  have key : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → kinkTime d t ∈ Ico (0 : ℝ) 1 := fun {t} ht => by
    refine ⟨?_, ?_⟩
    · rw [← kinkTime_zero d]
      exact (strictMonoOn_kinkTime hd).monotoneOn ⟨le_rfl, zero_le_one⟩ (Ico_subset_Icc_self ht) ht.1
    · rw [← kinkTime_one d]
      exact strictMonoOn_kinkTime hd (Ico_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ ht.2
  intro θ θ' h
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Ico (0 : ℝ) 1, (s : UnitAddCircle) = θ :=
    ⟨_, by simpa using (AddCircle.equivIco 1 0 θ).2, AddCircle.coe_equivIco⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) 1, (t : UnitAddCircle) = θ' :=
    ⟨_, by simpa using (AddCircle.equivIco 1 0 θ').2, AddCircle.coe_equivIco⟩
  rw [kinkCircle_coe d (Ico_subset_Icc_self hs), kinkCircle_coe d (Ico_subset_Icc_self ht)] at h
  have h' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (by simpa using key hs) (by simpa using key ht)).1
      (AddCircle.injective_toCircle one_ne_zero (Subtype.ext h))
  rw [(strictMonoOn_kinkTime hd).injOn (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht) h']

theorem exists_kinkCircle_eq (d : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ θ, kinkCircle d θ = w := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; norm_num)
  obtain ⟨s, hs, hse⟩ : ∃ s ∈ Ico (0 : ℝ) 1, (s : UnitAddCircle) = angleOf w :=
    ⟨_, by simpa using (AddCircle.equivIco 1 0 (angleOf w)).2, AddCircle.coe_equivIco⟩
  obtain ⟨t, ht, hts⟩ := intermediate_value_Icc zero_le_one
    (f := kinkTime d)
    (continuous_kinkTime.comp (continuous_const.prodMk continuous_id)).continuousOn
    (show s ∈ Icc (kinkTime d 0) (kinkTime d 1) by
      rw [kinkTime_zero, kinkTime_one]; exact Ico_subset_Icc_self hs)
  refine ⟨(t : UnitAddCircle), ?_⟩
  rw [kinkCircle_coe d ht, show kinkTime d t = s from hts, unitPoint, hse, toCircle_angleOf hw0,
    hw, inv_one, one_smul]

/-- The fibre of the upper child, reparametrised radially. -/
def kinkFibre (d : ℝ) (b : ℂ) : ℂ := ‖b‖ • kinkCircle d (angleOf b)

theorem norm_kinkFibre (d : ℝ) (b : ℂ) : ‖kinkFibre d b‖ = ‖b‖ := by
  rw [kinkFibre, norm_smul, norm_norm, norm_kinkCircle, mul_one]

theorem continuous_kinkFibre : Continuous fun p : ℝ × ℂ => kinkFibre p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨d, b⟩
  rcases eq_or_ne b 0 with rfl | hb
  · have h0 : kinkFibre d 0 = 0 := by simp [kinkFibre]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_kinkFibre]
    simpa using (continuous_snd.norm).tendsto ((d, 0) : ℝ × ℂ)
  · refine ContinuousOn.continuousAt (s := {p | p.2 ≠ 0}) ?_
      ((isOpen_ne.preimage continuous_snd).mem_nhds hb)
    have h1 : ContinuousOn (fun p : ℝ × ℂ => angleOf p.2) {p : ℝ × ℂ | p.2 ≠ 0} :=
      continuousOn_angleOf.comp continuous_snd.continuousOn fun p hp => hp
    have h2 : ContinuousOn (fun p : ℝ × ℂ => kinkCircle p.1 (angleOf p.2))
        {p : ℝ × ℂ | p.2 ≠ 0} :=
      continuous_kinkCircle.comp_continuousOn (f := fun p : ℝ × ℂ => (p.1, angleOf p.2))
        (continuous_fst.continuousOn.prodMk h1)
    exact continuous_snd.norm.continuousOn.smul h2

theorem kinkFibre_injective {d : ℝ} (hd : |d| ≤ 1 / 4) : Function.Injective (kinkFibre d) := by
  intro b b' h
  have hn : ‖b‖ = ‖b'‖ := by rw [← norm_kinkFibre d b, h, norm_kinkFibre]
  rcases eq_or_ne b 0 with rfl | hb
  · exact (norm_eq_zero.1 (by rw [← hn, norm_zero])).symm
  have hb' : b' ≠ 0 := fun e => hb (norm_eq_zero.1 (by rw [hn, e, norm_zero]))
  rw [kinkFibre, kinkFibre, hn] at h
  have ha := kinkCircle_injective hd (smul_right_injective ℂ (norm_ne_zero_iff.2 hb') h)
  rw [← smul_inv_smul₀ (norm_ne_zero_iff.2 hb) b, ← toCircle_angleOf hb, ha, hn,
    toCircle_angleOf hb', smul_inv_smul₀ (norm_ne_zero_iff.2 hb')]

theorem exists_kinkFibre_eq (d : ℝ) (w : ℂ) : ∃ b, ‖b‖ = ‖w‖ ∧ kinkFibre d b = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨0, rfl, by simp [kinkFibre]⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨θ, hθ⟩ := exists_kinkCircle_eq d (w := ‖w‖⁻¹ • w)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  set b : ℂ := ‖w‖ • (AddCircle.toCircle θ : ℂ)
  have hbn : ‖b‖ = ‖w‖ := by rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (hbn.symm ▸ hn.ne')
  refine ⟨b, hbn, ?_⟩
  have ha : angleOf b = θ := by
    refine AddCircle.injective_toCircle one_ne_zero (Subtype.ext ?_)
    rw [toCircle_angleOf hb0, hbn, inv_smul_smul₀ hn.ne']
  rw [kinkFibre, hbn, ha, hθ, smul_inv_smul₀ hn.ne']

end

end StageHandle

end DiscEmbedding
