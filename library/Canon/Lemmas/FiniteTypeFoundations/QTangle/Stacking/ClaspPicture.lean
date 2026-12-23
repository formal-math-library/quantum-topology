import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.ClaspShift
import Canon.Lemmas.Tangle.WordBranches

/-!
# The picture of the shifted clasp

The shifted clasp reads, from below, a minimum of the top arc on the left of the legs of the bottom
arc, two crossings of the right leg of the top arc with the left leg of the bottom arc, and a
maximum of the bottom arc on the right of the top arc: the word of the clasp `T₁`.

## Main results

* `FiniteTypeFoundations.Clasp.isMorseWord_stageTangle`: the word.
-/

open Set Real TangleB
open Autonomous.WordCat (Slab)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.Clasp

variable {T T' y : ℝ}

/-- The point of the shifted clasp on the component `i` at the hook parameter `T`, with its
velocity. -/
def jet (i : Fin (1 + 1)) (T : ℝ) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  ((sign i * horiz 1 T + 1, depth T, sign i * height T + 1),
    (sign i * (deriv (horiz 1) T * 12), deriv depth T * 12, sign i * (deriv height T * 12)))

theorem stageOf_one : stageOf 1 = 1 :=
  smoothTransition.one

theorem jet_hookParam (i : Fin (1 + 1)) (t : ℝ) :
    jet i (hookParam t) = (curve i 1 t, deriv (curve i 1) t) := by
  rw [(hasDerivAt_curve i 1 t).deriv, jet, curve, stageOf_one]

theorem mem_jets_stageTangle {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ (stageTangle 1).toTangleB.jets ↔ ∃ i, ∃ T ∈ Icc (-6 : ℝ) 6, j = jet i T := by
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨k, -⟩)
    · refine ⟨i, hookParam t, ?_, (jet_hookParam i t).symm⟩
      simp only [hookParam, mem_Icc]
      constructor <;> linarith [ht.1, ht.2]
    · exact k.elim0
  · rintro ⟨i, T, hT, rfl⟩
    refine Or.inl ⟨i, (T / 6 + 1) / 2, ⟨by linarith [hT.1], by linarith [hT.2]⟩, ?_⟩
    have e : hookParam ((T / 6 + 1) / 2) = T := by unfold hookParam; ring
    exact (congrArg (jet i) e.symm).trans (jet_hookParam i _)

/-- The points of a level. -/
theorem mem_levelJets_stageTangle {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ (stageTangle 1).toTangleB.levelJets 0 2 (y + 1) ↔
      ∃ i, ∃ T ∈ Icc (-6 : ℝ) 6, j = jet i T ∧ sign i * height T = y := by
  constructor
  · rintro ⟨hj, hz, -, -⟩
    obtain ⟨i, T, hT, rfl⟩ := mem_jets_stageTangle.1 hj
    exact ⟨i, T, hT, rfl, by simpa [jet] using hz⟩
  · rintro ⟨i, T, hT, rfl, hy⟩
    have hj := mem_jets_stageTangle.2 ⟨i, T, hT, rfl⟩
    exact ⟨hj, by simp [jet, hy], (stageTangle 1).toTangleB.fst_mem_Ioo_of_mem_jets hj⟩

theorem isClearLevel_stageTangle (z : ℝ) : (stageTangle 1).toTangleB.IsClearLevel 0 2 z :=
  fun _ hj _ => ⟨((stageTangle 1).toTangleB.fst_mem_Ioo_of_mem_jets hj).1.ne',
    ((stageTangle 1).toTangleB.fst_mem_Ioo_of_mem_jets hj).2.ne⟩

theorem sign_zero : sign 0 = 1 :=
  if_pos rfl

theorem sign_one : sign 1 = -1 :=
  if_neg (by decide)

/-- A height at most `1` above the lowest one is taken at a parameter up to `6`. -/
theorem exists_height_eq (h : -(3 / 20) ≤ y) (h' : y ≤ 1) :
    ∃ T ∈ Icc (0 : ℝ) 6, height T = y :=
  intermediate_value_Icc (by norm_num) contDiff_height.continuous.continuousOn
    ⟨height_zero ▸ h, height_six.symm ▸ h'⟩

theorem eq_or_eq_neg_of_height_eq (h : height T = height T') : T = T' ∨ T = -T' :=
  abs_eq_abs.1 (abs_eq_of_height_eq h)

theorem horiz_neg (T : ℝ) :
    horiz 1 (-T) = -(hookSide T * cos (phase T) / 4) - shiftSize * fall T := by
  simp only [horiz, phase, fall, outward, hookRise_neg, hookSide_neg]
  ring

theorem horiz_neg_lt (h : 0 < T) : horiz 1 (-T) < horiz 1 T := by
  rw [horiz_neg, horiz]
  nlinarith [mul_pos (hookSide_pos h) (cos_phase_pos T).1]

/-- Where a top and a bottom hook lie over one point, one of them is at the parameter `1/2`. -/
theorem eq_half_of_overlap (hh : height T = -height T') (hx : horiz 1 T = -horiz 1 T') :
    T = 1 / 2 ∨ T' = 1 / 2 := by
  wlog hle : height T ≤ 0 generalizing T T'
  · exact (this (by linarith) (by linarith) (by linarith)).symm
  have hR : hookRise T < 1 := hookRise_lt_one_of_height_lt (by linarith)
  have h0 : -(1 / 5) < height T := (abs_lt.1 (abs_height_lt hR)).1
  have hR' : hookRise T' < 1 := hookRise_lt_one_of_height_lt (by linarith)
  rw [horiz_eq _ hR, horiz_eq _ hR'] at hx
  have h2 : 0 < √2 / 8 := by positivity
  have hsum : hookSide T + hookSide T' = 1 + hookSide (1 / 2) :=
    mul_left_cancel₀ h2.ne' (by simp only [shiftSize] at hx; linarith)
  have hC := abs_le.1 (abs_hookSide_le T)
  have hC' := abs_le.1 (abs_hookSide_le T')
  have hs0 := hookSide_pos (T := 1 / 2) (by norm_num)
  have hs1 : hookSide (1 / 2) < 1 :=
    (abs_lt.1 (abs_hookSide_lt (T := 1 / 2) (by norm_num [abs_lt]))).2
  have h1' : 1 ≤ |T'| := not_lt.1 fun h => by linarith [height_neg_iff.2 h]
  rcases le_abs.1 h1' with h | h
  · rw [hookSide_of_ge h] at hsum
    have hT0 : 0 < T := by
      by_contra hc
      have := monotone_hookSide (not_lt.1 hc)
      rw [hookSide_zero] at this
      linarith
    left
    rcases lt_trichotomy T (1 / 2) with e | e | e
    · linarith [hookSide_lt (T' := 1 / 2) (by linarith) (by norm_num) e]
    · exact e
    · rcases le_or_gt 1 T with e' | e'
      · rw [hookSide_of_ge e'] at hsum; linarith
      · linarith [hookSide_lt (T := 1 / 2) (by norm_num) e'.le e]
  · rw [hookSide_of_le (show T' ≤ -1 by linarith)] at hsum
    linarith

theorem exists_isLevelWord_stageTangle (ha : y ≠ -(3 / 20)) (ha' : y ≠ 3 / 20)
    (hb : y ≠ height (1 / 2)) (hb' : y ≠ -height (1 / 2)) :
    ∃ l, (stageTangle 1).toTangleB.IsLevelWord 0 2 (y + 1) l := by
  refine exists_isLevelWord_of_finite (isClearLevel_stageTangle _) ?_ ?_ ?_
  · have hfin : ∀ c, {T : ℝ | height T = c}.Finite := fun c => by
      by_cases h : ∃ T, height T = c
      · obtain ⟨T₀, rfl⟩ := h
        exact (toFinite {T₀, -T₀}).subset fun T hT => eq_or_eq_neg_of_height_eq hT
      · exact finite_empty.subset fun T hT => h ⟨T, hT⟩
    refine (finite_iUnion fun i => (hfin (sign i * y)).image (jet i)).subset fun j hj => ?_
    obtain ⟨i, T, -, rfl, hT⟩ := mem_levelJets_stageTangle.1 hj
    refine mem_iUnion.2 ⟨i, T, ?_, rfl⟩
    rcases sign_eq_or i with h | h <;> rw [h] at hT ⊢ <;>
      simp only [one_mul, neg_one_mul, mem_ofPred_eq] at hT ⊢ <;> linarith
  · intro j hj
    obtain ⟨i, T, -, rfl, hT⟩ := mem_levelJets_stageTangle.1 hj
    have hs : sign i ≠ 0 := by rcases sign_eq_or i with h | h <;> norm_num [h]
    refine mul_ne_zero hs (mul_ne_zero (deriv_height_ne_zero fun h0 => ?_) (by norm_num))
    rw [h0, height_zero] at hT
    rcases sign_eq_or i with h | h <;> rw [h] at hT
    · exact ha (by linarith)
    · exact ha' (by linarith)
  · intro j hj j' hj' hx
    obtain ⟨i, T, -, rfl, hT⟩ := mem_levelJets_stageTangle.1 hj
    obtain ⟨i', T', -, rfl, hT'⟩ := mem_levelJets_stageTangle.1 hj'
    simp only [jet, add_left_inj] at hx
    by_cases hi : i = i'
    · subst hi
      have hs : sign i ≠ 0 := by rcases sign_eq_or i with h | h <;> norm_num [h]
      rcases eq_or_eq_neg_of_height_eq (mul_left_cancel₀ hs (hT.trans hT'.symm)) with rfl | rfl
      · rfl
      · have hx' := mul_left_cancel₀ hs hx
        rcases lt_trichotomy T' 0 with h | h | h
        · have := horiz_neg_lt (neg_pos.2 h)
          rw [neg_neg] at this
          linarith
        · rw [h, neg_zero]
        · linarith [horiz_neg_lt h]
    · exfalso
      have hs : sign i' = -sign i := by fin_cases i <;> fin_cases i' <;> simp_all [sign]
      have hs0 : sign i ≠ 0 := by rcases sign_eq_or i with h | h <;> norm_num [h]
      rw [hs] at hx hT'
      rcases eq_half_of_overlap (T := T) (T' := T') (mul_left_cancel₀ hs0 (by linarith))
          (mul_left_cancel₀ hs0 (by linarith)) with rfl | rfl <;>
        rcases sign_eq_or i with h | h <;> rw [h] at hT hT' <;>
        first
          | exact hb (by linarith)
          | exact hb' (by linarith)

/-- The jets of one level, when the roots of the two heights are known. -/
theorem levelJets_eq {A B : ℝ} (hA : A ∈ Icc (0 : ℝ) 6) (hB : B ∈ Icc (0 : ℝ) 6)
    (hA' : height A = y) (hB' : height B = -y) (j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    j ∈ (stageTangle 1).toTangleB.levelJets 0 2 (y + 1) ↔
      j = jet 0 A ∨ j = jet 0 (-A) ∨ j = jet 1 B ∨ j = jet 1 (-B) := by
  rw [mem_levelJets_stageTangle]
  constructor
  · rintro ⟨i, T, -, rfl, hT⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, sign_zero, sign_one] at hT ⊢
    · rcases eq_or_eq_neg_of_height_eq (T := T) (T' := A) (by linarith) with rfl | rfl <;> simp
    · rcases eq_or_eq_neg_of_height_eq (T := T) (T' := B) (by linarith) with rfl | rfl <;> simp
  · have h1 : A ∈ Icc (-6 : ℝ) 6 ∧ -A ∈ Icc (-6 : ℝ) 6 := by
      refine ⟨⟨?_, hA.2⟩, ?_, ?_⟩ <;> linarith [hA.1, hA.2]
    have h2 : B ∈ Icc (-6 : ℝ) 6 ∧ -B ∈ Icc (-6 : ℝ) 6 := by
      refine ⟨⟨?_, hB.2⟩, ?_, ?_⟩ <;> linarith [hB.1, hB.2]
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, A, h1.1, rfl, by rw [sign_zero]; linarith⟩
    · exact ⟨0, -A, h1.2, rfl, by rw [sign_zero, height_neg]; linarith⟩
    · exact ⟨1, B, h2.1, rfl, by rw [sign_one]; linarith⟩
    · exact ⟨1, -B, h2.2, rfl, by rw [sign_one, height_neg]; linarith⟩

theorem velocity_signs (h : 0 < T) :
    (jet 0 (-T)).2.2.2 < 0 ∧ 0 < (jet 0 T).2.2.2 ∧ (jet 1 T).2.2.2 < 0 ∧
      0 < (jet 1 (-T)).2.2.2 := by
  have h1 := deriv_height_pos h
  have h2 := deriv_height_neg (neg_lt_zero.2 h)
  simp only [jet, sign_zero, sign_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem deriv_hookSide_pos (h : |T| < 1) : 0 < deriv hookSide T := by
  rw [abs_lt] at h
  have hd : HasDerivAt hookSide (2 * (deriv smoothTransition ((T + 1) / 2) * (1 / 2))) T := by
    have h1 : HasDerivAt (fun T : ℝ => (T + 1) / 2) (1 / 2) T :=
      ((hasDerivAt_id T).add_const 1).div_const 2
    exact (((smoothTransition.contDiff (n := 1).differentiable one_ne_zero _).hasDerivAt.comp T
      h1).const_mul 2).sub_const 1
  rw [hd.deriv]
  linarith [deriv_smoothTransition_pos (t := (T + 1) / 2) (by linarith) (by linarith)]

/-- The slope of the middle line of a hook in its round part and on its straight legs. -/
theorem slope_jet (i : Fin (1 + 1)) (h : hookRise T < 1) :
    (jet i T).2.1 / (jet i T).2.2.2 = √2 / 8 * deriv hookSide T / deriv height T := by
  have hs : sign i ≠ 0 := by rcases sign_eq_or i with h | h <;> norm_num [h]
  simp only [jet, (deriv_horiz_depth 1 h).1]
  rw [mul_div_mul_left _ _ hs, mul_div_mul_right _ _ (by norm_num : (12 : ℝ) ≠ 0)]

/-- The straight part of a leg at a height up to `1/5`. -/
theorem leg_facts (h0 : 0 < height T) (h1 : height T < 1 / 5) (hT : 0 ≤ T) :
    1 < T ∧ hookRise T < 1 ∧ hookSide T = 1 ∧ deriv hookSide T = 0 := by
  have hne : 1 ≤ |T| := not_lt.1 fun h => by linarith [height_neg_iff.2 h]
  rw [abs_of_nonneg hT] at hne
  have hlt : 1 < T := by
    rcases hne.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, height, hookHeight_of_nonpos (by simp [hookRise, hookSide_of_ge le_rfl])] at h0
      simp [hookRise, hookSide_of_ge le_rfl] at h0
  refine ⟨hlt, hookRise_lt_one_of_height_lt h1, hookSide_of_ge hne, ?_⟩
  have e : hookSide =ᶠ[nhds T] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds hlt] with x hx using hookSide_of_ge (le_of_lt hx)
  rw [e.deriv_eq, deriv_const]

/-- The crossings. -/
theorem isLayerAt_crossings :
    (stageTangle 1).toTangleB.IsLayerAt 0 2 (height (1 / 2) + 1)
        ⟨[true], .box (true, false, true), [false]⟩ ∧
      (stageTangle 1).toTangleB.IsLayerAt 0 2 (-height (1 / 2) + 1)
        ⟨[true], .box (true, true, false), [false]⟩ := by
  have hneg : height (1 / 2) < 0 := height_neg_iff.2 (by norm_num [abs_lt])
  have hlow : -(3 / 20) < height (1 / 2) := height_zero ▸ height_lt le_rfl (by norm_num)
  obtain ⟨B, hB, hB'⟩ := exists_height_eq (y := -height (1 / 2)) (by linarith) (by linarith)
  obtain ⟨hB1, hBR, hBC, hBd⟩ := leg_facts (T := B) (by linarith) (by linarith) hB.1
  have hHR : hookRise (1 / 2) < 1 := hookRise_lt_one_of_height_lt (by linarith)
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 6 := by constructor <;> norm_num
  obtain ⟨hd0, hd1⟩ := shiftSize_mem
  have h2 : 0 < √2 / 8 := by positivity
  have hC0 := hookSide_pos (T := 1 / 2) (by norm_num)
  have hC1 : hookSide (1 / 2) < 1 :=
    (abs_lt.1 (abs_hookSide_lt (T := 1 / 2) (by norm_num [abs_lt]))).2
  have hd : shiftSize = √2 / 16 * (1 + hookSide (1 / 2)) := rfl
  have hn : hookRise (-B) < 1 := by rwa [hookRise_neg]
  have hn' : hookRise (-(1 / 2)) < 1 := by rwa [hookRise_neg]
  have hx : ∀ i, (jet i (1 / 2)).1.1 = sign i * (√2 / 8 * hookSide (1 / 2) - shiftSize) + 1 ∧
      (jet i (-(1 / 2))).1.1 = sign i * (-(√2 / 8 * hookSide (1 / 2)) - shiftSize) + 1 ∧
      (jet i B).1.1 = sign i * (√2 / 8 - shiftSize) + 1 ∧
      (jet i (-B)).1.1 = sign i * (-(√2 / 8) - shiftSize) + 1 := fun i => by
    simp only [jet, horiz_eq _ hHR, horiz_eq _ hn', horiz_eq _ hBR, horiz_eq _ hn, hookSide_neg,
      hBC]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have hy : (jet 0 (1 / 2)).1.2.1 < (jet 1 B).1.2.1 ∧ (jet 1 (1 / 2)).1.2.1 < (jet 0 B).1.2.1 := by
    simp only [jet, depth_eq hHR, depth_eq hBR, hBC]
    constructor <;> nlinarith
  have hsl : ∀ i j, (jet j B).2.1 / (jet j B).2.2.2 <
      (jet i (1 / 2)).2.1 / (jet i (1 / 2)).2.2.2 := fun i j => by
    rw [slope_jet j hBR, slope_jet i hHR, hBd, mul_zero, zero_div]
    exact div_pos (mul_pos h2 (deriv_hookSide_pos (by norm_num [abs_lt])))
      (deriv_height_pos (by norm_num))
  obtain ⟨hv1, hv2, hv3, hv4⟩ := velocity_signs (T := 1 / 2) (by norm_num)
  obtain ⟨hw1, hw2, hw3, hw4⟩ := velocity_signs (T := B) (by linarith)
  constructor
  · have hlev := levelJets_eq (y := height (1 / 2)) hh hB rfl (by rw [hB'])
    have h := isLayerAt_of_cross (T := (stageTangle 1).toTangleB) (jA := jet 0 (1 / 2))
      (jB := jet 1 B) (jsL := [jet 0 (-(1 / 2))]) (jsR := [jet 1 (-B)]) (p := true) (s := false)
      (t := true) (isClearLevel_stageTangle _)
      (fun j => by rw [hlev]; simp only [List.mem_singleton]; tauto)
      (by rw [(hx 0).1, (hx 1).2.2.1, sign_zero, sign_one, hd]; ring) hy.1.ne hv2.ne' hw3.ne
      (hsl 0 1) (iff_of_true rfl hy.1) (iff_of_false Bool.false_ne_true hv2.le.not_gt)
      (iff_of_true rfl hw3) (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
      (by rw [List.forall_mem_singleton, (hx 0).1, (hx 0).2.1, sign_zero]; nlinarith)
      (by rw [List.forall_mem_singleton, (hx 0).1, (hx 1).2.2.2, sign_zero, sign_one]; nlinarith)
      (List.forall_mem_singleton.2 hv1.ne) (List.forall_mem_singleton.2 hw4.ne')
    rw [jetSigns, jetSigns, List.map_singleton, List.map_singleton, decide_eq_true hv1,
      decide_eq_false hw4.le.not_gt] at h
    exact h
  · have hlev := levelJets_eq (y := -height (1 / 2)) hB hh hB' (by rw [neg_neg])
    have h := isLayerAt_of_cross (T := (stageTangle 1).toTangleB) (jA := jet 1 (1 / 2))
      (jB := jet 0 B) (jsL := [jet 0 (-B)]) (jsR := [jet 1 (-(1 / 2))]) (p := true) (s := true)
      (t := false) (isClearLevel_stageTangle _)
      (fun j => by rw [hlev]; simp only [List.mem_singleton]; tauto)
      (by rw [(hx 1).1, (hx 0).2.2.1, sign_zero, sign_one, hd]; ring) hy.2.ne hv3.ne hw2.ne'
      (hsl 1 0) (iff_of_true rfl hy.2) (iff_of_true rfl hv3)
      (iff_of_false Bool.false_ne_true hw2.le.not_gt)
      (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
      (by rw [List.forall_mem_singleton, (hx 1).1, (hx 0).2.2.2, sign_zero, sign_one]; nlinarith)
      (by rw [List.forall_mem_singleton, (hx 1).1, (hx 1).2.1, sign_one]; nlinarith)
      (List.forall_mem_singleton.2 hw1.ne) (List.forall_mem_singleton.2 hv4.ne')
    rw [jetSigns, jetSigns, List.map_singleton, List.map_singleton, decide_eq_true hw1,
      decide_eq_false hv4.le.not_gt] at h
    exact h

/-- The second derivative of the height at the bottom of a hook is positive. -/
theorem deriv_deriv_height_zero : 0 < iteratedDeriv 2 height 0 := by
  have hR : hookRise 0 < 0 := by rw [hookRise_zero]; norm_num
  have hC : Differentiable ℝ hookSide := contDiff_hookSide.differentiable (by simp)
  have hdd : Differentiable ℝ (deriv hookSide) :=
    (contDiff_infty_iff_deriv.1 contDiff_hookSide).2.differentiable (by simp)
  have hd : ∀ x, HasDerivAt (fun x => 3 / 20 * (x * hookSide x - 1))
      (3 / 20 * (hookSide x + x * deriv hookSide x)) x := fun x =>
    ((((hasDerivAt_id' x).mul (hC x).hasDerivAt).sub_const 1).const_mul (3 / 20)).congr_deriv
      (by simp)
  have e : height =ᶠ[nhds 0] fun x => 3 / 20 * (x * hookSide x - 1) := by
    filter_upwards [contDiff_hookRise.continuous.continuousAt.eventually_lt_const hR] with x hx
    rw [height, hookHeight_of_nonpos hx.le, hookRise]
    ring
  have e2 : deriv height =ᶠ[nhds 0] fun x => 3 / 20 * (hookSide x + x * deriv hookSide x) := by
    filter_upwards [e.eventuallyEq_nhds] with x hx
    rw [hx.deriv_eq, (hd x).deriv]
  have h2 : HasDerivAt (fun x => 3 / 20 * (hookSide x + x * deriv hookSide x))
      (3 / 20 * (deriv hookSide 0 + (deriv hookSide 0 + 0 * deriv (deriv hookSide) 0))) 0 :=
    (((hC 0).hasDerivAt.add ((hasDerivAt_id' (0 : ℝ)).mul (hdd 0).hasDerivAt)).const_mul
      (3 / 20)).congr_deriv (by simp)
  rw [show iteratedDeriv 2 height = deriv (deriv height) by
    rw [iteratedDeriv_succ, iteratedDeriv_one], e2.deriv_eq, h2.deriv]
  have := deriv_hookSide_zero_pos
  linarith

/-- The lowest point of a hook is a turn. -/
theorem isTurn_zero (i : Fin (1 + 1)) :
    (stageTangle 1).toTangleB.IsTurn
      ((jet i 0).1.1, sign i * -(3 / 20) + 1) (decide (i = 1)) (decide (i = 0)) := by
  have hp : hookParam (1 / 2) = 0 := by norm_num [hookParam]
  have e0 := jet_hookParam i (1 / 2)
  rw [hp, Prod.ext_iff] at e0
  obtain ⟨e1, e2⟩ := e0
  change (jet i 0).1 = curve i 1 (1 / 2) at e1
  change (jet i 0).2 = deriv (curve i 1) (1 / 2) at e2
  have hd0 : deriv height 0 = 0 := by
    refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => ?_)
    have h : height |x| = height x := by
      rcases abs_choice x with e | e <;> rw [e]
      exact height_neg x
    rw [← h]
    rcases (abs_nonneg x).lt_or_eq with h' | h'
    · exact (height_lt le_rfl h').le
    · rw [← h']
  have hzero : (jet i 0).2.2.2 = 0 := by simp [jet, hd0]
  have hx : 0 < sign i * (jet i 0).2.1 := by
    have := mul_pos (show (0 : ℝ) < √2 / 8 by positivity) deriv_hookSide_zero_pos
    simp only [jet, (deriv_horiz_depth 1 (show hookRise (0 : ℝ) < 1 by
      rw [hookRise_zero]; norm_num)).1]
    rcases sign_eq_or i with h | h <;> rw [h] <;> linarith
  have hsecond : iteratedDeriv 2 (fun τ => (curve i 1 τ).2.2) (1 / 2) =
      sign i * (144 * iteratedDeriv 2 height 0) := by
    have hH : Differentiable ℝ height := contDiff_height.differentiable (by simp)
    have hH' : Differentiable ℝ (deriv height) :=
      (contDiff_infty_iff_deriv.1 contDiff_height).2.differentiable (by simp)
    have h1 : deriv (fun τ => sign i * height (hookParam τ) + 1) =
        fun τ => sign i * (deriv height (hookParam τ) * 12) :=
      funext fun τ => ((((hH _).hasDerivAt.comp τ (hasDerivAt_hookParam τ))).const_mul
        (sign i)).add_const 1 |>.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show (fun τ => (curve i 1 τ).2.2) = fun τ => sign i * height (hookParam τ) + 1 from rfl, h1,
      show iteratedDeriv 2 height = deriv (deriv height) by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
    refine ((((hH' _).hasDerivAt.comp (1 / 2) (hasDerivAt_hookParam _)).mul_const 12).const_mul
      (sign i)).deriv.trans ?_
    rw [hp]; ring
  refine ⟨Sum.inl i, 1 / 2, ⟨by norm_num, by norm_num⟩, Prod.ext ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Prod.fst e1).symm
  · refine (congrArg (fun q => q.2.2) e1).symm.trans ?_
    simp [jet, height_zero]
  · exact (congrArg (fun q => q.2.2) e2).symm.trans hzero
  · show if _ then iteratedDeriv 2 (fun τ => (curve i 1 τ).2.2) (1 / 2) < 0 else _
    rw [show (fun τ => ((stageTangle 1).toTangleB.comp (Sum.inl i) τ).2.2) =
      fun τ => (curve i 1 τ).2.2 from rfl, hsecond]
    have := deriv_deriv_height_zero
    fin_cases i <;> simp [sign_zero, sign_one] <;> linarith
  · show (deriv (curve i 1) (1 / 2)).1 ≠ 0
    rw [← e2]
    intro h; rw [h, mul_zero] at hx; exact lt_irrefl _ hx
  · show _ ↔ 0 < (deriv (curve i 1) (1 / 2)).1
    rw [← e2]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, sign_zero, sign_one] at hx ⊢
    · simp only [decide_true, true_iff]; linarith
    · simp only [show ((1 : Fin (1 + 1)) = 0) = False by simp, decide_false, Bool.false_eq_true,
        false_iff, not_lt]
      linarith
  · intro j hj hq
    show j.1 = curve i 1 (1 / 2)
    rw [← e1]
    obtain ⟨i', T, -, rfl⟩ := mem_jets_stageTangle.1 hj
    have hq' : (((jet i' T).1.1, (jet i' T).1.2.2) : ℝ × ℝ) =
        ((jet i 0).1.1, sign i * -(3 / 20) + 1) := hq
    obtain ⟨hq1, hq2⟩ := Prod.mk.inj hq'
    simp only [jet, add_left_inj] at hq1 hq2
    by_cases hi : i' = i
    · subst hi
      have hs : sign i' ≠ 0 := by rcases sign_eq_or i' with h | h <;> norm_num [h]
      rcases eq_or_eq_neg_of_height_eq (T := T) (T' := 0)
        (by rw [height_zero]; exact mul_left_cancel₀ hs hq2) with rfl | h
      · rfl
      · rw [h, neg_zero]
    · exfalso
      have hs : sign i' = -sign i := by fin_cases i <;> fin_cases i' <;> simp_all [sign]
      have hs0 : sign i ≠ 0 := by rcases sign_eq_or i with h | h <;> norm_num [h]
      rw [hs] at hq1 hq2
      have hh : height T = -height 0 := by
        rw [height_zero]; exact mul_left_cancel₀ hs0 (by linarith)
      rcases eq_half_of_overlap hh (mul_left_cancel₀ hs0 (by linarith)) with rfl | h
      · linarith [height_zero, height_neg_iff.2 (show |(1 / 2 : ℝ)| < 1 by norm_num [abs_lt])]
      · norm_num at h

/-- The cup and the cap. -/
theorem isLayerAt_turns :
    (stageTangle 1).toTangleB.IsLayerAt 0 2 (-(3 / 20) + 1) ⟨[], .cup true, [true, false]⟩ ∧
      (stageTangle 1).toTangleB.IsLayerAt 0 2 (3 / 20 + 1) ⟨[true, false], .cap false, []⟩ := by
  obtain ⟨B, hB, hB'⟩ := exists_height_eq (y := 3 / 20) (by norm_num) (by norm_num)
  obtain ⟨hB1, hBR, hBC, -⟩ := leg_facts (T := B) (by rw [hB']; norm_num)
    (by rw [hB']; norm_num) hB.1
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 6 := by constructor <;> norm_num
  obtain ⟨hd0, hd1⟩ := shiftSize_mem
  obtain ⟨hw1, hw2, hw3, hw4⟩ := velocity_signs (T := B) (by linarith)
  have hn : hookRise (-B) < 1 := by rwa [hookRise_neg]
  have hR0 : hookRise 0 < 1 := by rw [hookRise_zero]; norm_num
  have hx : ∀ i, (jet i 0).1.1 = sign i * -shiftSize + 1 ∧
      (jet i B).1.1 = sign i * (√2 / 8 - shiftSize) + 1 ∧
      (jet i (-B)).1.1 = sign i * (-(√2 / 8) - shiftSize) + 1 := fun i => by
    simp only [jet, horiz_eq _ hR0, horiz_eq _ hBR, horiz_eq _ hn, hookSide_neg, hBC,
      hookSide_zero]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have h2 : 0 < √2 := by positivity
  constructor
  · have hlev := levelJets_eq (y := -(3 / 20)) h0 hB height_zero (by rw [hB']; norm_num)
    simp only [neg_zero] at hlev
    have hmem : (jet 0 0).1.1 ∈ Ioo (0 : ℝ) 2 :=
      ((hlev (jet 0 0)).2 (Or.inl rfl)).2.2
    refine ⟨isClearLevel_stageTangle _, (jet 0 0).1.1, hmem.1, hmem.2, ?_,
      ⟨[], fun j => ⟨fun h => absurd h List.not_mem_nil, fun h => ?_⟩, List.Pairwise.nil,
        by simp, rfl⟩,
      ⟨[jet 1 B, jet 1 (-B)], fun j => ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_, ?_⟩⟩
    · have h := isTurn_zero 0
      rw [sign_zero, one_mul] at h
      exact h
    · obtain ⟨h1, h2', h3, h4⟩ := h
      exfalso
      have := (hlev j).1 ⟨h1, h2', h3, h4.trans hmem.2⟩
      rcases this with rfl | rfl | rfl | rfl
      · exact lt_irrefl _ h4
      · exact lt_irrefl _ h4
      · rw [(hx 1).2.1, (hx 0).1, sign_zero, sign_one] at h4; linarith
      · rw [(hx 1).2.2, (hx 0).1, sign_zero, sign_one] at h4; linarith
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      have := (hlev j).2 (Or.inr (Or.inr h))
      refine ⟨this.1, this.2.1, ?_, this.2.2.2⟩
      rcases h with rfl | rfl <;>
        simp only [(hx 1).2.1, (hx 1).2.2, (hx 0).1, sign_zero, sign_one] <;> linarith
    · obtain ⟨h1, h2', h3, h4⟩ := h
      rcases (hlev j).1 ⟨h1, h2', hmem.1.trans h3, h4⟩ with rfl | rfl | rfl | rfl
      · exact absurd h3 (lt_irrefl _)
      · exact absurd h3 (lt_irrefl _)
      · simp
      · simp
    · simp [(hx 1).2.1, (hx 1).2.2, sign_one]; linarith
    · simp [hw3.ne, hw4.ne']
    · simp [jetSigns, hw3, hw4.le.not_gt]
  · have hlev := levelJets_eq (y := 3 / 20) hB h0 hB' height_zero
    simp only [neg_zero] at hlev
    have hmem : (jet 1 0).1.1 ∈ Ioo (0 : ℝ) 2 :=
      ((hlev (jet 1 0)).2 (Or.inr (Or.inr (Or.inl rfl)))).2.2
    refine ⟨isClearLevel_stageTangle _, (jet 1 0).1.1, hmem.1, hmem.2, ?_,
      ⟨[jet 0 (-B), jet 0 B], fun j => ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_, ?_⟩,
      ⟨[], fun j => ⟨fun h => absurd h List.not_mem_nil, fun h => ?_⟩, List.Pairwise.nil,
        by simp, rfl⟩⟩
    · have h := isTurn_zero 1
      rw [sign_one, show (-1 : ℝ) * -(3 / 20) = 3 / 20 by norm_num] at h
      exact h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      have := (hlev j).2 (by tauto)
      refine ⟨this.1, this.2.1, this.2.2.1, ?_⟩
      rcases h with rfl | rfl <;>
        simp only [(hx 0).2.1, (hx 0).2.2, (hx 1).1, sign_zero, sign_one] <;> linarith
    · obtain ⟨h1, h2', h3, h4⟩ := h
      rcases (hlev j).1 ⟨h1, h2', h3, h4.trans hmem.2⟩ with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd h4 (lt_irrefl _)
      · exact absurd h4 (lt_irrefl _)
    · simp [(hx 0).2.1, (hx 0).2.2, sign_zero]
    · simp [hw1.ne, hw2.ne']
    · simp [jetSigns, hw1, hw2.le.not_gt]
    · obtain ⟨h1, h2', h3, h4⟩ := h
      exfalso
      rcases (hlev j).1 ⟨h1, h2', hmem.1.trans h3, h4⟩ with rfl | rfl | rfl | rfl
      · rw [(hx 0).2.1, (hx 1).1, sign_zero, sign_one] at h3; linarith
      · rw [(hx 0).2.2, (hx 1).1, sign_zero, sign_one] at h3; linarith
      · exact lt_irrefl _ h3
      · exact lt_irrefl _ h3

/-- **The word of the shifted clasp.** -/
theorem isMorseWord_stageTangle : (stageTangle 1).toTangleB.IsMorseWord
    [⟨[], .cup true, [true, false]⟩, ⟨[true], .box (true, false, true), [false]⟩,
      ⟨[true], .box (true, true, false), [false]⟩, ⟨[true, false], .cap false, []⟩] := by
  have hneg : height (1 / 2) < 0 := height_neg_iff.2 (by norm_num [abs_lt])
  have hlow : -(3 / 20) < height (1 / 2) := height_zero ▸ height_lt le_rfl (by norm_num)
  refine isWordIn_of_forall₂_isLayerAt
    (zs := [-(3 / 20) + 1, height (1 / 2) + 1, -height (1 / 2) + 1, 3 / 20 + 1]) ?_ ?_
    (List.Forall₂.cons isLayerAt_turns.1 (List.Forall₂.cons isLayerAt_crossings.1
      (List.Forall₂.cons isLayerAt_crossings.2
        (List.Forall₂.cons isLayerAt_turns.2 List.Forall₂.nil)))) fun z hz hzs => ?_
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    show 0 < z ∧ z < 2
    rcases hz with rfl | rfl | rfl | rfl <;> constructor <;> linarith
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hzs
    have := exists_isLevelWord_stageTangle (y := z - 1) (fun h => hzs.1 (by linarith))
      (fun h => hzs.2.2.2 (by linarith)) (fun h => hzs.2.1 (by linarith))
      fun h => hzs.2.2.1 (by linarith)
    rwa [sub_add_cancel] at this

end FiniteTypeFoundations.Clasp

end
