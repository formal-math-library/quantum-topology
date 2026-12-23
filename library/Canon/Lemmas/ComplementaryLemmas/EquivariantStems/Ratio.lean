import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Transfer

/-!
# A map of the line of degree two

The map `t ↦ (t - 1 / t) / 2` of the line with a point at infinity is the sum of two maps that are
homotopic to the identity.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

/-- The map `t ↦ (t - 1 / t) / 2` of the line. -/
noncomputable def ratio : BasedMap ℝ ℝ :=
  ⟨fun t => if t = 0 then ∞ else (((t - t⁻¹) / 2 : ℝ) : OnePoint ℝ)⟩

lemma ratio_zero : ratio 0 = ∞ := if_pos rfl

lemma ratio_of_ne {t : ℝ} (h : t ≠ 0) : ratio t = ((t - t⁻¹) / 2 : ℝ) := if_neg h

/-- A deformation of the identity to the restriction of `ratio` to the positive half line. -/
noncomputable def stretch (r : unitInterval) : BasedMap ℝ ℝ :=
  ⟨fun t => if 0 < 1 - (r : ℝ) + r * t then
    (((1 - r / 2) * t - (r / 2) * (1 - (r : ℝ) + r * t)⁻¹ : ℝ) : OnePoint ℝ) else ∞⟩

lemma stretch_of_pos {r : unitInterval} {t : ℝ} (h : 0 < 1 - (r : ℝ) + r * t) :
    stretch r t = ((1 - r / 2) * t - (r / 2) * (1 - (r : ℝ) + r * t)⁻¹ : ℝ) := if_pos h

lemma stretch_of_nonpos {r : unitInterval} {t : ℝ} (h : 1 - (r : ℝ) + r * t ≤ 0) :
    stretch r t = ∞ := if_neg h.not_gt

lemma stretch_zero : stretch 0 = 1 := BasedMap.ext fun t => by
  rw [stretch_of_pos (by simp)]
  exact congrArg OnePoint.some (by simp)

lemma continuousOn_stretch : ContinuousOn (fun p : unitInterval × ℝ =>
    (1 - p.1 / 2) * p.2 - (p.1 / 2) * (1 - (p.1 : ℝ) + p.1 * p.2)⁻¹)
    {p | 0 < 1 - (p.1 : ℝ) + p.1 * p.2} :=
  ContinuousOn.sub (by fun_prop) (ContinuousOn.mul (by fun_prop)
    (ContinuousOn.inv₀ (by fun_prop) fun _ h => ne_of_gt h))

lemma isFamily_stretch : IsFamily stretch := by
  have e (S : Set ℝ) : {p : unitInterval × ℝ | stretch p.1 p.2 ∈ ((↑) '' S : Set (OnePoint ℝ))} =
      {p : unitInterval × ℝ | 0 < 1 - (p.1 : ℝ) + p.1 * p.2 ∧
        (1 - p.1 / 2) * p.2 - (p.1 / 2) * (1 - (p.1 : ℝ) + p.1 * p.2)⁻¹ ∈ S} := by
    ext ⟨r, t⟩
    by_cases h : 0 < 1 - (r : ℝ) + r * t
    · simp [stretch_of_pos h, h]
    · simp [stretch_of_nonpos (not_lt.1 h), h]
  rw [isFamily_iff]
  refine ⟨fun U hU => ?_, fun K hK => ?_⟩
  · rw [e]
    exact continuousOn_stretch.isOpen_inter_preimage
      (isOpen_lt continuous_const (by fun_prop)) hU
  · obtain ⟨M, hM, hK'⟩ := hK.isBounded.exists_pos_norm_le
    set C : Set (unitInterval × ℝ) := (univ ×ˢ Icc (-(2 * M)) (2 * M + 1)) ∩
      ({p | 0 ≤ 1 - (p.1 : ℝ) + p.1 * p.2} ∩
        {p | |(1 - p.1 / 2) * p.2 * (1 - (p.1 : ℝ) + p.1 * p.2) - p.1 / 2| ≤
          M * (1 - (p.1 : ℝ) + p.1 * p.2)})
    have hC : IsCompact C := (isCompact_univ.prod isCompact_Icc).inter_right
      ((isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop)))
    have hC' : C ⊆ {p | 0 < 1 - (p.1 : ℝ) + p.1 * p.2} := by
      rintro ⟨r, t⟩ ⟨-, h1, h2⟩
      simp only [mem_ofPred_eq] at h1 h2 ⊢
      refine lt_of_le_of_ne h1 fun h3 => ?_
      rw [← h3, mul_zero, mul_zero, zero_sub, abs_neg, abs_nonpos_iff] at h2
      have h4 : (r : ℝ) = 0 := by linarith
      rw [h4] at h3
      norm_num at h3
    have h := (continuousOn_stretch.mono hC').preimage_isClosed_of_isClosed hC.isClosed hK.isClosed
    rw [e]
    convert hC.of_isClosed_subset h inter_subset_left using 1
    ext ⟨r, t⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    refine ⟨fun ⟨h1, h2⟩ => ⟨⟨⟨trivial, ?_⟩, h1.le, ?_⟩, h2⟩, fun ⟨h1, h2⟩ => ⟨hC' h1, h2⟩⟩
    · have h3 := abs_le.1 (hK' _ h2)
      have h4 := inv_pos.2 h1
      have h5 := mul_nonneg r.2.1 h4.le
      refine ⟨not_lt.1 fun h6 => ?_, not_lt.1 fun h6 => ?_⟩
      · nlinarith [mul_nonneg (sub_nonneg.2 r.2.2) (by linarith : 0 ≤ -t)]
      · have h7 : (1 - (r : ℝ) + r * t)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by nlinarith [mul_nonneg r.2.1 (by linarith : 0 ≤ t - 1)])
        nlinarith [mul_nonneg (sub_nonneg.2 r.2.2) (by linarith : 0 ≤ t), r.2.1, r.2.2,
          mul_le_one₀ r.2.2 h4.le h7]
    · have h3 := hK' _ h2
      have h4 : (1 - (r : ℝ) / 2) * t * (1 - (r : ℝ) + r * t) - r / 2 =
          ((1 - (r : ℝ) / 2) * t - r / 2 * (1 - (r : ℝ) + r * t)⁻¹) * (1 - (r : ℝ) + r * t) := by
        linear_combination (r / 2 : ℝ) * inv_mul_cancel₀ h1.ne'
      rw [mem_ofPred_eq, h4, abs_mul, abs_of_pos h1]
      exact mul_le_mul_of_nonneg_right h3 h1.le

/-- The reflection of the line. -/
def lineNeg : BasedMap ℝ ℝ := ofFun fun s => -s

lemma stretch_one_of_pos {t : ℝ} (h : 0 < t) : stretch 1 t = ((t - t⁻¹) / 2 : ℝ) := by
  rw [stretch_of_pos (by simpa using h)]
  refine congrArg OnePoint.some ?_
  simp only [Icc.coe_one, sub_self, zero_add, one_mul]
  ring

lemma stretch_one_of_nonpos {t : ℝ} (h : t ≤ 0) : stretch 1 t = ∞ :=
  stretch_of_nonpos (by simpa using h)

lemma neg_stretch_of_neg {t : ℝ} (h : t < 0) :
    (lineNeg * stretch 1 * lineNeg) t = ((t - t⁻¹) / 2 : ℝ) := by
  change lineNeg.extend (stretch 1 (-t)) = _
  rw [stretch_one_of_pos (neg_pos.2 h)]
  refine congrArg OnePoint.some ?_
  rw [inv_neg]
  ring

lemma neg_stretch_of_nonneg {t : ℝ} (h : 0 ≤ t) : (lineNeg * stretch 1 * lineNeg) t = ∞ := by
  change lineNeg.extend (stretch 1 (-t)) = _
  rw [stretch_one_of_nonpos (neg_nonpos.2 h)]
  rfl

lemma stretch_disj : Disj (stretch 1) (lineNeg * stretch 1 * lineNeg) := fun t =>
  (le_total t 0).imp stretch_one_of_nonpos neg_stretch_of_nonneg

lemma ratio_eq : ratio = (stretch 1).union (lineNeg * stretch 1 * lineNeg) :=
  BasedMap.ext fun t => by
    rcases lt_trichotomy t 0 with h | rfl | h
    · rw [union_of_left (stretch_one_of_nonpos h.le), neg_stretch_of_neg h, ratio_of_ne h.ne]
    · rw [union_of_left (stretch_one_of_nonpos le_rfl), neg_stretch_of_nonneg le_rfl, ratio_zero]
    · rw [union_of_right (neg_stretch_of_nonneg h.le), stretch_one_of_pos h, ratio_of_ne h.ne']

lemma lineNeg_mul_lineNeg : lineNeg * lineNeg = 1 :=
  BasedMap.ext fun t => congrArg OnePoint.some (neg_neg t)

variable {g : Bool}

lemma htp_stretch : Htp g 0 (first trivDir (stretch 1)) 1 :=
  Htp.symm ⟨fun r => first trivDir (stretch r), isStable_first isFamily_stretch,
    (congrArg (first trivDir) stretch_zero).trans (map_one _), rfl⟩

lemma htp_neg_stretch : Htp g 0 (first trivDir (lineNeg * stretch 1 * lineNeg)) 1 := by
  have h : IsFamily fun _ : unitInterval => lineNeg :=
    isFamily_const (continuous_extend_ofFun continuous_neg continuous_neg neg_neg)
  refine Htp.symm ⟨fun r => first trivDir (lineNeg * stretch r * lineNeg),
    isStable_first ((h.comp isFamily_stretch).comp h), ?_, rfl⟩
  change first trivDir (lineNeg * stretch 0 * lineNeg) = 1
  rw [stretch_zero, mul_one, lineNeg_mul_lineNeg, map_one]

namespace Stem

/-- The sum of two classes can be formed along any two disjoint maps of the line that are homotopic
to the identity. -/
lemma add_eq_addAlong {d : ℤ × ℤ} {p q : BasedMap ℝ ℝ} (hp : Htp g 0 (first trivDir p) 1)
    (hq : Htp g 0 (first trivDir q) 1) (h : Disj p q) (x y : Stem g d) :
    x + y = addAlong hp.left hq.left (first_disj trivDir h) x y := by
  have h1 : Htp g 0 (tail (unit false) pinch₁) 1 := by simpa using htp_pinch₁.tail (unit false)
  have h2 : Htp g 0 (tail (unit false) pinch₂) 1 := by simpa using htp_pinch₂.tail (unit false)
  have hc (k : BasedMap ℝ ℝ) (G : BasedMap Coordinates Coordinates) :
      first trivDir k * tail (unit false) G = tail (unit false) G * first trivDir k := by
    rw [tail_unit]
    exact first_comm_shift trivDir G k
  exact (addAlong_eq htp_pinch₁ htp_pinch₂ pinch_disj' h1 h2 (shift_disj pinch_disj') (hc _ _)
    (hc _ _) (hc _ _) (hc _ _) x y).trans (addAlong_eq hp hq (first_disj trivDir h) h1 h2
      (shift_disj pinch_disj') (hc _ _) (hc _ _) (hc _ _) (hc _ _) x y).symm

/-- The map `t ↦ (t - 1 / t) / 2` has degree two. -/
theorem one_add_one (h : IsStableMap g 0 (first trivDir ratio)) :
    one g rfl + one g rfl = mk (first trivDir ratio) h := by
  rw [add_eq_addAlong htp_stretch htp_neg_stretch stretch_disj]
  refine mk_congr ?_
  rw [ratio_eq, first_union trivDir stretch_disj]
  exact congrArg₂ BasedMap.union (one_mul _) (one_mul _)

end Stem

end ComplementaryLemmas.EquivariantStems
