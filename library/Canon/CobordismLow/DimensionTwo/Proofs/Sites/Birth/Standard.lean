import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Normal

/-!
# Cubics become the standard cubic

The cubic at the end of the path of a straight fold with two critical points is carried on to the
standard cubic: its critical points move linearly to `-1` and `1`, its critical values to `1` and
`-1`, the intervals of the last time linearly to those of the long box below or above, and those of
the first time follow the crossings of the levels moving linearly to `-9` and `9`.  All folds on the
way are straight, at the end the intervals are those of the long box, and the path is natural in
the parameters.

## Main definitions

* `CobordismLow.Sites.IsStraightFold.standardProfile`, `standardLower`, `standardUpper`,
  `standardGrid`: the path.

## Main results

* `CobordismLow.Sites.IsStraightFold.isStraightFold_standard`: the path is straight.
* `CobordismLow.Sites.IsStraightFold.standardProfile_zero`, `standardGrid_zero`: it starts at the
  cubic.
* `CobordismLow.Sites.IsStraightFold.standardProfile_one`, `standardGrid_one`: it ends at the long
  box.
* `CobordismLow.Sites.IsStraightFold.normalGrid_comap`, `standard_comap`: naturality.
-/

open Set Filter Canon Canon.Bordism
open AffineMap
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismLow.Sites

/-- The standard cubic is the cubic with critical points `-1`, `1` and values `1`, `-1`. -/
theorem birthCubic_standard (X : ℝ) : birthCubic (-1) 1 1 (-1) X = pairProfile 0 X := by
  simp only [birthCubic, pairProfile]
  ring

namespace IsStraightFold

variable {P : Type} [TopologicalSpace P] {k : Fin 2 → ℕ} {D : MovingGrid P k} {μ : ℝ × P → ℝ}
  {p q : C(P, ℝ)} (h : IsStraightFold D μ p q) (h2 : HasTwoCriticalPoints μ p q)
include h h2

/-- The first critical point on the way. -/
def standardLeft (r : P × I) : ℝ := lineMap (h.lowerCritical h2 r.1) (-1) (r.2 : ℝ)

/-- The second critical point on the way. -/
def standardRight (r : P × I) : ℝ := lineMap (h.upperCritical h2 r.1) 1 (r.2 : ℝ)

/-- The value at the first critical point on the way. -/
def standardTop (r : P × I) : ℝ := lineMap (μ (h.lowerCritical h2 r.1, r.1)) 1 (r.2 : ℝ)

/-- The value at the second critical point on the way. -/
def standardBottom (r : P × I) : ℝ := lineMap (μ (h.upperCritical h2 r.1, r.1)) (-1) (r.2 : ℝ)

/-- The cubics on the way to the standard one. -/
def standardProfile (z : ℝ × P × I) : ℝ :=
  birthCubic (h.standardLeft h2 z.2) (h.standardRight h2 z.2) (h.standardTop h2 z.2)
    (h.standardBottom h2 z.2) z.1

/-- The values at the critical points are distinct, with the levels of the ends beyond them. -/
theorem values_lt (s : P) :
    μ (p s, s) < μ (h.upperCritical h2 s, s) ∧
      μ (h.upperCritical h2 s, s) < μ (h.lowerCritical h2 s, s) ∧
      μ (h.lowerCritical h2 s, s) < μ (q s, s) := by
  obtain ⟨hp, hc, hq, f₁, f₂⟩ := h.critical_spec h2 s
  exact ⟨(h.left s _ (h.inside s).1 le_rfl).1.trans_lt
      (h.window s _ ⟨(hp.trans hc).le, hq.le⟩ f₂).1,
    value_lt_value (h.contDiff s) (h.third s) hc f₁ f₂,
    (h.window s _ ⟨hp.le, (hc.trans hq).le⟩ f₁).2.trans_le
      (h.right s _ le_rfl (h.inside s).2.2).1⟩

/-- The critical points stay in their order. -/
theorem standardLeft_lt (r : P × I) : h.standardLeft h2 r < h.standardRight h2 r :=
  lineMap_strict_mono_endpoints (h.critical_spec h2 r.1).2.1 (by norm_num) r.2.2.1 r.2.2.2

/-- Each cubic on the way has the moving critical points and values. -/
theorem standardProfile_mem (r : P × I) : (fun x ↦ h.standardProfile h2 (x, r)) ∈
    {f : ℝ → ℝ | ContDiff ℝ 3 f ∧ (∀ x, 0 < iteratedDeriv 3 f x) ∧
      deriv f (h.standardLeft h2 r) = 0 ∧ deriv f (h.standardRight h2 r) = 0 ∧
      f (h.standardLeft h2 r) = h.standardTop h2 r ∧
      f (h.standardRight h2 r) = h.standardBottom h2 r} :=
  birthCubic_mem (h.standardLeft_lt h2 r)
    (lineMap_strict_mono_endpoints (h.values_lt h2 r.1).2.1 (by norm_num) r.2.2.1 r.2.2.2)

/-- The values at the critical points on the way. -/
theorem standardProfile_critical (r : P × I) :
    h.standardProfile h2 (h.standardLeft h2 r, r) = h.standardTop h2 r ∧
      h.standardProfile h2 (h.standardRight h2 r, r) = h.standardBottom h2 r :=
  (h.standardProfile_mem h2 r).2.2.2.2

/-- The way starts at the end of the path to the cubic. -/
theorem standardProfile_zero (X : ℝ) (s : P) :
    h.standardProfile h2 (X, s, 0) = h.normalProfile h2 (X, s, 1) := by
  simp [standardProfile, standardLeft, standardRight, standardTop, standardBottom,
    Icc.coe_zero, lineMap_apply_zero, h.normalProfile_one h2]

/-- The way ends at the standard cubic. -/
theorem standardProfile_one (X : ℝ) (s : P) :
    h.standardProfile h2 (X, s, 1) = pairProfile 0 X := by
  simp [standardProfile, standardLeft, standardRight, standardTop, standardBottom,
    Icc.coe_one, lineMap_apply_one, birthCubic_standard]

/-- The cubics on the way are smooth along fibres. -/
theorem isSmoothAlongFibres_standardProfile :
    IsSmoothAlongFibres (h.standardProfile h2) univ := by
  have hμ : Continuous μ := continuousOn_univ.1 h.smooth.continuousOn
  have hl := h.continuous_lowerCritical h2
  have hu := h.continuous_upperCritical h2
  have hc₁ : Continuous (h.standardLeft h2) :=
    Continuous.lineMap (hl.comp continuous_fst) continuous_const
      (continuous_subtype_val.comp continuous_snd)
  have hc₂ : Continuous (h.standardRight h2) :=
    Continuous.lineMap (hu.comp continuous_fst) continuous_const
      (continuous_subtype_val.comp continuous_snd)
  have hv₁ : Continuous (h.standardTop h2) :=
    Continuous.lineMap (hμ.comp ((hl.comp continuous_fst).prodMk continuous_fst))
      continuous_const (continuous_subtype_val.comp continuous_snd)
  have hv₂ : Continuous (h.standardBottom h2) :=
    Continuous.lineMap (hμ.comp ((hu.comp continuous_fst).prodMk continuous_fst))
      continuous_const (continuous_subtype_val.comp continuous_snd)
  have hd : ∀ r, h.standardRight h2 r - h.standardLeft h2 r ≠ 0 := fun r ↦
    (sub_pos.2 (h.standardLeft_lt h2 r)).ne'
  let φ : P × I → ℝ × ℝ × ℝ × ℝ := fun r ↦
    ((h.standardTop h2 r + h.standardBottom h2 r) / 2,
      (h.standardTop h2 r - h.standardBottom h2 r) / 4,
      2 / (h.standardRight h2 r - h.standardLeft h2 r),
      -(h.standardLeft h2 r + h.standardRight h2 r) /
        (h.standardRight h2 r - h.standardLeft h2 r))
  have hφ : Continuous φ := by fun_prop (disch := exact hd)
  refine (IsSmoothAlongFibres.of_contDiff_param
    (g := fun w : ℝ × (ℝ × ℝ × ℝ × ℝ) ↦
      w.2.1 + w.2.2.1 * ((w.2.2.2.1 * w.1 + w.2.2.2.2) ^ 3 - 3 * (w.2.2.2.1 * w.1 + w.2.2.2.2)))
    (by fun_prop) hφ univ).congr isOpen_univ fun z _ ↦ ?_
  simp only [standardProfile, birthCubic, φ]
  field_simp [hd z.2]
  ring

/-- The level of the lower crossing on the way is taken once, left of the critical points. -/
theorem exists_standardLower (r : P × I) : ∃ x, x < h.standardLeft h2 r ∧
    h.standardProfile h2 (x, r) = lineMap (μ (p r.1, r.1)) (-9) (r.2 : ℝ) ∧
      ∀ y, h.standardProfile h2 (y, r) = lineMap (μ (p r.1, r.1)) (-9) (r.2 : ℝ) → y = x := by
  obtain ⟨hf, h3, e₁, e₂, -, -⟩ := h.standardProfile_mem h2 r
  refine existsUnique_level_lt hf h3 (h.standardLeft_lt h2 r) e₁ e₂ ?_
  rw [(h.standardProfile_critical h2 r).2]
  exact lineMap_strict_mono_endpoints (h.values_lt h2 r.1).1 (by norm_num) r.2.2.1 r.2.2.2

/-- The level of the upper crossing on the way is taken once, right of the critical points. -/
theorem exists_standardUpper (r : P × I) : ∃ x, h.standardRight h2 r < x ∧
    h.standardProfile h2 (x, r) = lineMap (μ (q r.1, r.1)) 9 (r.2 : ℝ) ∧
      ∀ y, h.standardProfile h2 (y, r) = lineMap (μ (q r.1, r.1)) 9 (r.2 : ℝ) → y = x := by
  obtain ⟨hf, h3, e₁, e₂, -, -⟩ := h.standardProfile_mem h2 r
  refine existsUnique_level_gt hf h3 (h.standardLeft_lt h2 r) e₁ e₂ ?_
  rw [(h.standardProfile_critical h2 r).1]
  exact lineMap_strict_mono_endpoints (h.values_lt h2 r.1).2.2 (by norm_num) r.2.2.1 r.2.2.2

/-- The lower crossing on the way. -/
def standardLower (r : P × I) : ℝ := (h.exists_standardLower h2 r).choose

/-- The upper crossing on the way. -/
def standardUpper (r : P × I) : ℝ := (h.exists_standardUpper h2 r).choose

/-- The crossings on the way lie outside the critical points. -/
theorem standard_lt (r : P × I) : h.standardLower h2 r < h.standardLeft h2 r ∧
    h.standardRight h2 r < h.standardUpper h2 r :=
  ⟨(h.exists_standardLower h2 r).choose_spec.1, (h.exists_standardUpper h2 r).choose_spec.1⟩

/-- The crossings on the way are on their levels. -/
theorem standardProfile_crossing (r : P × I) :
    h.standardProfile h2 (h.standardLower h2 r, r) = lineMap (μ (p r.1, r.1)) (-9) (r.2 : ℝ) ∧
      h.standardProfile h2 (h.standardUpper h2 r, r) = lineMap (μ (q r.1, r.1)) 9 (r.2 : ℝ) :=
  ⟨(h.exists_standardLower h2 r).choose_spec.2.1, (h.exists_standardUpper h2 r).choose_spec.2.1⟩

/-- Points on the moving lower level are the lower crossing. -/
theorem eq_standardLower {r : P × I} {y : ℝ}
    (hy : h.standardProfile h2 (y, r) = lineMap (μ (p r.1, r.1)) (-9) (r.2 : ℝ)) :
    y = h.standardLower h2 r :=
  (h.exists_standardLower h2 r).choose_spec.2.2 y hy

/-- Points on the moving upper level are the upper crossing. -/
theorem eq_standardUpper {r : P × I} {y : ℝ}
    (hy : h.standardProfile h2 (y, r) = lineMap (μ (q r.1, r.1)) 9 (r.2 : ℝ)) :
    y = h.standardUpper h2 r :=
  (h.exists_standardUpper h2 r).choose_spec.2.2 y hy

/-- The way starts at the crossings of the cubic. -/
theorem standardCrossing_zero (s : P) :
    h.standardLower h2 (s, 0) = h.lowerCrossing h2 (s, 1) ∧
      h.standardUpper h2 (s, 0) = h.upperCrossing h2 (s, 1) :=
  ⟨(h.eq_standardLower h2 (by rw [h.standardProfile_zero h2, Icc.coe_zero, lineMap_apply_zero,
      (h.normalProfile_crossing h2 (s, 1)).1])).symm,
    (h.eq_standardUpper h2 (by rw [h.standardProfile_zero h2, Icc.coe_zero, lineMap_apply_zero,
      (h.normalProfile_crossing h2 (s, 1)).2])).symm⟩

/-- The way ends at the crossings `-3` and `3`. -/
theorem standardCrossing_one (s : P) :
    h.standardLower h2 (s, 1) = -3 ∧ h.standardUpper h2 (s, 1) = 3 :=
  ⟨(h.eq_standardLower h2 (by
      rw [h.standardProfile_one h2, Icc.coe_one, lineMap_apply_one, pairProfile]; norm_num)).symm,
    (h.eq_standardUpper h2 (by
      rw [h.standardProfile_one h2, Icc.coe_one, lineMap_apply_one, pairProfile]; norm_num)).symm⟩

/-- The lower crossing on the way moves continuously. -/
theorem continuous_standardLower : Continuous (h.standardLower h2) := by
  have hμ : Continuous μ := continuousOn_univ.1 h.smooth.continuousOn
  refine continuous_of_global_sign_change
    (F := fun z ↦ h.standardProfile h2 z - lineMap (μ (p z.2.1, z.2.1)) (-9) (z.2.2 : ℝ))
    ((continuousOn_univ.1 (h.isSmoothAlongFibres_standardProfile h2).continuousOn).sub
      (Continuous.lineMap (by fun_prop) continuous_const (by fun_prop)))
    (fun r x hx ↦ ?_) fun r x hx ↦ ?_
  · obtain ⟨hf, h3, e₁, e₂, -, -⟩ := h.standardProfile_mem h2 r
    exact sub_neg.2 (((strictMonoOn_Iic_critical hf h3 (h.standardLeft_lt h2 r) e₁ e₂)
      (mem_Iic.2 (hx.trans (h.standard_lt h2 r).1).le) (mem_Iic.2 (h.standard_lt h2 r).1.le)
        hx).trans_eq (h.standardProfile_crossing h2 r).1)
  · obtain ⟨hf, h3, e₁, e₂, -, -⟩ := h.standardProfile_mem h2 r
    refine sub_pos.2 (not_le.1 fun hle ↦ ?_)
    obtain ⟨y, hy, ey⟩ := intermediate_value_uIcc hf.continuous.continuousOn
      (show lineMap (μ (p r.1, r.1)) (-9) (r.2 : ℝ) ∈ uIcc (h.standardProfile h2 (x, r))
          (h.standardProfile h2 (h.standardRight h2 r, r)) from Icc_subset_uIcc ⟨hle, by
        rw [(h.standardProfile_critical h2 r).2]
        exact (lineMap_strict_mono_endpoints (h.values_lt h2 r.1).1
          (by norm_num) r.2.2.1 r.2.2.2).le⟩)
    exact (lt_min hx ((h.standard_lt h2 r).1.trans (h.standardLeft_lt h2 r))).not_ge
      (hy.1.trans (h.eq_standardLower h2 ey).le)

/-- The upper crossing on the way moves continuously. -/
theorem continuous_standardUpper : Continuous (h.standardUpper h2) := by
  have hμ : Continuous μ := continuousOn_univ.1 h.smooth.continuousOn
  refine continuous_of_global_sign_change
    (F := fun z ↦ h.standardProfile h2 z - lineMap (μ (q z.2.1, z.2.1)) 9 (z.2.2 : ℝ))
    ((continuousOn_univ.1 (h.isSmoothAlongFibres_standardProfile h2).continuousOn).sub
      (Continuous.lineMap (by fun_prop) continuous_const (by fun_prop)))
    (fun r x hx ↦ ?_) fun r x hx ↦ ?_
  · obtain ⟨hf, h3, e₁, e₂, -, -⟩ := h.standardProfile_mem h2 r
    refine sub_neg.2 (not_le.1 fun hle ↦ ?_)
    obtain ⟨y, hy, ey⟩ := intermediate_value_uIcc hf.continuous.continuousOn
      (show lineMap (μ (q r.1, r.1)) 9 (r.2 : ℝ) ∈ uIcc (h.standardProfile h2 (x, r))
          (h.standardProfile h2 (h.standardLeft h2 r, r)) from Icc_subset_uIcc' ⟨by
        rw [(h.standardProfile_critical h2 r).1]
        exact (lineMap_strict_mono_endpoints (h.values_lt h2 r.1).2.2
          (by norm_num) r.2.2.1 r.2.2.2).le, hle⟩)
    exact (max_lt hx ((h.standardLeft_lt h2 r).trans (h.standard_lt h2 r).2)).not_ge
      ((h.eq_standardUpper h2 ey).ge.trans hy.2)
  · obtain ⟨hf, h3, e₁, e₂, -, -⟩ := h.standardProfile_mem h2 r
    exact sub_pos.2 ((h.standardProfile_crossing h2 r).2.symm.trans_lt
      ((strictMonoOn_Ici_critical hf h3 (h.standardLeft_lt h2 r) e₁ e₂) (mem_Ici.2
        (h.standard_lt h2 r).2.le)
        (mem_Ici.2 ((h.standard_lt h2 r).2.trans hx).le) hx))

/-- An interval of the last time lies below both critical values or above both. -/
theorem below_or_above (j : Fin (k 1 + 1)) (s : P) :
    D.hi 1 j s < μ (h.upperCritical h2 s, s) ∨ μ (h.lowerCritical h2 s, s) < D.lo 1 j s := by
  obtain ⟨hp, hc, hq, f₁, f₂⟩ := h.critical_spec h2 s
  have hd := disjoint_Icc_criticalValues (h.contDiff s) (h.third s)
    (L := Icc (D.lo 1 j s) (D.hi 1 j s)) hc.le f₁ f₂
    (show Icc _ _ ⊆ Icc (p s) (q s) from Icc_subset_Icc hp.le hq.le)
    fun v hv Y hY hY' ↦ h.rise s Y hY j (hY'.symm ▸ hv)
  by_contra! hne
  have hd' := Set.disjoint_left.1 hd
  exact @hd' (max (D.lo 1 j s) (μ (h.upperCritical h2 s, s)))
    ⟨le_max_left _ _, max_le (D.lo_lt_hi 1 j s).le hne.1⟩
    ⟨le_max_right _ _, max_le hne.2 (h.values_lt h2 s).2.1.le⟩

/-- A choice by the side of an interval of the last time moves continuously. -/
theorem continuous_side (j : Fin (k 1 + 1)) (a a' : ℝ) : Continuous fun z : P × I ↦
    if D.hi 1 j z.1 < μ (h.upperCritical h2 z.1, z.1) then a else a' := by
  have hμ : Continuous μ := continuousOn_univ.1 h.smooth.continuousOn
  have hl := h.continuous_lowerCritical h2
  have hu := h.continuous_upperCritical h2
  have hclopen : IsClopen {z : P × I | D.hi 1 j z.1 < μ (h.upperCritical h2 z.1, z.1)} := by
    refine ⟨?_, isOpen_lt (by fun_prop) (by fun_prop)⟩
    rw [← isOpen_compl_iff, show {z : P × I | D.hi 1 j z.1 < μ (h.upperCritical h2 z.1, z.1)}ᶜ =
      {z | μ (h.lowerCritical h2 z.1, z.1) < D.lo 1 j z.1} from Set.ext fun z ↦
        ⟨fun hn ↦ (h.below_or_above h2 j z.1).resolve_left hn, fun hlt hn ↦
          ((D.lo_lt_hi 1 j z.1).trans hn).not_gt
            ((h.values_lt h2 z.1).2.1.trans hlt)⟩]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  exact Continuous.if (fun z hz ↦ by simp [hclopen.frontier_eq] at hz) continuous_const
    continuous_const

/-- The intervals on the way: those of the first time follow the crossings with linearly moving
offsets, those of the last time move linearly. -/
def standardEnds (r : Fin 2) (j : Fin (k r + 1)) : C(P × I, ℝ) × C(P × I, ℝ) :=
  if hr : r = 0 then
    (⟨fun z ↦ if D.hi r j z.1 ≤ p z.1
        then h.standardLower h2 z + lineMap (D.lo r j z.1 - p z.1) (-1) (z.2 : ℝ)
        else h.standardUpper h2 z + lineMap (D.lo r j z.1 - q z.1) 0 (z.2 : ℝ), by
      subst hr
      exact h.continuous_left_right j
        ((h.continuous_standardLower h2).add (Continuous.lineMap (by fun_prop)
          continuous_const (continuous_subtype_val.comp continuous_snd)))
        ((h.continuous_standardUpper h2).add (Continuous.lineMap (by fun_prop)
          continuous_const (continuous_subtype_val.comp continuous_snd)))⟩,
      ⟨fun z ↦ if D.hi r j z.1 ≤ p z.1
        then h.standardLower h2 z + lineMap (D.hi r j z.1 - p z.1) 0 (z.2 : ℝ)
        else h.standardUpper h2 z + lineMap (D.hi r j z.1 - q z.1) 1 (z.2 : ℝ), by
      subst hr
      exact h.continuous_left_right j
        ((h.continuous_standardLower h2).add (Continuous.lineMap (by fun_prop)
          continuous_const (continuous_subtype_val.comp continuous_snd)))
        ((h.continuous_standardUpper h2).add (Continuous.lineMap (by fun_prop)
          continuous_const (continuous_subtype_val.comp continuous_snd)))⟩)
  else
    (⟨fun z ↦ lineMap (D.lo r j z.1) (if D.hi r j z.1 < μ
            (h.upperCritical h2 z.1, z.1) then -3 else 2) (z.2 : ℝ), by
      obtain rfl : r = 1 := by omega
      exact Continuous.lineMap (by fun_prop) (h.continuous_side h2 j (-3) 2)
        (continuous_subtype_val.comp continuous_snd)⟩,
      ⟨fun z ↦ lineMap (D.hi r j z.1) (if D.hi r j z.1 < μ
        (h.upperCritical h2 z.1, z.1) then -2 else 3) (z.2 : ℝ), by
      obtain rfl : r = 1 := by omega
      exact Continuous.lineMap (by fun_prop) (h.continuous_side h2 j (-2) 3)
        (continuous_subtype_val.comp continuous_snd)⟩)

/-- The ends of the intervals of the first time on the way. -/
theorem standardEnds_first (j : Fin (k 0 + 1)) (z : P × I) :
    (h.standardEnds h2 0 j).1 z = (if D.hi 0 j z.1 ≤ p z.1
        then h.standardLower h2 z + lineMap (D.lo 0 j z.1 - p z.1) (-1) (z.2 : ℝ)
        else h.standardUpper h2 z + lineMap (D.lo 0 j z.1 - q z.1) 0 (z.2 : ℝ)) ∧
      (h.standardEnds h2 0 j).2 z = (if D.hi 0 j z.1 ≤ p z.1
        then h.standardLower h2 z + lineMap (D.hi 0 j z.1 - p z.1) 0 (z.2 : ℝ)
        else h.standardUpper h2 z + lineMap (D.hi 0 j z.1 - q z.1) 1 (z.2 : ℝ)) :=
  ⟨rfl, rfl⟩

/-- The ends of the intervals of the last time on the way. -/
theorem standardEnds_last (j : Fin (k 1 + 1)) (z : P × I) :
    (h.standardEnds h2 1 j).1 z = lineMap (D.lo 1 j z.1) (if D.hi 1 j z.1 < μ
      (h.upperCritical h2 z.1, z.1) then -3 else 2) (z.2 : ℝ) ∧
      (h.standardEnds h2 1 j).2 z = lineMap (D.hi 1 j z.1) (if D.hi 1 j z.1 < μ
        (h.upperCritical h2 z.1, z.1) then -2 else 3) (z.2 : ℝ) :=
  ⟨rfl, rfl⟩

/-- The grid on the way. -/
def standardGrid : MovingGrid (P × I) k where
  lo r j := (h.standardEnds h2 r j).1
  hi r j := (h.standardEnds h2 r j).2
  lo_lt_hi r j z := by
    rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · have hlt := D.lo_lt_hi 0 j z.1
      rw [(h.standardEnds_first h2 j z).1, (h.standardEnds_first h2 j z).2]
      split_ifs <;>
        exact add_lt_add_of_le_of_lt le_rfl (lineMap_strict_mono_endpoints (by linarith)
          (by norm_num) z.2.2.1 z.2.2.2)
    · have hlt := D.lo_lt_hi 1 j z.1
      rw [(h.standardEnds_last h2 j z).1, (h.standardEnds_last h2 j z).2]
      exact lineMap_strict_mono_endpoints hlt (by split_ifs <;> norm_num) z.2.2.1 z.2.2.2
  monotone_lo r z i j hij := by
    rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · have hlo := D.monotone_lo 0 z.1 hij
      have hhi := D.monotone_hi 0 z.1 hij
      simp only [(h.standardEnds_first h2 _ z).1]
      split_ifs with hi' hj'
      · exact add_le_add le_rfl (lineMap_mono_endpoints (by linarith) le_rfl z.2.2.1 z.2.2.2)
      · have h₀ : lineMap (D.lo 0 i z.1 - p z.1) (-1) (z.2 : ℝ) ≤ lineMap 0 0 (z.2 : ℝ) :=
          lineMap_mono_endpoints (by linarith [D.lo_lt_hi 0 i z.1]) (by norm_num) z.2.2.1 z.2.2.2
        have h₁ : lineMap 0 0 (z.2 : ℝ) ≤ lineMap (D.lo 0 j z.1 - q z.1) 0 (z.2 : ℝ) :=
          lineMap_mono_endpoints
            (by linarith [(h.first z.1 j).resolve_left hj']) le_rfl z.2.2.1 z.2.2.2
        linarith [(h.standard_lt h2 z).1, (h.standard_lt h2 z).2, h.standardLeft_lt h2 z]
      · exact absurd (hhi.trans ‹_›) hi'
      · exact add_le_add le_rfl (lineMap_mono_endpoints (by linarith) le_rfl z.2.2.1 z.2.2.2)
    · have hhi := D.monotone_hi 1 z.1 hij
      simp only [(h.standardEnds_last h2 _ z).1]
      refine lineMap_mono_endpoints (D.monotone_lo 1 z.1 hij) ?_ z.2.2.1 z.2.2.2
      split_ifs with hi' hj' <;> first
      | (norm_num; done)
      | exact absurd (lt_of_le_of_lt hhi ‹_›) hi'
  monotone_hi r z i j hij := by
    rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · have hlo := D.monotone_lo 0 z.1 hij
      have hhi := D.monotone_hi 0 z.1 hij
      simp only [(h.standardEnds_first h2 _ z).2]
      split_ifs with hi' hj'
      · exact add_le_add le_rfl (lineMap_mono_endpoints (by linarith) le_rfl z.2.2.1 z.2.2.2)
      · have h₀ : lineMap (D.hi 0 i z.1 - p z.1) 0 (z.2 : ℝ) ≤ lineMap 0 0 (z.2 : ℝ) :=
          lineMap_mono_endpoints (by linarith) le_rfl z.2.2.1 z.2.2.2
        have h₁ : lineMap 0 0 (z.2 : ℝ) ≤ lineMap (D.hi 0 j z.1 - q z.1) 1 (z.2 : ℝ) :=
          lineMap_mono_endpoints
            (by linarith [(h.first z.1 j).resolve_left hj', D.lo_lt_hi 0 j z.1])
            (by norm_num) z.2.2.1 z.2.2.2
        linarith [(h.standard_lt h2 z).1, (h.standard_lt h2 z).2, h.standardLeft_lt h2 z]
      · exact absurd (hhi.trans ‹_›) hi'
      · exact add_le_add le_rfl (lineMap_mono_endpoints (by linarith) le_rfl z.2.2.1 z.2.2.2)
    · have hhi := D.monotone_hi 1 z.1 hij
      simp only [(h.standardEnds_last h2 _ z).2]
      refine lineMap_mono_endpoints hhi ?_ z.2.2.1 z.2.2.2
      split_ifs with hi' hj' <;> first
      | (norm_num; done)
      | exact absurd (lt_of_le_of_lt hhi ‹_›) hi'

/-- The way starts at the intervals of the path to the cubic. -/
theorem standardGrid_zero (r : Fin 2) (j : Fin (k r + 1)) (s : P) :
    (h.standardGrid h2).lo r j (s, 0) = (h.normalGrid h2).lo r j (s, 1) ∧
      (h.standardGrid h2).hi r j (s, 0) = (h.normalGrid h2).hi r j (s, 1) := by
  simp only [standardGrid, normalGrid, ContinuousMap.add_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]
  rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
  · rw [(h.standardEnds_first h2 j (s, 0)).1, (h.standardEnds_first h2 j (s, 0)).2,
      h.normalShift_zero_apply h2]
    simp only [Icc.coe_zero, lineMap_apply_zero, (h.standardCrossing_zero h2 s).1,
      (h.standardCrossing_zero h2 s).2]
    split_ifs <;> constructor <;> ring
  · simp [(h.standardEnds_last h2 j (s, 0)).1, (h.standardEnds_last h2 j (s, 0)).2,
      h.normalShift_one_apply h2, Icc.coe_zero, lineMap_apply_zero]

/-- **The way ends at the long box**, read along the sides of the intervals. -/
theorem standardGrid_one (θ : ∀ r, Fin (k r + 1) →o Fin ((Local.unitIndex r).len + 1)) (s : P)
    (h₀ : ∀ j, θ 0 j = 1 ↔ q s ≤ D.lo 0 j s)
    (h₁ : ∀ j, θ 1 j = 1 ↔ μ (h.lowerCritical h2 s, s) < D.lo 1 j s)
    (r : Fin 2) (j : Fin (k r + 1)) :
    (h.standardGrid h2).lo r j (s, 1) = ((longGrid P).reindex θ).lo r j s ∧
      (h.standardGrid h2).hi r j (s, 1) = ((longGrid P).reindex θ).hi r j s := by
  simp only [standardGrid]
  rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
  · rw [(h.standardEnds_first h2 j (s, 1)).1, (h.standardEnds_first h2 j (s, 1)).2]
    simp only [Icc.coe_one, lineMap_apply_one, (h.standardCrossing_one h2 s).1,
      (h.standardCrossing_one h2 s).2,
      h.left_iff_not_right, ← h₀ j]
    change _ = (![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) ((![0, 3] : Fin 2 → Fin 4) (θ 0 j)) ∧
      _ = (![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) ((![0, 3] : Fin 2 → Fin 4) (θ 0 j))
    generalize θ 0 j = e
    change Fin 2 at e
    fin_cases e
    · norm_num
    · exact ⟨by simp, by simp; norm_num⟩
  · rw [(h.standardEnds_last h2 j (s, 1)).1, (h.standardEnds_last h2 j (s, 1)).2]
    have e : D.hi 1 j s < μ (h.upperCritical h2 s, s) ↔ ¬ θ 1 j = 1 := by
      rw [h₁ j]
      exact ⟨fun hb ha ↦ ((D.lo_lt_hi 1 j s).trans hb).not_gt ((h.values_lt h2 s).2.1.trans ha),
        (h.below_or_above h2 j s).resolve_right⟩
    simp only [Icc.coe_one, lineMap_apply_one, e]
    change _ = (![-3, 1 / 16, 2] : Fin 3 → ℝ) ((![0, 2] : Fin 2 → Fin 3) (θ 1 j)) ∧
      _ = (![-2, 1 / 8, 3] : Fin 3 → ℝ) ((![0, 2] : Fin 2 → Fin 3) (θ 1 j))
    generalize θ 1 j = e
    change Fin 2 at e
    fin_cases e
    · norm_num
    · exact ⟨by simp, by simp⟩

/-- **The way to the standard cubic is straight.** -/
theorem isStraightFold_standard : IsStraightFold (h.standardGrid h2) (h.standardProfile h2)
    ⟨h.standardLower h2, h.continuous_standardLower h2⟩
    ⟨h.standardUpper h2, h.continuous_standardUpper h2⟩ := by
  refine isStraightFold_of_criticalPoints (h.isSmoothAlongFibres_standardProfile h2)
    (fun z ↦ (h.standardProfile_mem h2 z).2.1) (fun z ↦ ?_) (fun z j ↦ ?_)
    (c₁ := h.standardLeft h2) (c₂ := h.standardRight h2)
    (fun z ↦ ⟨(h.standard_lt h2 z).1, h.standardLeft_lt h2 z, (h.standard_lt h2 z).2⟩)
    (fun z ↦ (h.standardProfile_mem h2 z).2.2.1) (fun z ↦ (h.standardProfile_mem h2 z).2.2.2.1)
    (fun z ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_) fun z j ↦ ?_
  · have h₀ : D.hi 0 0 z.1 ≤ p z.1 := (h.first z.1 0).resolve_right fun hr ↦
      ((h.inside z.1).1.trans (h.lt z.1)).not_ge hr
    have h₁ : ¬ D.hi 0 (Fin.last _) z.1 ≤ p z.1 := fun hle ↦
      ((h.lt z.1).trans (h.inside z.1).2.2).not_ge hle
    simp only [standardGrid, ContinuousMap.coe_mk, (h.standardEnds_first h2 _ z).1,
      (h.standardEnds_first h2 _ z).2, if_pos h₀, if_neg h₁]
    constructor
    · exact add_lt_iff_neg_left.2 ((lineMap_strict_mono_endpoints (a' := (0 : ℝ)) (b' :=
        (0 : ℝ)) (by linarith [(h.inside z.1).1]) (by norm_num) z.2.2.1 z.2.2.2).trans_eq (by simp))
    · refine lt_add_of_pos_right _ (lt_of_eq_of_lt ?_ (lineMap_strict_mono_endpoints (a :=
        (0 : ℝ)) (b := (0 : ℝ)) (by linarith [(h.inside z.1).2.2]) (by norm_num) z.2.2.1 z.2.2.2))
      simp
  · simp only [standardGrid, ContinuousMap.coe_mk, (h.standardEnds_first h2 _ z).1,
      (h.standardEnds_first h2 _ z).2]
    split_ifs with hl
    · exact Or.inl (add_le_of_nonpos_right ((lineMap_mono_endpoints (a' := (0 : ℝ)) (b' :=
        (0 : ℝ)) (by linarith) le_rfl z.2.2.1 z.2.2.2).trans_eq (by simp)))
    · refine Or.inr (le_add_of_nonneg_right (le_of_eq_of_le ?_ (lineMap_mono_endpoints (a :=
        (0 : ℝ)) (b := (0 : ℝ))
        (by linarith [(h.first z.1 j).resolve_left hl]) le_rfl z.2.2.1 z.2.2.2)))
      simp
  · simp only [standardGrid, ContinuousMap.coe_mk, (h.standardEnds_last h2 _ z).1]
    exact (h.standardProfile_crossing h2 z).1.trans_le
      (lineMap_mono_endpoints (h.left z.1 _ (h.inside z.1).1 le_rfl).1
        (by split_ifs <;> norm_num) z.2.2.1 z.2.2.2)
  · simp only [standardGrid, ContinuousMap.coe_mk, (h.standardEnds_last h2 _ z).2]
    exact (lineMap_mono_endpoints (h.right z.1 _ le_rfl (h.inside z.1).2.2).1
      (by split_ifs <;> norm_num) z.2.2.1 z.2.2.2).trans_eq (h.standardProfile_crossing h2 z).2.symm
  · obtain ⟨hp, hc, hq, f₁, f₂⟩ := h.critical_spec h2 z.1
    have hlo := (h.window z.1 _ ⟨(hp.trans hc).le, hq.le⟩ f₂).1
    have hhi := (h.window z.1 _ ⟨hp.le, (hc.trans hq).le⟩ f₁).2
    have hb : D.hi 1 0 z.1 < μ (h.upperCritical h2 z.1, z.1) :=
      (h.below_or_above h2 0 z.1).resolve_right fun hlt ↦
        (hlo.trans (h.values_lt h2 z.1).2.1).not_gt hlt
    have hb' : ¬ D.hi 1 (Fin.last _) z.1 < μ (h.upperCritical h2 z.1, z.1) := fun hlt ↦
      (hhi.trans hlt).not_gt (h.values_lt h2 z.1).2.1
    simp only [standardGrid, (h.standardEnds_last h2 _ z).1,
      (h.standardEnds_last h2 _ z).2, (h.standardProfile_critical h2 z).1,
      (h.standardProfile_critical h2 z).2, standardTop, standardBottom, if_pos hb, if_neg hb']
    exact ⟨lineMap_strict_mono_endpoints hlo
      (by norm_num) z.2.2.1 z.2.2.2, lineMap_strict_mono_endpoints hhi
      (by norm_num) z.2.2.1 z.2.2.2⟩
  · simp only [standardGrid, (h.standardEnds_last h2 _ z).1, (h.standardEnds_last h2 _ z).2,
      (h.standardProfile_critical h2 z).1, (h.standardProfile_critical h2 z).2, standardTop,
      standardBottom]
    refine Set.disjoint_left.2 fun v hv hv' ↦ ?_
    rcases h.below_or_above h2 j z.1 with hlt | hlt
    · simp only [if_pos hlt] at hv
      exact ((lineMap_strict_mono_endpoints hlt (by norm_num :
        (-2 : ℝ) < -1) z.2.2.1 z.2.2.2).trans_le hv'.1).not_ge hv.2
    · have hn : ¬ D.hi 1 j z.1 < μ (h.upperCritical h2 z.1, z.1) := fun hb ↦
        ((D.lo_lt_hi 1 j z.1).trans hb).not_gt ((h.values_lt h2 z.1).2.1.trans hlt)
      simp only [if_neg hn] at hv
      exact (hv'.2.trans_lt (lineMap_strict_mono_endpoints hlt (by norm_num :
        (1 : ℝ) < 2) z.2.2.1 z.2.2.2)).not_ge hv.1

/-- The way keeps two critical points. -/
theorem hasTwoCriticalPoints_standard : HasTwoCriticalPoints (h.standardProfile h2)
    ⟨h.standardLower h2, h.continuous_standardLower h2⟩
    ⟨h.standardUpper h2, h.continuous_standardUpper h2⟩ := fun z ↦ by
  obtain ⟨hf, h3, e₁, e₂, -, -⟩ := h.standardProfile_mem h2 z
  obtain ⟨X, h₁, h₂⟩ := exists_between (h.standardLeft_lt h2 z)
  exact ⟨X, ⟨((h.standard_lt h2 z).1.trans h₁).le, (h₂.trans (h.standard_lt h2 z).2).le⟩,
    deriv_neg_of_mem_Ioo hf h3 (h.standardLeft_lt h2 z) e₁ e₂ ⟨h₁, h₂⟩⟩

section Naturality

variable {P' : Type} [TopologicalSpace P'] {D' : MovingGrid P' k} {μ' : ℝ × P' → ℝ}
  {p' q' : C(P', ℝ)} (h' : IsStraightFold D' μ' p' q') (h2' : HasTwoCriticalPoints μ' p' q')
  (φ : C(P', P)) (hμ : ∀ x s, μ' (x, s) = μ (x, φ s)) (hp : ∀ s, p' s = p (φ s))
  (hq : ∀ s, q' s = q (φ s))
include h' h2' hμ

/-- The critical points are natural in the parameters. -/
theorem critical_comap (s : P') : h'.lowerCritical h2' s = h.lowerCritical h2 (φ s) ∧
    h'.upperCritical h2' s = h.upperCritical h2 (φ s) := by
  obtain ⟨-, hc, -, e₁, e₂⟩ := h'.critical_spec h2' s
  simp only [hμ] at e₁ e₂
  exact h.eq_critical h2 hc e₁ e₂

variable (hlo : ∀ r j s, D'.lo r j s = D.lo r j (φ s))
  (hhi : ∀ r j s, D'.hi r j s = D.hi r j (φ s))
include hp hq hlo hhi

/-- The intervals of the path to the cubic are natural in the parameters. -/
theorem normalGrid_comap (z : P' × I) (r : Fin 2) (j : Fin (k r + 1)) :
    (h'.normalGrid h2').lo r j z = (h.normalGrid h2).lo r j (φ z.1, z.2) ∧
      (h'.normalGrid h2').hi r j z = (h.normalGrid h2).hi r j (φ z.1, z.2) := by
  obtain ⟨-, el, eu⟩ := h.normalProfile_comap h2 h' h2' φ hμ hp hq z
  have e : h'.normalShift h2' r j z = h.normalShift h2 r j (φ z.1, z.2) := by
    rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · simp only [h'.normalShift_zero_apply h2', h.normalShift_zero_apply h2, el, eu, hhi, hp, hq]
    · rw [h'.normalShift_one_apply h2', h.normalShift_one_apply h2]
  simp [normalGrid, e, hlo, hhi]

/-- The way to the standard cubic is natural in the parameters. -/
theorem standard_comap (z : P' × I) :
    (∀ X, h'.standardProfile h2' (X, z) = h.standardProfile h2 (X, φ z.1, z.2)) ∧
      h'.standardLower h2' z = h.standardLower h2 (φ z.1, z.2) ∧
      h'.standardUpper h2' z = h.standardUpper h2 (φ z.1, z.2) ∧
      ∀ r j, (h'.standardGrid h2').lo r j z = (h.standardGrid h2).lo r j (φ z.1, z.2) ∧
        (h'.standardGrid h2').hi r j z = (h.standardGrid h2).hi r j (φ z.1, z.2) := by
  obtain ⟨ea, eb⟩ := h.critical_comap h2 h' h2' φ hμ z.1
  have hprof : ∀ X, h'.standardProfile h2' (X, z) = h.standardProfile h2 (X, φ z.1, z.2) :=
    fun X ↦ by
      simp only [standardProfile, standardLeft, standardRight, standardTop, standardBottom, ea, eb,
        hμ]
  have el : h'.standardLower h2' z = h.standardLower h2 (φ z.1, z.2) := h.eq_standardLower h2 (by
    rw [← hprof, (h'.standardProfile_crossing h2' z).1, hμ, hp])
  have eu : h'.standardUpper h2' z = h.standardUpper h2 (φ z.1, z.2) := h.eq_standardUpper h2 (by
    rw [← hprof, (h'.standardProfile_crossing h2' z).2, hμ, hq])
  refine ⟨hprof, el, eu, fun r j ↦ ?_⟩
  simp only [standardGrid]
  rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
  · simp only [(h'.standardEnds_first h2' j z).1, (h'.standardEnds_first h2' j z).2,
      (h.standardEnds_first h2 j (φ z.1, z.2)).1, (h.standardEnds_first h2 j (φ z.1, z.2)).2,
      el, eu, hlo, hhi, hp, hq, and_self]
  · simp only [(h'.standardEnds_last h2' j z).1, (h'.standardEnds_last h2' j z).2,
      (h.standardEnds_last h2 j (φ z.1, z.2)).1, (h.standardEnds_last h2 j (φ z.1, z.2)).2,
      eb, hμ, hlo, hhi, and_self]

end Naturality

end IsStraightFold

end CobordismLow.Sites
