/-
Crossings and generators of a bordered diagram of genus two.
-/
import Canon.Lemmas.BorderedFloer.GenusTwo.Sheet

/-!
# Crossings on the sheet

Each of the two chords crosses the segments from zero to the branch points between its ends.  Two
crossings on different circles and different arcs are a generator.

## Main definitions

* `BorderedFloer.GenusTwo.cross`: the crossings of the segments.
* `BorderedFloer.GenusTwo.generator`: the generators.
-/

open Set Complex

noncomputable section

namespace BorderedFloer.GenusTwo

/-- The crossing of a chord with the segment from zero to a branch point. -/
def cross (j : Fin 2) (i : Fin 4) : ℂ :=
  (mark i.castSucc + I) / (1 - mark (betaEnds j).1 * mark (betaEnds j).2 +
    mark i.castSucc * (mark (betaEnds j).1 + mark (betaEnds j).2) : ℝ)

/-- The branch point is between the ends of the chord. -/
def IsBetween (j : Fin 2) (i : Fin 4) : Prop :=
  (betaEnds j).1 ≤ i.castSucc ∧ i.castSucc ≤ (betaEnds j).2

theorem tip_eq_div (j : Fin 5) : tip j = (mark j + I) / (1 + mark j ^ 2 : ℝ) := by
  obtain ⟨h1, h2⟩ := tip_re_im j
  refine Complex.ext ?_ ?_
  · rw [div_ofReal_re, h1]
    simp
  · rw [div_ofReal_im, h2]
    simp

variable {j : Fin 2} {i : Fin 4} (h : IsBetween j i)

include h

theorem le_denominator : 1 + mark i.castSucc ^ 2 ≤ 1 - mark (betaEnds j).1 * mark (betaEnds j).2 +
    mark i.castSucc * (mark (betaEnds j).1 + mark (betaEnds j).2) := by
  have h1 := strictMono_mark.monotone h.1
  have h2 := strictMono_mark.monotone h.2
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

theorem exists_cross_eq_mul : ∃ x ∈ Ioc (0 : ℝ) 1, cross j i = x * tip i.castSucc := by
  have h1 := le_denominator h
  have h0 : (0 : ℝ) < 1 + mark i.castSucc ^ 2 := by positivity
  refine ⟨_, ⟨div_pos h0 (h0.trans_le h1), (div_le_one (h0.trans_le h1)).2 h1⟩, ?_⟩
  have h2 : ((1 + mark i.castSucc ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
  rw [cross, tip_eq_div, ofReal_div]
  field_simp

theorem exists_cross_eq_add : ∃ y ∈ Icc (0 : ℝ) 1,
    cross j i = y * tip (betaEnds j).1 + (1 - y : ℝ) * tip (betaEnds j).2 := by
  have hD := le_denominator h
  rw [cross, tip_eq_div, tip_eq_div]
  have hab := strictMono_mark (betaEnds_lt j)
  have hac := strictMono_mark.monotone h.1
  have hcb := strictMono_mark.monotone h.2
  generalize mark (betaEnds j).1 = a, mark (betaEnds j).2 = b, mark i.castSucc = c at *
  have hD0 : 0 < 1 - a * b + c * (a + b) := lt_of_lt_of_le (by positivity) hD
  have hbD : 0 < (b - a) * (1 - a * b + c * (a + b)) := mul_pos (sub_pos.2 hab) hD0
  have e : 1 - (b - c) * (1 + a ^ 2) / ((b - a) * (1 - a * b + c * (a + b))) =
      (c - a) * (1 + b ^ 2) / ((b - a) * (1 - a * b + c * (a + b))) := by
    rw [eq_div_iff hbD.ne', sub_mul, div_mul_cancel₀ _ hbD.ne']
    ring
  refine ⟨(b - c) * (1 + a ^ 2) / ((b - a) * (1 - a * b + c * (a + b))),
    ⟨div_nonneg (mul_nonneg (sub_nonneg.2 hcb) (by positivity)) hbD.le, ?_⟩, ?_⟩
  · rw [← sub_nonneg, e]
    exact div_nonneg (mul_nonneg (sub_nonneg.2 hac) (by positivity)) hbD.le
  · rw [e]
    have h1 : ((1 + a ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have h2 : ((1 + b ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have h3 : ((b - a : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sub_pos.2 hab).ne'
    have h4 : ((1 - a * b + c * (a + b) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hD0.ne'
    rw [ofReal_div, ofReal_div, ofReal_mul (b - c), ofReal_mul (c - a), ofReal_mul (b - a)]
    field_simp
    push_cast
    ring

/-- The crossing lies on its arc and its circle only. -/
theorem sheet_cross_mem : sheet (cross j i) ∈ range (arc i) ∧ sheet (cross j i) ∈ range (beta j) ∧
    sheet (cross j i) ≠ puncture ∧ ∀ i', sheet (cross j i) ∈ range (arc i') → i' = i := by
  obtain ⟨x, hx, e⟩ := exists_cross_eq_mul h
  have h1 : sheet (cross j i) ∈ range (arc i) :=
    (mem_arc_iff (sheetRoot_sq _)).2 ⟨x, Ioc_subset_Icc_self hx, e⟩
  have h3 : sheet (cross j i) ≠ puncture := fun h0 => by
    rw [← sheet_zero, sheet_injective.eq_iff, e] at h0
    exact mul_ne_zero (ofReal_ne_zero.2 hx.1.ne') (tip_ne_zero _) h0
  exact ⟨h1, (mem_beta_iff (sheetRoot_sq _)).2 (exists_cross_eq_add h), h3, fun i' h' =>
    by_contra fun hne => h3 ((range_arc_inter hne).le ⟨h', h1⟩)⟩

omit h

/-- Both circles cross the second arc. -/
theorem range_beta_inter_arc_nonempty (j : Fin 2) : (range (beta j) ∩ range (arc 1)).Nonempty := by
  have h : IsBetween j 1 := by fin_cases j <;> exact ⟨by decide, by decide⟩
  exact ⟨_, (sheet_cross_mem h).2.1, (sheet_cross_mem h).1⟩

/-- Two crossings on different circles and different arcs are a generator. -/
theorem isGenerator {l : Fin 2 → Fin 4} (hl : Function.Injective l)
    (hb : ∀ j, IsBetween j (l j)) : diagram.IsGenerator (range fun j => sheet (cross j (l j))) := by
  have hβ : ∀ {j j' : Fin 2}, sheet (cross j (l j)) ∈ range (beta j') → j = j' := fun {j j'} h =>
    by_contra fun hne => disjoint_left.1 (disjoint_beta hne) (sheet_cross_mem (hb j)).2.1 h
  refine ⟨?_, fun j => ⟨_, ⟨⟨j, rfl⟩, (sheet_cross_mem (hb j)).2.1⟩, ?_⟩, fun i => i.elim0,
    fun i => ?_⟩
  · rintro _ ⟨j, rfl⟩
    obtain ⟨h1, h2, h3, -⟩ := sheet_cross_mem (hb j)
    exact ⟨⟨Or.inr (mem_iUnion.2 ⟨l j, h1⟩), h3⟩, mem_iUnion.2 ⟨j, h2⟩⟩
  · rintro _ ⟨⟨j', rfl⟩, h'⟩
    rw [hβ h']
  · rintro _ ⟨⟨j, rfl⟩, h⟩ _ ⟨⟨j', rfl⟩, h'⟩
    have e := ((sheet_cross_mem (hb j)).2.2.2 i h).symm.trans ((sheet_cross_mem (hb j')).2.2.2 i h')
    rw [hl e]

/-- The generators. -/
def generator {l : Fin 2 → Fin 4} (hl : Function.Injective l) (hb : ∀ j, IsBetween j (l j)) :
    diagram.Generator :=
  ⟨range fun j => sheet (cross j (l j)), isGenerator hl hb⟩

end BorderedFloer.GenusTwo

end
