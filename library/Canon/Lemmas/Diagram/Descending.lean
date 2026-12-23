/-
Descending and ascending knot diagrams are diagrams of the unknot.
-/
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Knot.OneBridge

/-!
# Descending and ascending knot diagrams; knot diagrams with at most two crossings

A knot diagram is descending from a base point `p` of the parameter circle if, going once around
the circle from `p`, every crossing is met first on its upper branch; it is ascending if every
crossing is met first on its lower branch.  Such a diagram is a diagram of the unknot: it is the
vertical projection of a knot whose height falls from `p` until all the crossings have been passed
and then rises back, so that the height has one maximum and one minimum, and such a knot is
trivial (`Knot.OneBridge.isotopic_unknot_of_arcs`).

Going once around a knot diagram with at most two crossings, the passages through the crossings
form a cyclic word of length at most four in which every crossing occurs once on its upper and
once on its lower branch.  Every such word can be cut at a base point such that each crossing is
met first on its upper branch, or such that each crossing is met first on its lower branch: the
diagram is descending or ascending, hence a diagram of the unknot.

## Main results

* `CircleArc.exists_contDiff_periodic_two_arcs`: for `p < q < p + 2π` there is a smooth
  `2π`-periodic function with negative derivative on `(p, q)` and positive derivative on
  `(q, p + 2π)`, a translate of `CircleArc.skewSine`, `v ↦ sin v / (1 - κ cos v)`.
* `Diagram.PlaneDiagram.isDiagramOf_unknot_of_height`: a knot diagram that has a height function
  with two monotone arcs, larger on the upper branch of every crossing, is a diagram of the
  unknot.
* `Diagram.PlaneDiagram.isDiagramOf_unknot_of_descending`,
  `Diagram.PlaneDiagram.isDiagramOf_unknot_of_ascending`: descending and ascending knot diagrams
  are diagrams of the unknot.
* `Diagram.PlaneDiagram.isDiagramOf_unknot_of_crossingNumber_le_two`: a knot diagram with at most
  two crossings is a diagram of the unknot.
* `Diagram.PlaneDiagram.IsDiagramOf.isotopic_unknot_of_crossingNumber_le_two`: a knot with a
  diagram with at most two crossings is trivial.
-/

open Set

open scoped Manifold ContDiff

/-! ### Periodic functions with one maximum and one minimum at prescribed points -/

namespace CircleArc

/-- The function `v ↦ sin v / (1 - κ cos v)`.  For `|κ| < 1` it is smooth and `2π`-periodic, and
its derivative has the sign of `cos v - κ`. -/
noncomputable def skewSine (κ v : ℝ) : ℝ := Real.sin v / (1 - κ * Real.cos v)

/-- The denominator in the definition of `skewSine` is positive. -/
theorem skewSine_denom_pos {κ : ℝ} (hκ : |κ| < 1) (v : ℝ) : 0 < 1 - κ * Real.cos v := by
  have h1 : |κ * Real.cos v| < 1 := by
    rw [abs_mul]
    have h2 : |κ| * |Real.cos v| ≤ |κ| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one v) (abs_nonneg _)
    linarith
  linarith [(abs_lt.1 h1).2]

/-- The function `skewSine κ` is smooth. -/
theorem contDiff_skewSine {κ : ℝ} (hκ : |κ| < 1) : ContDiff ℝ ∞ (skewSine κ) := by
  unfold skewSine
  exact ContDiff.div Real.contDiff_sin (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos))
    fun v => (skewSine_denom_pos hκ v).ne'

/-- The function `skewSine κ` is `2π`-periodic. -/
theorem periodic_skewSine (κ : ℝ) : Function.Periodic (skewSine κ) (2 * Real.pi) := by
  intro v
  simp only [skewSine, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The derivative of `skewSine κ`. -/
theorem hasDerivAt_skewSine {κ : ℝ} (hκ : |κ| < 1) (v : ℝ) :
    HasDerivAt (skewSine κ) ((Real.cos v - κ) / (1 - κ * Real.cos v) ^ 2) v := by
  have hd := (skewSine_denom_pos hκ v).ne'
  have h2 : HasDerivAt (fun v => 1 - κ * Real.cos v) (κ * Real.sin v) v := by
    have h := ((Real.hasDerivAt_cos v).const_mul κ).const_sub 1
    have e : -(κ * -Real.sin v) = κ * Real.sin v := by ring
    rw [e] at h
    exact h
  refine ((Real.hasDerivAt_sin v).div h2 hd).congr_deriv ?_
  congr 1
  linear_combination (-κ) * Real.sin_sq_add_cos_sq v

/-- The derivative of `skewSine κ` is positive where `κ < cos v`. -/
theorem deriv_skewSine_pos {κ : ℝ} (hκ : |κ| < 1) {v : ℝ} (hv : κ < Real.cos v) :
    0 < deriv (skewSine κ) v := by
  rw [(hasDerivAt_skewSine hκ v).deriv]
  exact div_pos (by linarith) (pow_pos (skewSine_denom_pos hκ v) 2)

/-- The derivative of `skewSine κ` is negative where `cos v < κ`. -/
theorem deriv_skewSine_neg {κ : ℝ} (hκ : |κ| < 1) {v : ℝ} (hv : Real.cos v < κ) :
    deriv (skewSine κ) v < 0 := by
  rw [(hasDerivAt_skewSine hκ v).deriv]
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos (skewSine_denom_pos hκ v) 2)

/-- The cosine of an angle `w` with `|w| < β ≤ π` is larger than the cosine of `β`. -/
theorem cos_lt_cos_of_abs_lt {β w : ℝ} (hβ : β ≤ Real.pi) (hw : |w| < β) :
    Real.cos β < Real.cos w := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg w) hβ hw
  rwa [Real.cos_abs] at h

/-- The cosine of an angle in `(β, 2π - β)`, `0 ≤ β`, is smaller than the cosine of `β`. -/
theorem cos_lt_cos_of_mem_Ioo {β v : ℝ} (hβ : 0 ≤ β) (h1 : β < v) (h2 : v < 2 * Real.pi - β) :
    Real.cos v < Real.cos β := by
  rcases le_or_gt v Real.pi with hv | hv
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi hβ hv h1
  · have h := Real.cos_lt_cos_of_nonneg_of_le_pi hβ (by linarith : 2 * Real.pi - v ≤ Real.pi)
      (by linarith : β < 2 * Real.pi - v)
    rwa [Real.cos_two_pi_sub] at h

/-- **A periodic function with one maximum and one minimum at prescribed points.**  For
`p < q < p + 2π` there is a smooth `2π`-periodic function whose derivative is negative on
`(p, q)` and positive on `(q, p + 2π)`, hence also on `(q - 2π, p)`. -/
theorem exists_contDiff_periodic_two_arcs {p q : ℝ} (hpq : p < q) (hq : q < p + 2 * Real.pi) :
    ∃ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ ∧ Function.Periodic ζ (2 * Real.pi) ∧
      (∀ t ∈ Set.Ioo p q, deriv ζ t < 0) ∧ (∀ t ∈ Set.Ioo q (p + 2 * Real.pi), 0 < deriv ζ t) ∧
      ∀ t ∈ Set.Ioo (q - 2 * Real.pi) p, 0 < deriv ζ t := by
  have hpi := Real.pi_pos
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = Real.pi - (q - p) / 2 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβdef]; linarith
  have hβπ : β < Real.pi := by rw [hβdef]; linarith
  have hκ : |Real.cos β| < 1 := by
    rw [abs_lt]
    constructor
    · have h := Real.cos_lt_cos_of_nonneg_of_le_pi hβ0.le le_rfl hβπ
      rwa [Real.cos_pi] at h
    · have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hβπ.le hβ0
      rwa [Real.cos_zero] at h
  have hshift : ∀ t : ℝ, HasDerivAt (fun u : ℝ => u - p + β) 1 t := fun t =>
    ((hasDerivAt_id' t).sub_const p).add_const β
  have hderiv : ∀ t : ℝ, deriv (fun u => skewSine (Real.cos β) (u - p + β)) t =
      deriv (skewSine (Real.cos β)) (t - p + β) := by
    intro t
    have h := (hasDerivAt_skewSine hκ (t - p + β)).comp t (hshift t)
    rw [mul_one] at h
    rw [(hasDerivAt_skewSine hκ (t - p + β)).deriv]
    exact h.deriv
  refine ⟨fun u => skewSine (Real.cos β) (u - p + β),
    (contDiff_skewSine hκ).comp ((contDiff_id.sub contDiff_const).add contDiff_const), ?_, ?_, ?_, ?_⟩
  · intro u
    have e : u + 2 * Real.pi - p + β = u - p + β + 2 * Real.pi := by ring
    show skewSine (Real.cos β) (u + 2 * Real.pi - p + β) = skewSine (Real.cos β) (u - p + β)
    rw [e, periodic_skewSine]
  · intro t ht
    rw [hderiv]
    exact deriv_skewSine_neg hκ (cos_lt_cos_of_mem_Ioo hβ0.le (by linarith [ht.1])
      (by rw [hβdef] at *; linarith [ht.2]))
  · intro t ht
    rw [hderiv]
    apply deriv_skewSine_pos hκ
    have h := cos_lt_cos_of_abs_lt hβπ.le (w := t - p + β - 2 * Real.pi) (by
      rw [abs_lt]
      constructor
      · rw [hβdef] at *; linarith [ht.1]
      · linarith [ht.2])
    rwa [Real.cos_sub_two_pi] at h
  · intro t ht
    rw [hderiv]
    apply deriv_skewSine_pos hκ
    exact cos_lt_cos_of_abs_lt hβπ.le (by
      rw [abs_lt]
      constructor
      · rw [hβdef] at *; linarith [ht.1]
      · linarith [ht.2])

end CircleArc

/-! ### Descending and ascending diagrams -/

namespace Diagram

/-- Every parameter has a representative modulo `2π` in the period `[p, p + 2π)`. -/
theorem exists_sameParam_mem_Ico {n : ℕ} (i : Fin n) (p s : ℝ) :
    ∃ s' : ℝ, SameParam i i s' s ∧ p ≤ s' ∧ s' < p + 2 * Real.pi := by
  have hp2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmem := sub_toIcoDiv_zsmul_mem_Ico hp2 p s
  refine ⟨s - toIcoDiv hp2 p s • (2 * Real.pi), ⟨rfl, -toIcoDiv hp2 p s, ?_⟩, hmem.1, hmem.2⟩
  rw [zsmul_eq_mul]
  push_cast
  ring

/-- Two parameters of the same period `[p, p + 2π)` that give the same point of a circle are
equal. -/
theorem eq_of_sameParam_of_mem_Ico {n : ℕ} {i j : Fin n} {p s t : ℝ} (h : SameParam i j s t)
    (hs : p ≤ s) (hs' : s < p + 2 * Real.pi) (ht : p ≤ t) (ht' : t < p + 2 * Real.pi) : s = t := by
  obtain ⟨-, k, hk⟩ := h
  have hp2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : (k : ℝ) < 1 := by
    refine lt_of_mul_lt_mul_right ?_ hp2.le
    linarith
  have h2 : (-1 : ℝ) < k := by
    refine lt_of_mul_lt_mul_right ?_ hp2.le
    linarith
  have h3 : k < 1 := by exact_mod_cast h1
  have h4 : -1 < k := by exact_mod_cast h2
  have h5 : k = 0 := by omega
  rw [h5] at hk
  simp only [Int.cast_zero, zero_mul] at hk
  linarith

/-- The point `x` of the parameter circle comes before the point `y` in the period
`[p, p + 2π)`. -/
def ComesBefore (p x y : ℝ) : Prop :=
  ∃ x' y' : ℝ, SameParam (0 : Fin 1) 0 x' x ∧ SameParam (0 : Fin 1) 0 y' y ∧ p ≤ x' ∧ x' < y' ∧
    y' < p + 2 * Real.pi

/-- The relation `ComesBefore` is a relation between points of the circle. -/
theorem ComesBefore.congr {p x y x₂ y₂ : ℝ} (h : ComesBefore p x y)
    (hx : SameParam (0 : Fin 1) 0 x₂ x) (hy : SameParam (0 : Fin 1) 0 y₂ y) :
    ComesBefore p x₂ y₂ := by
  obtain ⟨x', y', h1, h2, h3⟩ := h
  exact ⟨x', y', h1.trans hx.symm, h2.trans hy.symm, h3⟩

/-- A parameter and its translate by the period give the same point of the circle. -/
theorem sameParam_add_two_pi (x : ℝ) : SameParam (0 : Fin 1) 0 (x + 2 * Real.pi) x :=
  ⟨rfl, 1, by push_cast; ring⟩

/-- A point of the circle other than `p` has a parameter in the open interval
`(p, p + 2π)`. -/
theorem exists_sameParam_mem_Ioo {p x : ℝ} (h : ¬ SameParam (0 : Fin 1) 0 p x) :
    ∃ x' : ℝ, SameParam (0 : Fin 1) 0 x' x ∧ p < x' ∧ x' < p + 2 * Real.pi := by
  obtain ⟨x', h1, h2, h3⟩ := exists_sameParam_mem_Ico (0 : Fin 1) p x
  refine ⟨x', h1, lt_of_le_of_ne h2 ?_, h3⟩
  rintro rfl
  exact h h1

/-- **Cyclic words of two crossings.**  Let `oA`, `uA` and `oB`, `uB` be the upper and the lower
passages of two crossings, four distinct points of the circle.  Then the circle can be cut at a
point from which both upper passages come before the corresponding lower passages, or at a point
from which both lower passages come before the corresponding upper passages. -/
theorem exists_comesBefore {oA uA oB uB : ℝ} (hA : ¬ SameParam (0 : Fin 1) 0 oA uA)
    (hB : ¬ SameParam (0 : Fin 1) 0 oB uB) (h1 : ¬ SameParam (0 : Fin 1) 0 oA oB)
    (h2 : ¬ SameParam (0 : Fin 1) 0 oA uB) (h3 : ¬ SameParam (0 : Fin 1) 0 uA oB) :
    ∃ p : ℝ, (ComesBefore p oA uA ∧ ComesBefore p oB uB) ∨
      (ComesBefore p uA oA ∧ ComesBefore p uB oB) := by
  obtain ⟨a, ha, ha1, ha2⟩ := exists_sameParam_mem_Ioo hA
  obtain ⟨bo, hbo, hbo1, hbo2⟩ := exists_sameParam_mem_Ioo h1
  obtain ⟨bu, hbu, hbu1, hbu2⟩ := exists_sameParam_mem_Ioo h2
  have hne1 : bo ≠ bu := by
    rintro rfl
    exact hB (hbo.symm.trans hbu)
  have hne2 : a ≠ bo := by
    rintro rfl
    exact h3 (ha.symm.trans hbo)
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · -- the word `oA … oB … uB …` with `uA` anywhere: descending from `oA`
    exact ⟨oA, Or.inl ⟨⟨oA, a, SameParam.refl _ _, ha, le_rfl, ha1, ha2⟩,
      ⟨bo, bu, hbo, hbu, hbo1.le, hlt, hbu2⟩⟩⟩
  · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
    · -- `uB` and `uA` both come before `oB`: descending from `oB`
      exact ⟨bo, Or.inl ⟨⟨oA + 2 * Real.pi, a + 2 * Real.pi, sameParam_add_two_pi oA,
        (sameParam_add_two_pi a).trans ha, hbo2.le, by linarith, by linarith⟩,
        ⟨bo, bu + 2 * Real.pi, hbo, (sameParam_add_two_pi bu).trans hbu, le_rfl, by linarith,
          by linarith⟩⟩⟩
    · -- the word `oA uB oB uA`: ascending from `uB`
      exact ⟨bu, Or.inr ⟨⟨a, oA + 2 * Real.pi, ha, sameParam_add_two_pi oA, by linarith, ha2,
        by linarith⟩, ⟨bu, bo, hbu, hbo, le_rfl, hgt, by linarith⟩⟩⟩

namespace PlaneDiagram

/-- **One-bridge diagrams.**  A knot diagram with a smooth periodic height function that rises on
an arc `(a, b)` of the parameter circle, falls on the complementary arc `(b, a + 2π)` and is
larger on the upper branch of every crossing than on the lower branch is a diagram of the
unknot. -/
theorem isDiagramOf_unknot_of_height (D : PlaneDiagram 1) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hper : Function.Periodic ζ (2 * Real.pi)) {a b : ℝ} (hab : a < b)
    (hba : b < a + 2 * Real.pi) (hup : ∀ t ∈ Ioo a b, 0 < deriv ζ t)
    (hdown : ∀ t ∈ Ioo b (a + 2 * Real.pi), deriv ζ t < 0)
    (hover : ∀ s t, D 0 s = D 0 t → ¬ SameParam (0 : Fin 1) 0 s t → (D.IsOver 0 s ↔ ζ t < ζ s)) :
    D.IsDiagramOf Knot.unknot := by
  obtain ⟨L, hL, hz⟩ := D.exists_isProjectionOf_of_height (fun _ => ζ) (fun _ => hζ)
    (fun _ => hper) (fun i j s t h hne => by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      exact hover s t h hne)
  have hfun : (fun s => L 0 s 2) = ζ := funext fun s => hz 0 s
  have hiso : L.IsotopicB Knot.unknot :=
    Knot.OneBridge.isotopic_unknot_of_arcs L hab hba (by rw [hfun]; exact hup)
      (by rw [hfun]; exact hdown)
  exact ⟨L, hiso.symm, hL⟩

/-- The parameters of the crossings of a knot diagram in a period `[p, p + 2π)` stay away from
the end of the period. -/
theorem exists_lt_forall_crossingParam_le (D : PlaneDiagram 1) (p : ℝ) :
    ∃ q : ℝ, p < q ∧ q < p + 2 * Real.pi ∧ ∀ s t, p ≤ s → s < p + 2 * Real.pi → D 0 s = D 0 t →
      ¬ SameParam (0 : Fin 1) 0 s t → s ≤ q := by
  have hp2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfin : ((fun x : Fin 1 × ℝ => toIcoMod hp2 p x.2) '' {x : Fin 1 × ℝ |
      x.2 ∈ Ico 0 (2 * Real.pi) ∧ ∃ j t, D x.1 x.2 = D j t ∧ ¬ SameParam x.1 j x.2 t}).Finite :=
    D.finite_crossingParams.image _
  obtain ⟨M, hM, hmax⟩ := Set.exists_max_image _ id (hfin.insert p) (Set.insert_nonempty _ _)
  have hMp : p ≤ M ∧ M < p + 2 * Real.pi := by
    rcases hM with rfl | ⟨x, -, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact toIcoMod_mem_Ico hp2 p x.2
  refine ⟨(M + (p + 2 * Real.pi)) / 2, by linarith [hMp.1], by linarith [hMp.2], ?_⟩
  intro s t hs hs' hst hne
  have hsM : s ≤ M := by
    refine hmax s (Or.inr ⟨(0, s - toIcoDiv hp2 0 s • (2 * Real.pi)), ⟨?_, 0, t, ?_, ?_⟩, ?_⟩)
    · have h := sub_toIcoDiv_zsmul_mem_Ico hp2 0 s
      rwa [zero_add] at h
    · show D 0 (s - toIcoDiv hp2 0 s • (2 * Real.pi)) = D 0 t
      rw [(D.periodic 0).sub_zsmul_eq]
      exact hst
    · show ¬ SameParam (0 : Fin 1) 0 (s - toIcoDiv hp2 0 s • (2 * Real.pi)) t
      rwa [sameParam_sub_zsmul_left]
    · show toIcoMod hp2 p (s - toIcoDiv hp2 0 s • (2 * Real.pi)) = s
      rw [toIcoMod_sub_zsmul]
      exact (toIcoMod_eq_self hp2).2 ⟨hs, hs'⟩
  linarith [hMp.2]

/-- Two parameters of a crossing of a knot diagram have representatives in the period
`[p, p + 2π)`; for a periodic function that is strictly decreasing on a part `[p, q]` of the
period containing all parameters of crossings, the earlier representative has the larger
value. -/
theorem exists_representatives_of_strictAntiOn (D : PlaneDiagram 1) {p q : ℝ} {ζ : ℝ → ℝ}
    (hper : Function.Periodic ζ (2 * Real.pi)) (hanti : StrictAntiOn ζ (Icc p q))
    (hbound : ∀ s t, p ≤ s → s < p + 2 * Real.pi → D 0 s = D 0 t →
      ¬ SameParam (0 : Fin 1) 0 s t → s ≤ q)
    {s t : ℝ} (hst : D 0 s = D 0 t) (hne : ¬ SameParam (0 : Fin 1) 0 s t) :
    ∃ s' t' : ℝ, SameParam (0 : Fin 1) 0 s' s ∧ SameParam (0 : Fin 1) 0 t' t ∧ p ≤ s' ∧
      s' < p + 2 * Real.pi ∧ p ≤ t' ∧ t' < p + 2 * Real.pi ∧ D 0 s' = D 0 t' ∧
      ((s' < t' ∧ ζ t < ζ s) ∨ (t' < s' ∧ ζ s < ζ t)) := by
  obtain ⟨s', hs, hs1, hs2⟩ := exists_sameParam_mem_Ico (0 : Fin 1) p s
  obtain ⟨t', ht, ht1, ht2⟩ := exists_sameParam_mem_Ico (0 : Fin 1) p t
  have hst' : D 0 s' = D 0 t' := by
    rw [D.apply_eq_of_sameParam hs, D.apply_eq_of_sameParam ht]
    exact hst
  have hne' : ¬ SameParam (0 : Fin 1) 0 s' t' := fun h => hne ((hs.symm.trans h).trans ht)
  have hne'' : ¬ SameParam (0 : Fin 1) 0 t' s' := fun h => hne' h.symm
  have hsq : s' ≤ q := hbound s' t' hs1 hs2 hst' hne'
  have htq : t' ≤ q := hbound t' s' ht1 ht2 hst'.symm hne''
  have hval : ∀ {u u' : ℝ}, SameParam (0 : Fin 1) 0 u' u → ζ u' = ζ u := by
    rintro u u' ⟨-, k, hk⟩
    have hu : u' = u + k * (2 * Real.pi) := by linarith
    rw [hu]
    exact hper.int_mul k u
  refine ⟨s', t', hs, ht, hs1, hs2, ht1, ht2, hst', ?_⟩
  rcases lt_trichotomy s' t' with hlt | heq | hgt
  · left
    refine ⟨hlt, ?_⟩
    rw [← hval hs, ← hval ht]
    exact hanti ⟨hs1, hsq⟩ ⟨ht1, htq⟩ hlt
  · exact absurd (heq ▸ SameParam.refl (0 : Fin 1) s') hne'
  · right
    refine ⟨hgt, ?_⟩
    rw [← hval hs, ← hval ht]
    exact hanti ⟨ht1, htq⟩ ⟨hs1, hsq⟩ hgt

/-- **Descending diagrams are diagrams of the unknot.**  A knot diagram for which, going around
the parameter circle once from `p`, the first passage through every crossing is on the upper
branch is a diagram of the unknot. -/
theorem isDiagramOf_unknot_of_descending (D : PlaneDiagram 1) (p : ℝ)
    (h : ∀ s t, p ≤ s → s < t → t < p + 2 * Real.pi → D 0 s = D 0 t → D.IsOver 0 s) :
    D.IsDiagramOf Knot.unknot := by
  obtain ⟨q, hpq, hq, hbound⟩ := D.exists_lt_forall_crossingParam_le p
  obtain ⟨ζ, hζ, hper, hfall, -, hrise⟩ := CircleArc.exists_contDiff_periodic_two_arcs hpq hq
  have hanti : StrictAntiOn ζ (Icc p q) :=
    strictAntiOn_of_deriv_neg (convex_Icc p q) hζ.continuous.continuousOn
      (by rw [interior_Icc]; exact hfall)
  refine D.isDiagramOf_unknot_of_height ζ hζ hper (a := q - 2 * Real.pi) (b := p) (by linarith)
    (by linarith) hrise (fun t ht => hfall t ⟨ht.1, by linarith [ht.2]⟩) ?_
  intro s t hst hne
  obtain ⟨s', t', hs, ht, hs1, hs2, ht1, ht2, hst', hcase⟩ :=
    D.exists_representatives_of_strictAntiOn hper hanti hbound hst hne
  rcases hcase with ⟨hlt, hζlt⟩ | ⟨hgt, hζgt⟩
  · have ho : D.IsOver 0 s := (D.over_iff_of_sameParam hs).1 (h s' t' hs1 hlt ht2 hst')
    exact ⟨fun _ => hζlt, fun _ => ho⟩
  · have ho : D.IsOver 0 t := (D.over_iff_of_sameParam ht).1 (h t' s' ht1 hgt hs2 hst'.symm)
    have hno : ¬ D.IsOver 0 s := fun hs0 => (D.isOver_xor hst hne).1 hs0 ho
    exact ⟨fun hs0 => absurd hs0 hno, fun hlt => absurd hlt (not_lt.2 hζgt.le)⟩

/-- **Ascending diagrams are diagrams of the unknot.**  A knot diagram for which, going around
the parameter circle once from `p`, the first passage through every crossing is on the lower
branch is a diagram of the unknot. -/
theorem isDiagramOf_unknot_of_ascending (D : PlaneDiagram 1) (p : ℝ)
    (h : ∀ s t, p ≤ s → s < t → t < p + 2 * Real.pi → D 0 s = D 0 t → D.IsOver 0 t) :
    D.IsDiagramOf Knot.unknot := by
  obtain ⟨q, hpq, hq, hbound⟩ := D.exists_lt_forall_crossingParam_le p
  obtain ⟨ζ, hζ, hper, hfall, hrise, -⟩ := CircleArc.exists_contDiff_periodic_two_arcs hpq hq
  have hanti : StrictAntiOn ζ (Icc p q) :=
    strictAntiOn_of_deriv_neg (convex_Icc p q) hζ.continuous.continuousOn
      (by rw [interior_Icc]; exact hfall)
  have hd : ∀ t, deriv (fun u => -ζ u) t = -deriv ζ t := fun t =>
    ((hζ.differentiable (by simp) t).hasDerivAt.neg).deriv
  refine D.isDiagramOf_unknot_of_height (fun u => -ζ u) hζ.neg (fun u => by simp only [hper u])
    hpq hq (fun t ht => by rw [hd]; linarith [hfall t ht])
    (fun t ht => by rw [hd]; linarith [hrise t ht]) ?_
  intro s t hst hne
  obtain ⟨s', t', hs, ht, hs1, hs2, ht1, ht2, hst', hcase⟩ :=
    D.exists_representatives_of_strictAntiOn hper hanti hbound hst hne
  rcases hcase with ⟨hlt, hζlt⟩ | ⟨hgt, hζgt⟩
  · have ho : D.IsOver 0 t := (D.over_iff_of_sameParam ht).1 (h s' t' hs1 hlt ht2 hst')
    have hno : ¬ D.IsOver 0 s := fun hs0 => (D.isOver_xor hst hne).1 hs0 ho
    exact ⟨fun hs0 => absurd hs0 hno, fun hlt' => absurd hζlt (not_lt.2 (neg_lt_neg_iff.1 hlt').le)⟩
  · have ho : D.IsOver 0 s := (D.over_iff_of_sameParam hs).1 (h t' s' ht1 hgt hs2 hst'.symm)
    exact ⟨fun _ => neg_lt_neg hζgt, fun _ => ho⟩

/-! ### Diagrams with at most two crossings -/


/-- A knot diagram is descending from `p` if every upper passage comes before the corresponding
lower passage in the period `[p, p + 2π)`. -/
theorem descending_of_comesBefore (D : PlaneDiagram 1) (p : ℝ)
    (hB : ∀ o u, D 0 o = D 0 u → D.IsOver 0 o → ¬ D.IsOver 0 u → ComesBefore p o u) :
    ∀ s t, p ≤ s → s < t → t < p + 2 * Real.pi → D 0 s = D 0 t → D.IsOver 0 s := by
  intro s t hs hlt ht hst
  by_contra hno
  have hne : ¬ SameParam (0 : Fin 1) 0 s t := fun h =>
    absurd (eq_of_sameParam_of_mem_Ico h hs (by linarith) (by linarith) ht) (ne_of_lt hlt)
  have ho : D.IsOver 0 t := by
    by_contra hu
    exact hno ((D.isOver_xor hst hne).2 hu)
  obtain ⟨o', u', ho', hu', h1, h2, h3⟩ := hB t s hst.symm ho hno
  have e1 : o' = t := eq_of_sameParam_of_mem_Ico ho' h1 (by linarith) (by linarith) ht
  have e2 : u' = s := eq_of_sameParam_of_mem_Ico hu' (by linarith) h3 hs (by linarith)
  linarith

/-- A knot diagram is ascending from `p` if every lower passage comes before the corresponding
upper passage in the period `[p, p + 2π)`. -/
theorem ascending_of_comesBefore (D : PlaneDiagram 1) (p : ℝ)
    (hB : ∀ o u, D 0 o = D 0 u → D.IsOver 0 o → ¬ D.IsOver 0 u → ComesBefore p u o) :
    ∀ s t, p ≤ s → s < t → t < p + 2 * Real.pi → D 0 s = D 0 t → D.IsOver 0 t := by
  intro s t hs hlt ht hst
  by_contra hno
  have hne : ¬ SameParam (0 : Fin 1) 0 s t := fun h =>
    absurd (eq_of_sameParam_of_mem_Ico h hs (by linarith) (by linarith) ht) (ne_of_lt hlt)
  have ho : D.IsOver 0 s := (D.isOver_xor hst hne).2 hno
  obtain ⟨u', o', hu', ho', h1, h2, h3⟩ := hB s t hst ho hno
  have e1 : u' = t := eq_of_sameParam_of_mem_Ico hu' h1 (by linarith) (by linarith) ht
  have e2 : o' = s := eq_of_sameParam_of_mem_Ico ho' (by linarith) h3 hs (by linarith)
  linarith

/-- The upper and the lower passage of a crossing of a knot diagram are determined by the
crossing, as points of the circle. -/
theorem sameParam_of_over (D : PlaneDiagram 1) {o u o₂ u₂ : ℝ} (h : D 0 o = D 0 u)
    (ho : D.IsOver 0 o) (hu : ¬ D.IsOver 0 u) (h₂ : D 0 o₂ = D 0 u₂) (ho₂ : D.IsOver 0 o₂)
    (hu₂ : ¬ D.IsOver 0 u₂) (hP : D 0 o₂ = D 0 o) :
    SameParam (0 : Fin 1) 0 o₂ o ∧ SameParam (0 : Fin 1) 0 u₂ u := by
  have hne := D.not_sameParam_of_over ho hu
  constructor
  · rcases D.sameParam_or_sameParam h hP hne with h3 | h3
    · exact h3
    · exact absurd ((D.over_iff_of_sameParam h3).1 ho₂) hu
  · rcases D.sameParam_or_sameParam h (h₂.symm.trans hP) hne with h3 | h3
    · exact absurd ((D.over_iff_of_sameParam h3).2 ho) hu₂
    · exact h3

/-- **Knot diagrams with at most two crossings are diagrams of the unknot.** -/
theorem isDiagramOf_unknot_of_crossingNumber_le_two (D : PlaneDiagram 1)
    (h : D.crossingNumber ≤ 2) : D.IsDiagramOf Knot.unknot := by
  have hdata : ∀ P ∈ D.crossings, ∃ o u, D 0 o = P ∧ D 0 o = D 0 u ∧ D.IsOver 0 o ∧
      ¬ D.IsOver 0 u := by
    intro P hP
    obtain ⟨i, j, s, t, h1, h2, -, ho, hu⟩ := D.exists_over_of_mem_crossings hP
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    exact ⟨s, t, h1, h1.trans h2.symm, ho, hu⟩
  have hmem : ∀ o u, D 0 o = D 0 u → D.IsOver 0 o → ¬ D.IsOver 0 u → D 0 o ∈ D.crossings :=
    fun o u h1 ho hu => D.mem_crossings h1 (D.not_sameParam_of_over ho hu)
  unfold crossingNumber at h
  interval_cases hc : D.crossings.ncard
  · -- no crossing
    have hempty : D.crossings = ∅ := (Set.ncard_eq_zero D.finite_crossings).1 hc
    refine D.isDiagramOf_unknot_of_descending 0
      (D.descending_of_comesBefore 0 fun o u h1 ho hu => ?_)
    have hm := hmem o u h1 ho hu
    rw [hempty] at hm
    exact absurd hm (Set.notMem_empty _)
  · -- one crossing: descending from its upper passage
    obtain ⟨P, hP⟩ := Set.ncard_eq_one.1 hc
    obtain ⟨o, u, h1, h2, ho, hu⟩ := hdata P (by rw [hP]; exact Set.mem_singleton P)
    obtain ⟨u', hu', hu1, hu2⟩ := exists_sameParam_mem_Ioo (D.not_sameParam_of_over ho hu)
    refine D.isDiagramOf_unknot_of_descending o
      (D.descending_of_comesBefore o fun o₂ u₂ h3 ho₂ hu₂ => ?_)
    have hm := hmem o₂ u₂ h3 ho₂ hu₂
    rw [hP, Set.mem_singleton_iff] at hm
    obtain ⟨e1, e2⟩ := D.sameParam_of_over h2 ho hu h3 ho₂ hu₂ (hm.trans h1.symm)
    exact ⟨o, u', e1.symm, hu'.trans e2.symm, le_rfl, hu1, hu2⟩
  · -- two crossings
    obtain ⟨P, Q, hPQ, hcr⟩ := Set.ncard_eq_two.1 hc
    obtain ⟨oA, uA, hA1, hA2, hoA, huA⟩ := hdata P (by rw [hcr]; exact Set.mem_insert P _)
    obtain ⟨oB, uB, hB1, hB2, hoB, huB⟩ :=
      hdata Q (by rw [hcr]; exact Set.mem_insert_of_mem _ (Set.mem_singleton Q))
    have hne : ∀ {x y : ℝ}, D 0 x = P → D 0 y = Q → ¬ SameParam (0 : Fin 1) 0 x y := by
      intro x y hx hy hxy
      exact hPQ (hx.symm.trans ((D.apply_eq_of_sameParam hxy).trans hy))
    obtain ⟨p, hp⟩ := exists_comesBefore (D.not_sameParam_of_over hoA huA)
      (D.not_sameParam_of_over hoB huB) (hne hA1 hB1) (hne hA1 (hB2.symm.trans hB1))
      (hne (hA2.symm.trans hA1) hB1)
    have hcase : ∀ o₂ u₂, D 0 o₂ = D 0 u₂ → D.IsOver 0 o₂ → ¬ D.IsOver 0 u₂ →
        (SameParam (0 : Fin 1) 0 o₂ oA ∧ SameParam (0 : Fin 1) 0 u₂ uA) ∨
        (SameParam (0 : Fin 1) 0 o₂ oB ∧ SameParam (0 : Fin 1) 0 u₂ uB) := by
      intro o₂ u₂ h3 ho₂ hu₂
      have hm := hmem o₂ u₂ h3 ho₂ hu₂
      rw [hcr] at hm
      rcases hm with hm | hm
      · exact Or.inl (D.sameParam_of_over hA2 hoA huA h3 ho₂ hu₂ (hm.trans hA1.symm))
      · exact Or.inr (D.sameParam_of_over hB2 hoB huB h3 ho₂ hu₂ (hm.trans hB1.symm))
    rcases hp with ⟨hpA, hpB⟩ | ⟨hpA, hpB⟩
    · refine D.isDiagramOf_unknot_of_descending p
        (D.descending_of_comesBefore p fun o₂ u₂ h3 ho₂ hu₂ => ?_)
      rcases hcase o₂ u₂ h3 ho₂ hu₂ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hpA.congr e1 e2
      · exact hpB.congr e1 e2
    · refine D.isDiagramOf_unknot_of_ascending p
        (D.ascending_of_comesBefore p fun o₂ u₂ h3 ho₂ hu₂ => ?_)
      rcases hcase o₂ u₂ h3 ho₂ hu₂ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hpA.congr e2 e1
      · exact hpB.congr e2 e1

/-- **A knot with a diagram with at most two crossings is trivial.** -/
theorem IsDiagramOf.isotopic_unknot_of_crossingNumber_le_two {D : PlaneDiagram 1}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hD : D.IsDiagramOf K) (h : D.crossingNumber ≤ 2) : K.IsotopicB Knot.unknot :=
  hD.isotopic (D.isDiagramOf_unknot_of_crossingNumber_le_two h)

end PlaneDiagram

end Diagram
