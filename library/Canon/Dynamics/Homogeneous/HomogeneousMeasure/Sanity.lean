import Canon.Dynamics.Homogeneous.HomogeneousMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Archimedean

open MeasureTheory Set

namespace HomogeneousMeasureSanity

/-- The rationals as an additive subgroup of `ℝ`: the range of the cast `ℚ → ℝ`. -/
noncomputable def ratAddSubgroup : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range

/-- The point `1/2` of the circle `ℝ ⧸ ℤ`. -/
noncomputable def halfPoint : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)

/-- In the quotient of `ℝ` by a countable subgroup, every singleton is measurable for the
quotient σ-algebra. -/
theorem measurableSet_singleton_of_countable {Γ : AddSubgroup ℝ}
    (hΓ : (Γ : Set ℝ).Countable) (a : ℝ ⧸ Γ) : MeasurableSet ({a} : Set (ℝ ⧸ Γ)) := by
  induction a using QuotientAddGroup.induction_on with
  | H a =>
  refine measurableSet_quotient.2 (Set.Countable.measurableSet ?_)
  refine (hΓ.image (fun g => a + g)).mono ?_
  intro r hr
  have hr' : (r : ℝ ⧸ Γ) = a := hr
  rw [QuotientAddGroup.eq] at hr'
  exact ⟨-(-r + a), Γ.neg_mem hr', by ring⟩

/-- The subgroup `ℤ ≤ ℝ` is countable. -/
theorem countable_zmultiples_one : ((AddSubgroup.zmultiples (1 : ℝ) : AddSubgroup ℝ) :
    Set ℝ).Countable := by
  refine (Set.countable_range (fun n : ℤ => n • (1 : ℝ))).mono ?_
  intro r hr
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hr
  exact ⟨n, hn⟩

/-- The subgroup `ℚ ≤ ℝ` is countable. -/
theorem countable_ratAddSubgroup : (ratAddSubgroup : Set ℝ).Countable := by
  refine (Set.countable_range (fun q : ℚ => (q : ℝ))).mono ?_
  rintro r ⟨q, rfl⟩
  exact ⟨q, rfl⟩

/-- The point `1/2` of the circle is not `0`. -/
theorem halfPoint_ne_zero : halfPoint ≠ 0 := by
  intro h
  rw [halfPoint, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul, mul_one] at hn
  have h1 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by rw [hn]; norm_num)
  have h2 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by rw [hn]; norm_num)
  omega

/-- Lebesgue (Haar) probability measure on `ℝ ⧸ ℤ` is homogeneous, with `H = ℝ` and
the orbit the whole circle. -/
theorem isAddHomogeneousMeasure_volume_unitAddCircle :
    IsAddHomogeneousMeasure (volume : Measure UnitAddCircle) := by
  have horb : AddAction.orbit (⊤ : AddSubgroup ℝ) (0 : UnitAddCircle) = univ := by
    refine eq_univ_of_forall fun y => ?_
    induction y using QuotientAddGroup.induction_on with
    | H r =>
    refine ⟨⟨r, AddSubgroup.mem_top r⟩, ?_⟩
    show ((r : ℝ) +ᵥ (((0 : ℝ) : UnitAddCircle))) = (r : UnitAddCircle)
    rw [AddAction.Quotient.vadd_coe, vadd_eq_add, add_zero]
  refine ⟨⟨UnitAddCircle.measure_univ⟩, ⊤, 0, ?_, ?_, ⟨fun c s _ => ?_⟩, ?_⟩
  · rw [AddSubgroup.coe_top]; exact isClosed_univ
  · rw [horb]; exact isClosed_univ
  · have key : (fun x : UnitAddCircle => c +ᵥ x) = fun x => ((c : ℝ) : UnitAddCircle) + x := by
      funext x
      induction x using QuotientAddGroup.induction_on with
      | H y => rfl
    rw [key]
    exact measure_preimage_add _ _ _
  · rw [horb, compl_univ, measure_empty]

/-- Degenerate cases. The point mass at `0` on the circle is homogeneous, with `H = ⊥` and the
orbit `{0}`. The zero measure is not, since it is not a probability measure. -/
theorem isAddHomogeneousMeasure_dirac_and_not_zero :
    IsAddHomogeneousMeasure (Measure.dirac (0 : UnitAddCircle)) ∧
      ¬ IsAddHomogeneousMeasure (0 : Measure UnitAddCircle) := by
  have horb : AddAction.orbit (⊥ : AddSubgroup ℝ) (0 : UnitAddCircle) = {0} := by
    ext y
    constructor
    · rintro ⟨⟨c, hc⟩, rfl⟩
      rw [AddSubgroup.mem_bot] at hc
      subst hc
      exact zero_vadd ℝ (0 : UnitAddCircle)
    · rintro rfl
      exact AddAction.mem_orbit_self _
  refine ⟨⟨inferInstance, ⊥, 0, ?_, ?_, ⟨fun c s _ => ?_⟩, ?_⟩, fun h => ?_⟩
  · rw [AddSubgroup.coe_bot]; exact isClosed_singleton
  · rw [horb]; exact isClosed_singleton
  · obtain ⟨c, hc⟩ := c
    rw [AddSubgroup.mem_bot] at hc
    subst hc
    have hid : (fun x : UnitAddCircle => (⟨0, AddSubgroup.zero_mem _⟩ : (⊥ : AddSubgroup ℝ)) +ᵥ x)
        = id := funext fun x => zero_vadd ℝ x
    rw [hid, preimage_id]
  · rw [horb, Measure.dirac_apply' _
      (measurableSet_singleton_of_countable countable_zmultiples_one 0).compl]
    simp
  · have h1 := h.1.measure_univ
    simp at h1

/-- Non-instance. The probability measure `⅓ δ₀ + ⅔ δ_{1/2}` on `ℝ ⧸ ℤ` is not homogeneous.
Both atoms must lie on the orbit `H x`, so some `h ∈ H` moves `0` to `1/2`, and `h` cannot
preserve masses `⅓ ≠ ⅔`. -/
theorem not_isAddHomogeneousMeasure_unequal_atoms :
    ¬ IsAddHomogeneousMeasure ((1 / 3 : ENNReal) • Measure.dirac (0 : UnitAddCircle) +
      (2 / 3 : ENNReal) • Measure.dirac halfPoint) := by
  rintro ⟨-, H, x, -, -, hinv, hsupp⟩
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    at hsupp
  have hz := add_eq_zero.1 hsupp
  have mem : ∀ a : UnitAddCircle, Measure.dirac a (AddAction.orbit H x)ᶜ = 0 →
      a ∈ AddAction.orbit H x := by
    intro a ha
    by_contra hn
    have hle := Measure.le_dirac_apply (s := (AddAction.orbit H x)ᶜ) (a := a)
    rw [Set.indicator_of_mem (show a ∈ (AddAction.orbit H x)ᶜ from hn), ha] at hle
    simp at hle
  obtain ⟨h1, hx1⟩ := mem 0 ((mul_eq_zero.1 hz.1).resolve_left (by simp))
  obtain ⟨h2, hx2⟩ := mem halfPoint ((mul_eq_zero.1 hz.2).resolve_left (by simp))
  dsimp only at hx1 hx2
  have hmove : (h2 - h1) +ᵥ (0 : UnitAddCircle) = halfPoint := by
    rw [← hx1, ← add_vadd, sub_add_cancel, hx2]
  have hpre : (fun y : UnitAddCircle => (h2 - h1) +ᵥ y) ⁻¹' {halfPoint} = {0} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    rw [← hmove]
    exact vadd_left_cancel_iff _
  have key := hinv.measure_preimage_vadd (h2 - h1)
    (measurableSet_singleton_of_countable countable_zmultiples_one halfPoint)
  rw [hpre] at key
  rw [Measure.add_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton_of_countable countable_zmultiples_one 0),
    Measure.dirac_apply' _ (measurableSet_singleton_of_countable countable_zmultiples_one 0),
    Measure.dirac_apply' _
      (measurableSet_singleton_of_countable countable_zmultiples_one halfPoint),
    Measure.dirac_apply' _
      (measurableSet_singleton_of_countable countable_zmultiples_one halfPoint)] at key
  simp [halfPoint_ne_zero, halfPoint_ne_zero.symm] at key
  have key' := congrArg ENNReal.toReal key
  simp [ENNReal.toReal_div] at key'
  norm_num at key'

/-- Non-instance. The point mass at `0` on `ℝ ⧸ ℚ` is not homogeneous. Any subgroup preserving
it fixes `0`, so the orbit carrying it is `{0}`. Its preimage in `ℝ` is `ℚ`, which is not
closed. -/
theorem not_isAddHomogeneousMeasure_dirac_realModRat :
    ¬ IsAddHomogeneousMeasure (Measure.dirac (0 : ℝ ⧸ ratAddSubgroup)) := by
  rintro ⟨-, H, x, -, hcl, hinv, hsupp⟩
  have hms := measurableSet_singleton_of_countable countable_ratAddSubgroup
  have h0 : (0 : ℝ ⧸ ratAddSubgroup) ∈ AddAction.orbit H x := by
    by_contra hn
    have hle := Measure.le_dirac_apply (s := (AddAction.orbit H x)ᶜ)
      (a := (0 : ℝ ⧸ ratAddSubgroup))
    rw [Set.indicator_of_mem (show (0 : ℝ ⧸ ratAddSubgroup) ∈ (AddAction.orbit H x)ᶜ from hn),
      hsupp] at hle
    simp at hle
  have hfix : ∀ h : H, h +ᵥ (0 : ℝ ⧸ ratAddSubgroup) = 0 := by
    intro h
    have key := hinv.measure_preimage_vadd h (hms 0)
    rw [Set.preimage_vadd, Set.vadd_set_singleton, Measure.dirac_apply' _ (hms _),
      Measure.dirac_apply' _ (hms _)] at key
    by_contra hne
    have hn : (0 : ℝ ⧸ ratAddSubgroup) ∉
        ({-h +ᵥ (0 : ℝ ⧸ ratAddSubgroup)} : Set (ℝ ⧸ ratAddSubgroup)) := by
      intro h'
      apply hne
      rw [mem_singleton_iff] at h'
      calc h +ᵥ (0 : ℝ ⧸ ratAddSubgroup) = h +ᵥ (-h +ᵥ (0 : ℝ ⧸ ratAddSubgroup)) := by
            rw [← h']
        _ = 0 := vadd_neg_vadd h 0
    rw [Set.indicator_of_notMem hn] at key
    simp at key
  obtain ⟨g0, hg0⟩ := id h0
  dsimp only at hg0
  have horb : AddAction.orbit H x = {0} := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      dsimp only
      have : g +ᵥ x = (g - g0) +ᵥ (0 : ℝ ⧸ ratAddSubgroup) := by
        rw [← hg0, ← add_vadd, sub_add_cancel]
      rw [mem_singleton_iff, this, hfix]
    · rintro rfl
      exact h0
  have hC : IsClosed {r : ℝ | r ∈ ratAddSubgroup} := by
    have := hcl.preimage (QuotientAddGroup.isQuotientMap_mk ratAddSubgroup).continuous
    rw [horb] at this
    convert this using 1
    ext r
    simp [QuotientAddGroup.eq_zero_iff]
  have hsub : range ((↑) : ℚ → ℝ) ⊆ {r : ℝ | r ∈ ratAddSubgroup} := by
    rintro _ ⟨q, rfl⟩
    exact ⟨q, rfl⟩
  have hmem : √2 ∈ closure (range ((↑) : ℚ → ℝ)) := by
    rw [Rat.denseRange_cast.closure_range]
    trivial
  obtain ⟨q, hq⟩ := hC.closure_subset_iff.2 hsub hmem
  exact irrational_sqrt_two ⟨q, by simpa using hq⟩

end HomogeneousMeasureSanity
