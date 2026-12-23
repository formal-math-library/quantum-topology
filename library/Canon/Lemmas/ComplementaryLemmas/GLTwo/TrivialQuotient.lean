import Canon.Lemmas.ComplementaryLemmas.GLTwo.Spherical
import Mathlib.RepresentationTheory.Subrepresentation

/-!
# The trivial representation is the unique irreducible quotient

A subrepresentation of a principal series of `GL(2, F)` that contains an `f` with `f(1) = 0` and
`∫ f(w n(x)) dx ≠ 0` is everything. So for `f((a₁ x; 0 a₂) g) = |a₁ / a₂| f(g)` the kernel of the
invariant functional is the largest proper subrepresentation, and the trivial representation is the
only irreducible quotient.
-/

open MeasureTheory ValuativeRel Matrix IsNonarchimedeanLocalField IsNonarchimedeanLocalField.GLTwo
open scoped NNReal

noncomputable section

namespace ComplementaryLemmas.GLTwo

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {μ₁ μ₂ : Fˣ →* ℂˣ}

/-- Restriction to the big cell commutes with finite sums. -/
theorem cell_sum {ι : Type*} (s : Finset ι) (f : ι → principalSeries F μ₁ μ₂) (x : F) :
    cell ((∑ i ∈ s, f i : principalSeries F μ₁ μ₂) : GL (Fin 2) F → ℂ) x =
      ∑ i ∈ s, cell (f i : GL (Fin 2) F → ℂ) x := by
  rw [cell, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rfl

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- A subrepresentation that contains an `f` with `f(1) = 0` and `∫ f(w n(x)) dx ≠ 0` contains, for
every ball, an element whose restriction to the big cell is the indicator function of the ball. -/
theorem exists_mem_ballElement (W : Subrepresentation (principalSeriesRep F μ₁ μ₂))
    {f : vanishing (F := F) μ₁ μ₂} (hf : f.1 ∈ W.toSubmodule) (h0 : haarIntegral μ f ≠ 0) (c : Fˣ) :
    ∃ e ∈ W.toSubmodule, e ∈ vanishing μ₁ μ₂ ∧
      ∀ x, cell (e : GL (Fin 2) F → ℂ) x = (ball c : Set F).indicator 1 x := by
  obtain ⟨a, ha⟩ := exists_ball_invariant f.1.2
  obtain ⟨b, hb⟩ := exists_ball_support f.1.2 f.2
  have := finite_quotient (ball b) (isCompact_ball b) (ball a) (isOpen_ball a)
  have := Fintype.ofFinite (ball b ⧸ (ball a).addSubgroupOf (ball b))
  set S : ℂ := ∑ q : ball b ⧸ (ball a).addSubgroupOf (ball b),
    cell (f.1 : GL (Fin 2) F → ℂ) (q.out : ball b) with hS
  have hS0 : S ≠ 0 := by
    intro h
    rw [haarIntegral_apply, integral_eq_sum (M := ball b) μ (measurableSet_ball a)
      (measure_ball_ne_top μ a) ha hb, ← hS, h, zero_mul] at h0
    exact h0 rfl
  set e : principalSeries F μ₁ μ₂ := ∑ q : ball b ⧸ (ball a).addSubgroupOf (ball b),
    principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 ((q.out : ball b) : F)) f.1 with he
  have heW : e ∈ W.toSubmodule := sum_mem fun q _ => W.apply_mem_toSubmodule _ hf
  have hev : e ∈ vanishing μ₁ μ₂ := sum_mem fun q _ => rep_unipotent_mem_vanishing f.2 _
  have hcell : ∀ x,
      cell (e : GL (Fin 2) F → ℂ) x = (ball b : Set F).indicator 1 x * S := fun x => by
    rw [he, cell_sum, hS, ← sum_translates ha hb]
    exact Finset.sum_congr rfl fun q _ => cell_rep_unipotent _ _ _
  set d : Fˣ := c * b⁻¹ with hd
  set κ : ℂ := (μ₁ 1 : ℂ) * μ₂ d *
    ((NNReal.sqrt (normalizedAbsValue F ((1 / d : Fˣ) : F)) : ℝ) : ℂ) with hκ
  have hκ0 : κ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) ?_
    have := (NNReal.sqrt_pos.2 (normalizedAbsValue_unit_pos (1 / d))).ne'
    exact_mod_cast this
  have hmem : ∀ x, (d : F)⁻¹ * (1 : Fˣ) * x ∈ ball b ↔ x ∈ ball c := fun x => by
    rw [mem_ball, mem_ball, Units.val_one, mul_one, map_mul, map_inv₀, hd, Units.val_mul, map_mul,
      Units.val_inv_eq_inv_val, map_inv₀, mul_inv, inv_inv, mul_right_comm]
    exact mul_le_iff_le_one_left (normalizedAbsValue_unit_pos b) |>.trans (by
      rw [mul_comm, ← div_eq_mul_inv, div_le_one₀ (normalizedAbsValue_unit_pos c)])
  refine ⟨(κ⁻¹ * S⁻¹) • principalSeriesRep F μ₁ μ₂ (borelMk F d 1 0) e,
    Submodule.smul_mem _ _ (W.apply_mem_toSubmodule _ heW),
    Submodule.smul_mem _ _ (rep_borelMk_mem_vanishing hev _ _ _), fun x => ?_⟩
  change (κ⁻¹ * S⁻¹) *
    cell (principalSeriesRep F μ₁ μ₂ (borelMk F d 1 0) e : GL (Fin 2) F → ℂ) x = _
  rw [cell_rep_torus, hcell, ← hκ]
  by_cases hx : x ∈ ball c
  · rw [Set.indicator_of_mem ((hmem x).2 hx), Set.indicator_of_mem hx, Pi.one_apply, Pi.one_apply]
    field_simp
  · rw [Set.indicator_of_notMem fun h => hx ((hmem x).1 h), Set.indicator_of_notMem hx, zero_mul,
      mul_zero, mul_zero]

/-- A subrepresentation of a principal series that contains an `f` with `f(1) = 0` and
`∫ f(w n(x)) dx ≠ 0` is everything. -/
theorem eq_top_of_haarIntegral_ne_zero (W : Subrepresentation (principalSeriesRep F μ₁ μ₂))
    {f : vanishing (F := F) μ₁ μ₂} (hf : f.1 ∈ W.toSubmodule) (h0 : haarIntegral μ f ≠ 0) :
    W.toSubmodule = ⊤ := by
  have hvan : vanishing μ₁ μ₂ ≤ W.toSubmodule := by
    intro h hh
    obtain ⟨a, ha⟩ := exists_ball_invariant h.2
    obtain ⟨b, hb⟩ := exists_ball_support h.2 hh
    have := finite_quotient (ball b) (isCompact_ball b) (ball a) (isOpen_ball a)
    have := Fintype.ofFinite (ball b ⧸ (ball a).addSubgroupOf (ball b))
    obtain ⟨e, heW, hev, he⟩ := exists_mem_ballElement μ W hf h0 a
    have hsum : h = ∑ q : ball b ⧸ (ball a).addSubgroupOf (ball b),
        cell (h : GL (Fin 2) F → ℂ) (q.out : ball b) •
          principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 (-((q.out : ball b) : F))) e := by
      refine Subtype.ext (eq_of_cell_eq h.2 (Subtype.prop _) ?_ fun x => ?_)
      · refine (mem_vanishing.1 hh).trans (mem_vanishing.1 (sum_mem fun q _ => ?_)).symm
        exact Submodule.smul_mem _ _ (rep_unipotent_mem_vanishing hev _)
      · rw [cell_sum, eq_sum_cosets ha hb]
        refine Finset.sum_congr rfl fun q _ => ?_
        change _ = cell (h : GL (Fin 2) F → ℂ) (q.out : ball b) * cell (principalSeriesRep F μ₁ μ₂
          (mirabolicMk F 1 (-((q.out : ball b) : F))) e : GL (Fin 2) F → ℂ) x
        rw [cell_rep_unipotent, he, sub_eq_add_neg]
    rw [hsum]
    exact sum_mem fun q _ => Submodule.smul_mem _ _ (W.apply_mem_toSubmodule _ heW)
  obtain ⟨e, heW, hev, he⟩ := exists_mem_ballElement μ W hf h0 1
  set k := principalSeriesRep F μ₁ μ₂ (weylElement F) e with hk
  have hkW : k ∈ W.toSubmodule := W.apply_mem_toSubmodule _ heW
  have hk1 : (k : GL (Fin 2) F → ℂ) 1 = 1 := by
    have h1 := he 0
    rw [cell, unipotent_zero, mul_one, Set.indicator_of_mem (zero_mem _), Pi.one_apply] at h1
    rw [hk, rep_apply_one, h1]
  refine eq_top_iff.2 fun h _ => ?_
  rw [← sub_add_cancel h ((h : GL (Fin 2) F → ℂ) 1 • k)]
  refine add_mem (hvan ?_) (Submodule.smul_mem _ _ hkW)
  change (h : GL (Fin 2) F → ℂ) 1 - (h : GL (Fin 2) F → ℂ) 1 * (k : GL (Fin 2) F → ℂ) 1 = 0
  rw [hk1, mul_one, sub_self]

omit [MeasurableSpace F] [BorelSpace F] in
/-- The principal series with `f((a₁ x; 0 a₂) g) = |a₁ / a₂| f(g)` has a non-zero invariant
functional `J`, and every proper subrepresentation lies in the kernel of `J`: the trivial
representation is a quotient, and the only irreducible one. -/
theorem exists_trivialQuotient (hμ : IsModulusPair μ₁ μ₂) :
    ∃ J : principalSeries F μ₁ μ₂ →ₗ[ℂ] ℂ, J ≠ 0 ∧
      (∀ g f, J (principalSeriesRep F μ₁ μ₂ g f) = J f) ∧
      ∀ W : Subrepresentation (principalSeriesRep F μ₁ μ₂), W.toSubmodule ≠ ⊤ →
        W.toSubmodule ≤ LinearMap.ker J := by
  borelize F
  obtain ⟨J, hJ, hG⟩ := exists_invariantFunctional (Measure.addHaar : Measure F) hμ
  refine ⟨J, fun h => ?_, hG, fun W hW f hf => ?_⟩
  · obtain ⟨e, hev, he⟩ := exists_ballElement hμ (1 : Fˣ)
    have h1 := hJ ⟨e, hev⟩
    rw [h, LinearMap.zero_apply, haarIntegral_apply,
      integral_congr_ae (Filter.Eventually.of_forall he), integral_indicator (measurableSet_ball 1),
      Pi.one_def, setIntegral_const, Complex.real_smul, mul_one] at h1
    exact (measureReal_ball_pos (Measure.addHaar : Measure F) 1).ne' (by exact_mod_cast h1.symm)
  · by_contra hJf
    rw [LinearMap.mem_ker] at hJf
    obtain ⟨ϖ, hϖ⟩ := exists_uniformiser F
    have hlt : normalizedAbsValue F (ϖ : F) < 1 := by
      rw [normalizedAbsValue_eq_zpow hϖ, zpow_neg_one]
      exact inv_lt_one_of_one_lt₀ (one_lt_card_residueField F)
    refine hW (eq_top_of_haarIntegral_ne_zero (Measure.addHaar : Measure F) W
      (f := torusDiff hμ ϖ f) ?_ ?_)
    · exact sub_mem (W.apply_mem_toSubmodule _ hf) (Submodule.smul_mem _ _ hf)
    · rw [← hJ]
      change J (principalSeriesRep F μ₁ μ₂ (borelMk F ϖ 1 0) f -
        ((normalizedAbsValue F (ϖ : F) : ℝ) : ℂ) • f) ≠ 0
      rw [map_sub, map_smul, hG, smul_eq_mul, ← one_sub_mul]
      refine mul_ne_zero (sub_ne_zero.2 ?_) hJf
      exact_mod_cast hlt.ne'

omit [MeasurableSpace F] [BorelSpace F] in
/-- That principal series has a non-zero `ψ`-Whittaker functional, for every non-trivial smooth
additive character `ψ` of `F`. -/
theorem exists_whittakerFunctional_ne_zero (hμ : IsModulusPair μ₁ μ₂) {ψ : AddChar F ℂ} {c : Fˣ}
    (hψ : ∀ v ∈ ball c, ψ v = 1) (hψ1 : ψ ≠ 1) :
    ∃ l : principalSeries F μ₁ μ₂ →ₗ[ℂ] ℂ, l ≠ 0 ∧
      ∀ x f, l (principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 x) f) = ψ x * l f := by
  borelize F
  obtain ⟨l, hl, hv⟩ := exists_whittakerFunctional (μ₁ := μ₁) (μ₂ := μ₂)
    (Measure.addHaar : Measure F) hψ hψ1
  refine ⟨l, fun h => ?_, hl⟩
  obtain ⟨e, hev, he⟩ := exists_ballElement hμ c
  have h1 := hv e hev
  have h2 : ∀ x, cell (e : GL (Fin 2) F → ℂ) x * ψ (-x) = (ball c : Set F).indicator 1 x := by
    intro x
    rw [he]
    by_cases hx : x ∈ ball c
    · rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul, hψ _ ((ball c).neg_mem hx)]
    · rw [Set.indicator_of_notMem hx, zero_mul]
  rw [h, LinearMap.zero_apply, integral_congr_ae (Filter.Eventually.of_forall h2),
    integral_indicator (measurableSet_ball c), Pi.one_def, setIntegral_const, Complex.real_smul,
    mul_one] at h1
  exact (measureReal_ball_pos (Measure.addHaar : Measure F) c).ne' (by exact_mod_cast h1.symm)

end ComplementaryLemmas.GLTwo
