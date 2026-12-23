import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Cosection
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.EvalBaseChange
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Operations

/-!
# Sections cutting out a family of divisors with a given basis

A pair of sections killed by the Čech complex gives a map from the dual bundle to the structure
bundle, evaluation. We single out the sections that generate the sections of a bundle without
higher cohomology and vanish along a family of divisors whose functions are free on a given
family. Such a bundle has at most one such table, whatever the section.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  (L : C.Bundle R)

/-- Evaluation at a section, as a map from the dual bundle to the structure bundle. -/
noncomputable def evalCosection (c : L.M₀ × L.M₁) (hc : L.cech c = 0) : Cosection L.dual where
  map₀ := Module.Dual.eval _ L.M₀ c.1
  map₁ := Module.Dual.eval _ L.M₁ (-c.2)
  map := Module.Dual.eval _ L.M (L.ι₀ c.1)
  map_ι₀ f := L.isLocalChart₀.dualMap_apply f c.1
  map_ι₁ := fun (f : Module.Dual (R ⊗[k] C.A₁) L.M₁) ↦ by
    change (L.isLocalChart₁.dualMap f) (L.ι₀ c.1) = C.res₁ R (f (-c.2))
    rw [← L.isLocalChart₁.dualMap_apply, map_neg,
      eq_neg_of_add_eq_zero_left (show L.ι₀ c.1 + L.ι₁ c.2 = 0 from hc)]

variable {ι : Type u} [Fintype ι]

/-- A section generating the sections of a bundle whose Čech complex is surjective. -/
structure IsGeneratingSection (c : L.M₀ × L.M₁) : Prop where
  cech_eq_zero : L.cech c = 0
  surjective : Function.Surjective L.cech
  injective : ∀ r : R, r • c = 0 → r = 0
  ker_le : LinearMap.ker L.cech ≤ R ∙ c

/-- A section vanishing along a family of divisors on the overlap, away from the zeros and poles
of the coordinate, whose functions are free on `b`. -/
structure IsDivisorSection (c : L.M₀ × L.M₁) (b : ι → C.A) : Prop where
  cech_eq_zero : L.cech c = 0
  sup₀ : LinearMap.range (Module.Dual.eval (R ⊗[k] C.A₀) L.M₀ c.1) ⊔
    Ideal.span {(1 : R) ⊗ₜ[k] C.t} = ⊤
  sup₁ : LinearMap.range (Module.Dual.eval (R ⊗[k] C.A₁) L.M₁ c.2) ⊔
    Ideal.span {(1 : R) ⊗ₜ[k] C.s} = ⊤
  bijective : Function.Bijective (combinationEval (k := k) (R := R) b (L.ι₀ c.1))

/-- A generating section vanishing along a family of divisors with functions free on `b`. -/
structure IsChartSection (c : L.M₀ × L.M₁) (b : ι → C.A) : Prop
    extends L.IsGeneratingSection c, L.IsDivisorSection c b

namespace IsDivisorSection

variable {L} {c c' : L.M₀ × L.M₁} {b : ι → C.A}

theorem avoidsBoundary (h : L.IsDivisorSection c b) :
    (L.evalCosection c h.cech_eq_zero).AvoidsBoundary where
  sup₀ := h.sup₀
  sup₁ := by
    rw [← h.sup₁]
    congr 1
    exact (congrArg LinearMap.range (map_neg _ c.2)).trans (LinearMap.range_neg _)

theorem injective_map (h : L.IsDivisorSection c b) :
    Function.Injective (L.evalCosection c h.cech_eq_zero).map :=
  fun (f g : Module.Dual (R ⊗[k] C.A) L.M) hfg ↦
  congrArg Prod.snd (h.bijective.1 (a₁ := (0, f)) (a₂ := (0, g)) (by
    rw [combinationEval_apply, combinationEval_apply]
    exact congrArg _ hfg))

/-- The functions modulo the image of evaluation are free on the family. -/
theorem bijective_combination (h : L.IsDivisorSection c b) : Function.Bijective
    (combination b (LinearMap.range (L.evalCosection c h.cech_eq_zero).map)) := by
  constructor
  · intro a a' ha
    rw [combination_apply, combination_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at ha
    obtain ⟨(f : Module.Dual (R ⊗[k] C.A) L.M), hf⟩ := ha
    exact congrArg Prod.fst (h.bijective.1 (a₁ := (a, 0)) (a₂ := (a', f)) (by
      rw [combinationEval_apply, combinationEval_apply, LinearMap.zero_apply, add_zero,
        show f (L.ι₀ c.1) = _ from hf]
      abel))
  · intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨a, f⟩, hx⟩ := h.bijective.2 x
    refine ⟨a, ?_⟩
    rw [combination_apply, ← hx, combinationEval_apply, map_add]
    refine (add_eq_left.2 (Ideal.Quotient.eq_zero_iff_mem.2 ?_)).symm
    exact LinearMap.mem_range_self (L.evalCosection c h.cech_eq_zero).map f

variable [DecidableEq ι]

/-- The table of a chart section. -/
noncomputable def table (h : L.IsDivisorSection c b) : CoordTable (k := k) b R :=
  (FreeQuotient.tableEquiv b).symm
    ⟨LinearMap.range (L.evalCosection c h.cech_eq_zero).map, h.bijective_combination⟩

theorem ideal_table (h : L.IsDivisorSection c b) :
    h.table.ideal = LinearMap.range (Module.Dual.eval (R ⊗[k] C.A) L.M (L.ι₀ c.1)) :=
  congrArg Subtype.val ((FreeQuotient.tableEquiv b).apply_symm_apply
    ⟨LinearMap.range (L.evalCosection c h.cech_eq_zero).map, h.bijective_combination⟩)

end IsDivisorSection

namespace IsChartSection

variable {L} {c c' : L.M₀ × L.M₁} {b : ι → C.A} [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Two generating sections differ by a unit. -/
theorem _root_.ClassicalLanglands.Picard.TwoChartCurve.Bundle.IsGeneratingSection.exists_unit
    (h : L.IsGeneratingSection c) (h' : L.IsGeneratingSection c') : ∃ r : Rˣ, c' = r • c := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h.ker_le h'.cech_eq_zero)
  obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.1 (h'.ker_le h.cech_eq_zero)
  have h1 : r' * r = 1 := sub_eq_zero.1 <| h.injective _ <| by
    rw [sub_smul, mul_smul, hr, hr', one_smul, sub_self]
  exact ⟨⟨r, r', by rwa [mul_comm], h1⟩, hr.symm⟩

/-- The table does not depend on the section. -/
theorem table_eq (h : L.IsChartSection c b) (h' : L.IsChartSection c' b) :
    h.table = h'.table := by
  obtain ⟨r, rfl⟩ := h.toIsGeneratingSection.exists_unit h'.toIsGeneratingSection
  refine (FreeQuotient.tableEquiv b).injective (Subtype.ext ?_)
  change h.table.ideal = h'.table.ideal
  rw [h.ideal_table, h'.ideal_table]
  have : IsUnit (algebraMap R (R ⊗[k] C.A) (r : R)) := r.isUnit.map _
  ext x
  simp only [LinearMap.mem_range, Module.Dual.eval_apply, Prod.smul_fst, Units.smul_def,
    _root_.map_smul]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨(↑r⁻¹ : R) • f, by
      rw [LinearMap.smul_apply, LinearMap.map_smul_of_tower, smul_smul, Units.inv_mul, one_smul]⟩
  · rintro ⟨f, rfl⟩
    exact ⟨(r : R) • f, by rw [LinearMap.smul_apply, LinearMap.map_smul_of_tower]⟩

end IsChartSection

end ClassicalLanglands.Picard.TwoChartCurve.Bundle
