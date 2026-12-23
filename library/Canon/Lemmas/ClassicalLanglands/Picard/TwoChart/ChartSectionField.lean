import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ChartSectionBaseChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Chart sections and tables under change of base

The table of a chart section commutes with change of base, and a bundle over a field has a chart
section as soon as its pullback to an extension field has one.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

attribute [local instance] chartAlgebra smulCommClass_chart

/-- The image of evaluation at an element of the extended module is the extended image. -/
theorem range_eval_baseChange {B B' M : Type u} [CommRing B] [CommRing B'] [Algebra B B']
    [AddCommGroup M] [Module B M] [Module.Finite B M] [Module.Projective B M] (m : M) :
    LinearMap.range (Module.Dual.eval B' (B' ⊗[B] M) ((1 : B') ⊗ₜ m)) =
      Ideal.map (algebraMap B B') (LinearMap.range (Module.Dual.eval B M m)) := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.2 ?_)
  · rintro _ ⟨g, rfl⟩
    obtain ⟨z, rfl⟩ := (bijective_dualBaseChange (R := B) B' M).2 g
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => rw [map_add, map_add]; exact add_mem hz hz'
    | tmul c f =>
      rw [Module.Dual.eval_apply, dualBaseChange_tmul, Algebra.smul_def, mul_one]
      exact Ideal.mul_mem_left _ c (Ideal.mem_map_of_mem _ ⟨f, rfl⟩)
  · rintro _ ⟨f, rfl⟩
    refine ⟨dualBaseChange B' M (1 ⊗ₜ f), ?_⟩
    rw [Module.Dual.eval_apply, dualBaseChange_tmul, one_mul, Algebra.smul_def, mul_one]
    rfl

namespace TwoChartCurve.Bundle

variable {k : Type u} [Field k] {C : TwoChartCurve k} {ι : Type u} [Fintype ι] {b : ι → C.A}

/-- The table of a divisor section commutes with change of base. -/
theorem IsDivisorSection.table_baseChange [DecidableEq ι] {R : Type u} [CommRing R] [Algebra k R]
    {L : C.Bundle R} {c : L.M₀ × L.M₁} (h : L.IsDivisorSection c b) (R' : Type u) [CommRing R']
    [Algebra k R'] [Algebra R R'] [IsScalarTower k R R'] :
    (h.baseChange R').table = h.table.map (IsScalarTower.toAlgHom k R R') := by
  refine (FreeQuotient.tableEquiv b).injective (Subtype.ext ?_)
  change (h.baseChange R').table.ideal = (h.table.map (IsScalarTower.toAlgHom k R R')).ideal
  rw [← CoordTable.ideal_map, (h.baseChange R').ideal_table, h.ideal_table,
    baseChange_ι₀_section]
  exact range_eval_baseChange (L.ι₀ c.1)

/-- Having a chart section descends from an extension field. -/
theorem exists_isChartSection_of_baseChange {K : Type u} [Field K] [Algebra k K] {L : C.Bundle K}
    {K' : Type u} [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
    (h : ∃ c, (L.baseChange K').IsChartSection c b) : ∃ c, L.IsChartSection c b := by
  obtain ⟨c', hc'⟩ := h
  have hsurj : Function.Surjective L.cech :=
    (Module.FaithfullyFlat.lTensor_surjective_iff_surjective K K' L.cech).1
      ((L.surjective_cech_baseChange_iff K').1 hc'.surjective)
  obtain ⟨e, -⟩ := exists_ker_baseChange K' hsurj
  have hone : Module.finrank K (LinearMap.ker L.cech) = 1 := by
    rw [← Module.finrank_baseChange (R := K'), e.finrank_eq]
    have hne : (⟨c', hc'.cech_eq_zero⟩ : LinearMap.ker (L.baseChange K').cech) ≠ 0 := fun h0 ↦
      one_ne_zero (hc'.injective 1 (by
        rw [one_smul]
        exact congrArg Subtype.val h0))
    exact finrank_eq_one_iff'.2 ⟨_, hne, fun w ↦
      (Submodule.mem_span_singleton.1 (hc'.ker_le w.2)).imp fun r hr ↦ Subtype.ext hr⟩
  obtain ⟨⟨c, hc⟩, hne, hspan⟩ := finrank_eq_one_iff'.1 hone
  have hgen : L.IsGeneratingSection c :=
    ⟨hc, hsurj, fun r hr ↦ (smul_eq_zero.1 (show r • (⟨c, hc⟩ : LinearMap.ker L.cech) = 0 from
      Subtype.ext hr)).resolve_right hne, fun y hy ↦
      Submodule.mem_span_singleton.2 ((hspan ⟨y, hy⟩).imp fun r hr ↦ congrArg Subtype.val hr)⟩
  have hK := hc'.of_isGeneratingSection (hgen.baseChange K')
  refine ⟨c, hgen, (surjective_evalMap_iff _ _).1
      ((Module.FaithfullyFlat.lTensor_surjective_iff_surjective K K' _).1
        ((surjective_evalMap_baseChange_iff K' _ _).1 ((surjective_evalMap_iff _ _).2
          (baseChangeSection_fst L K' c ▸ hK.sup₀)))),
    (surjective_evalMap_iff _ _).1
      ((Module.FaithfullyFlat.lTensor_surjective_iff_surjective K K' _).1
        ((surjective_evalMap_baseChange_iff K' _ _).1 ((surjective_evalMap_iff _ _).2
          (baseChangeSection_snd L K' c ▸ hK.sup₁)))), ?_⟩
  have hbij := (bijective_combinationEval_baseChange_iff K' b _).1
    (baseChange_ι₀_section L K' c ▸ hK.bijective)
  exact ⟨(Module.FaithfullyFlat.lTensor_injective_iff_injective K K' _).1 hbij.1,
    (Module.FaithfullyFlat.lTensor_surjective_iff_surjective K K' _).1 hbij.2⟩

end TwoChartCurve.Bundle

end ClassicalLanglands.Picard
