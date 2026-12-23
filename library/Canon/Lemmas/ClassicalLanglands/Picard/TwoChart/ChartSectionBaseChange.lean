import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ChartSection
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Iso

/-!
# Chart sections under change of base and isomorphism

Generating sections and chart sections are carried along by changes of base and by isomorphisms;
a chart section may be replaced by any generating section.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

attribute [local instance] chartAlgebra smulCommClass_chart

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  (L : C.Bundle R) (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']

/-- The image of a pair of sections in the pullback. -/
noncomputable def baseChangeSection (c : L.M₀ × L.M₁) :
    (L.baseChange R').M₀ × (L.baseChange R').M₁ :=
  L.baseChangeProd R' (1 ⊗ₜ c)

theorem baseChangeSection_fst (c : L.M₀ × L.M₁) :
    (L.baseChangeSection R' c).1 =
      (1 : R' ⊗[k] C.A₀) ⊗ₜ[R ⊗[k] C.A₀] c.1 := by
  simp only [baseChangeSection, baseChangeProd_tmul, baseChangeEquiv₀]
  erw [chartEquiv_tmul]
  rfl

theorem baseChangeSection_snd (c : L.M₀ × L.M₁) :
    (L.baseChangeSection R' c).2 =
      (1 : R' ⊗[k] C.A₁) ⊗ₜ[R ⊗[k] C.A₁] c.2 := by
  simp only [baseChangeSection, baseChangeProd_tmul, baseChangeEquiv₁]
  erw [chartEquiv_tmul]
  rfl

theorem baseChange_ι₀_section (c : L.M₀ × L.M₁) :
    (L.baseChange R').ι₀ (L.baseChangeSection R' c).1 =
      (1 : R' ⊗[k] C.A) ⊗ₜ[R ⊗[k] C.A] L.ι₀ c.1 := by
  rw [baseChangeSection, baseChangeProd_tmul, baseChange_ι₀, baseChangeEquiv]
  erw [chartEquiv_tmul]
  rfl

variable {L} {c : L.M₀ × L.M₁}

/-- A generating section stays generating after every change of base. -/
theorem IsGeneratingSection.baseChange (h : L.IsGeneratingSection c) :
    (L.baseChange R').IsGeneratingSection (L.baseChangeSection R' c) := by
  obtain ⟨e, he⟩ := exists_ker_baseChange R' h.surjective
  let g : R ≃ₗ[R] LinearMap.ker L.cech := LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton R (LinearMap.ker L.cech) ⟨c, h.cech_eq_zero⟩)
    ⟨(injective_iff_map_eq_zero _).2 fun r hr ↦
      h.injective r (by simpa using congrArg Subtype.val hr),
      fun y ↦ (Submodule.mem_span_singleton.1 (h.ker_le y.2)).imp fun r hr ↦ Subtype.ext hr⟩
  let G : R' ≃ₗ[R'] LinearMap.ker (L.baseChange R').cech :=
    (TensorProduct.AlgebraTensorModule.rid R R' R').symm ≪≫ₗ g.baseChange R R' ≪≫ₗ e
  have hG : ∀ r, (G r).1 = r • L.baseChangeSection R' c := fun r ↦ by
    have hg : g 1 = ⟨c, h.cech_eq_zero⟩ := one_smul R _
    simp [G, he, baseChangeSection, hg, ← map_smul, TensorProduct.smul_tmul']
  have h1 : (G 1).1 = L.baseChangeSection R' c := by rw [hG, one_smul]
  refine ⟨h1 ▸ (G 1).2, surjective_cech_baseChange R' h.surjective, fun r hr ↦ ?_, fun y hy ↦ ?_⟩
  · exact G.injective (Subtype.ext (by rw [hG, hr, map_zero]; rfl))
  · obtain ⟨r, hr⟩ := G.surjective ⟨y, hy⟩
    exact Submodule.mem_span_singleton.2 ⟨r, by rw [← hG, hr]⟩

/-- A divisor section stays one after every change of base. -/
theorem IsDivisorSection.baseChange {ι : Type u} [Fintype ι] {b : ι → C.A}
    (h : L.IsDivisorSection c b) :
    (L.baseChange R').IsDivisorSection (L.baseChangeSection R' c) b where
  cech_eq_zero := by
    rw [baseChangeSection, cech_baseChange, LinearMap.baseChange_tmul, h.cech_eq_zero,
      TensorProduct.tmul_zero, map_zero]
  sup₀ := by
    rw [baseChangeSection_fst]
    exact (surjective_evalMap_iff _ _).1 ((surjective_evalMap_baseChange_iff R' _ _).2
      (LinearMap.lTensor_surjective R' ((surjective_evalMap_iff _ _).2 h.sup₀)))
  sup₁ := by
    rw [baseChangeSection_snd]
    exact (surjective_evalMap_iff _ _).1 ((surjective_evalMap_baseChange_iff R' _ _).2
      (LinearMap.lTensor_surjective R' ((surjective_evalMap_iff _ _).2 h.sup₁)))
  bijective := by
    rw [baseChange_ι₀_section]
    exact (bijective_combinationEval_baseChange_iff R' b _).2
      ((LinearEquiv.ofBijective _ h.bijective).baseChange R R').bijective

/-- A chart section stays one after every change of base. -/
theorem IsChartSection.baseChange {ι : Type u} [Fintype ι] {b : ι → C.A}
    (h : L.IsChartSection c b) :
    (L.baseChange R').IsChartSection (L.baseChangeSection R' c) b :=
  have hd := h.toIsDivisorSection.baseChange R'
  ⟨h.toIsGeneratingSection.baseChange R', hd.sup₀, hd.sup₁, hd.bijective⟩

theorem range_eval_smul {B M : Type u} [CommRing B] [Algebra R B] [AddCommGroup M] [Module B M]
    [Module R M] [IsScalarTower R B M] (r : Rˣ) (m : M) :
    LinearMap.range (Module.Dual.eval B M (r • m)) = LinearMap.range (Module.Dual.eval B M m) := by
  ext x
  simp only [LinearMap.mem_range, Module.Dual.eval_apply, Units.smul_def]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨(r : R) • f, by rw [LinearMap.smul_apply, LinearMap.map_smul_of_tower]⟩
  · rintro ⟨f, rfl⟩
    exact ⟨(↑r⁻¹ : R) • f, by
      rw [LinearMap.smul_apply, LinearMap.map_smul_of_tower, smul_smul, Units.inv_mul, one_smul]⟩

/-- A chart section may be replaced by any generating section. -/
theorem IsChartSection.of_isGeneratingSection {ι : Type u} [Fintype ι] {b : ι → C.A}
    {c' : L.M₀ × L.M₁} (h : L.IsChartSection c b) (h' : L.IsGeneratingSection c') :
    L.IsChartSection c' b := by
  obtain ⟨r, rfl⟩ := h.toIsGeneratingSection.exists_unit h'
  refine ⟨h', ?_, ?_, ?_⟩
  · rw [Prod.smul_fst, range_eval_smul]; exact h.sup₀
  · rw [Prod.smul_snd, range_eval_smul]; exact h.sup₁
  · let E : ((ι → R) × Module.Dual (R ⊗[k] C.A) L.M) ≃ₗ[R]
        ((ι → R) × Module.Dual (R ⊗[k] C.A) L.M) :=
      (LinearEquiv.refl R _).prodCongr (LinearEquiv.smulOfUnit r)
    have : combinationEval (k := k) (R := R) b (L.ι₀ (r • c).1) =
        (combinationEval (k := k) (R := R) b (L.ι₀ c.1)).comp E.toLinearMap := by
      refine LinearMap.ext fun ⟨a, f⟩ ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, E, LinearEquiv.prodCongr_apply,
        combinationEval_apply, LinearEquiv.refl_apply, Prod.smul_fst, Units.smul_def,
        _root_.map_smul, LinearMap.map_smul_of_tower]
      rfl
    rw [this]
    exact h.bijective.comp E.bijective

variable {L' : C.Bundle R}

/-- Isomorphisms carry generating sections to generating sections. -/
theorem IsGeneratingSection.map (h : L.IsGeneratingSection c) (e : Iso L L') :
    L'.IsGeneratingSection (e.equiv₀ c.1, e.equiv₁ c.2) := by
  have hp : ∀ r : R, r • (e.equiv₀ c.1, e.equiv₁ c.2) =
      (e.equiv₀ (r • c).1, e.equiv₁ (r • c).2) := fun r ↦
    Prod.ext (LinearMap.map_smul_of_tower e.equiv₀.toLinearMap r c.1).symm
      (LinearMap.map_smul_of_tower e.equiv₁.toLinearMap r c.2).symm
  refine ⟨by rw [e.cech_equiv, h.cech_eq_zero, map_zero], fun m ↦ ?_, fun r hr ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨p, hp⟩ := h.surjective (e.equiv.symm m)
    exact ⟨(e.equiv₀ p.1, e.equiv₁ p.2), by rw [e.cech_equiv, hp, e.equiv.apply_symm_apply]⟩
  · rw [hp, Prod.mk_eq_zero, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff] at hr
    exact h.injective r (Prod.ext hr.1 hr.2)
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h.ker_le (x := (e.equiv₀.symm y.1,
      e.equiv₁.symm y.2)) (e.equiv.injective (by
        rw [← e.cech_equiv, map_zero, e.equiv₀.apply_symm_apply, e.equiv₁.apply_symm_apply]
        exact hy)))
    exact Submodule.mem_span_singleton.2 ⟨r, by rw [hp, hr]; simp⟩

/-- Evaluation at corresponding elements has the same image. -/
theorem range_eval_congr {B M M' : Type u} [CommRing B] [AddCommGroup M] [Module B M]
    [AddCommGroup M'] [Module B M'] (e : M ≃ₗ[B] M') (m : M) :
    LinearMap.range (Module.Dual.eval B M' (e m)) = LinearMap.range (Module.Dual.eval B M m) := by
  ext x
  simp only [LinearMap.mem_range, Module.Dual.eval_apply]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f.comp e.toLinearMap, hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f.comp e.symm.toLinearMap, by simpa using hf⟩⟩

/-- Isomorphisms carry divisor sections to divisor sections. -/
theorem IsDivisorSection.map {ι : Type u} [Fintype ι] {b : ι → C.A}
    (h : L.IsDivisorSection c b) (e : Iso L L') :
    L'.IsDivisorSection (e.equiv₀ c.1, e.equiv₁ c.2) b := by
  refine ⟨by rw [e.cech_equiv, h.cech_eq_zero, map_zero], by rw [range_eval_congr]; exact h.sup₀,
    by rw [range_eval_congr]; exact h.sup₁, ?_⟩
  let E : ((ι → R) × Module.Dual (R ⊗[k] C.A) L'.M) ≃ₗ[R]
      ((ι → R) × Module.Dual (R ⊗[k] C.A) L.M) :=
    (LinearEquiv.refl R _).prodCongr ((Module.Dual.congr e.equiv.symm).restrictScalars R)
  have : combinationEval (k := k) (R := R) b (L'.ι₀ (e.equiv₀ c.1)) =
      (combinationEval (k := k) (R := R) b (L.ι₀ c.1)).comp E.toLinearMap := by
    refine LinearMap.ext fun ⟨a, f⟩ ↦ ?_
    simp [E, combinationEval_apply, ← e.equiv_ι₀]
  rw [this]
  exact h.bijective.comp E.bijective

/-- Isomorphisms carry chart sections to chart sections. -/
theorem IsChartSection.map {ι : Type u} [Fintype ι] {b : ι → C.A}
    (h : L.IsChartSection c b) (e : Iso L L') :
    L'.IsChartSection (e.equiv₀ c.1, e.equiv₁ c.2) b :=
  have hd := h.toIsDivisorSection.map e
  ⟨h.toIsGeneratingSection.map e, hd.sup₀, hd.sup₁, hd.bijective⟩

/-- Isomorphisms do not change the table of a divisor section. -/
theorem IsDivisorSection.table_map {ι : Type u} [Fintype ι] [DecidableEq ι] {b : ι → C.A}
    (h : L.IsDivisorSection c b) (e : Iso L L') : (h.map e).table = h.table := by
  refine (FreeQuotient.tableEquiv b).injective (Subtype.ext ?_)
  change (h.map e).table.ideal = h.table.ideal
  rw [(h.map e).ideal_table, h.ideal_table, ← e.equiv_ι₀, range_eval_congr]

end ClassicalLanglands.Picard.TwoChartCurve.Bundle
