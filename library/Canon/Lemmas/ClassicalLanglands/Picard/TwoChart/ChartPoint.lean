import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ChartSectionOpen
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.TableBundle
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.TensorIso

/-!
# Points of the chart of effective divisors

A given section that is a chart section over a field stays one near that point, so the tables
whose canonical section generates form an open part of the representing scheme; two such tables
whose bundles agree after a twist are equal.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

attribute [local instance] chartAlgebra smulCommClass_chart

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]

namespace Bundle

variable {L : C.Bundle R}

/-- A unit multiple of a generating section generates. -/
theorem IsGeneratingSection.units_smul {c : L.M₀ × L.M₁} (h : L.IsGeneratingSection c) (r : Rˣ) :
    L.IsGeneratingSection ((r : R) • c) := by
  refine ⟨by rw [_root_.map_smul, h.cech_eq_zero, smul_zero], h.surjective, fun x hx ↦ ?_,
    fun y hy ↦ ?_⟩
  · rw [smul_smul] at hx
    exact r.isUnit.mul_left_eq_zero.1 (h.injective _ hx)
  · obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 (h.ker_le hy)
    exact Submodule.mem_span_singleton.2 ⟨x * (↑r⁻¹ : R), by
      rw [smul_smul, mul_assoc, Units.inv_mul, mul_one, hx]⟩

variable (L) (R' R'' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
  [CommRing R''] [Algebra k R''] [Algebra R R''] [IsScalarTower k R R'']

theorem cech_baseChangeSection {c : L.M₀ × L.M₁} (hc : L.cech c = 0) :
    (L.baseChange R').cech (L.baseChangeSection R' c) = 0 := by
  rw [baseChangeSection, cech_baseChange, LinearMap.baseChange_tmul, hc, TensorProduct.tmul_zero,
    map_zero]

theorem baseChangeSection_smul (r : R) (c : L.M₀ × L.M₁) :
    L.baseChangeSection R' (r • c) = algebraMap R R' r • L.baseChangeSection R' c := by
  rw [baseChangeSection, baseChangeSection, ← TensorProduct.smul_tmul]
  refine (congrArg (L.baseChangeProd R') ?_).trans
    ((L.baseChangeProd R').map_smul (algebraMap R R' r) _)
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.smul_def, mul_one]

theorem baseChangeBaseChange_section [Algebra R' R''] [IsScalarTower k R' R'']
    [IsScalarTower R R' R''] (c : L.M₀ × L.M₁) :
    ((L.baseChangeBaseChange R' R'').equiv₀
        ((L.baseChange R').baseChangeSection R'' (L.baseChangeSection R' c)).1,
      (L.baseChangeBaseChange R' R'').equiv₁
        ((L.baseChange R').baseChangeSection R'' (L.baseChangeSection R' c)).2) =
      L.baseChangeSection R'' c := by
  refine Prod.ext ?_ ?_
  · rw [baseChangeSection_fst, baseChangeSection_fst, baseChangeSection_fst]
    change ((1 : R' ⊗[k] C.A₀) • (1 : R'' ⊗[k] C.A₀)) ⊗ₜ[R ⊗[k] C.A₀] c.1 = _
    rw [one_smul]
  · rw [baseChangeSection_snd, baseChangeSection_snd, baseChangeSection_snd]
    change ((1 : R' ⊗[k] C.A₁) • (1 : R'' ⊗[k] C.A₁)) ⊗ₜ[R ⊗[k] C.A₁] c.2 = _
    rw [one_smul]

variable {L} {ι : Type u} [Fintype ι] {b : ι → C.A} {K : Type u} [Field K] [Algebra k K]
  [Algebra R K] [IsScalarTower k R K] [IsAlgClosed k] [DecidableEq ι]

/-- A section of the bundle that is a chart section over a field is one near that point. -/
theorem exists_isChartSection_baseChangeSection_near {c : L.M₀ × L.M₁} (hc : L.cech c = 0)
    (hK : (L.baseChange K).IsChartSection (L.baseChangeSection K c) b) :
    ∃ r, algebraMap R K r ≠ 0 ∧ ∀ (S : Type u) [CommRing S] [Algebra k S] [Algebra R S]
      [IsScalarTower k R S], IsUnit (algebraMap R S r) →
        (L.baseChange S).IsChartSection (L.baseChangeSection S c) b := by
  obtain ⟨r₁, hr₁, hnear⟩ := hasChartSectionNear (L := L) (K := K) ⟨_, hK⟩
  let R₁ := Localization.Away r₁
  obtain ⟨c', hc'⟩ := hnear R₁ (IsLocalization.Away.algebraMap_isUnit r₁)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hc'.ker_le (cech_baseChangeSection L R₁ hc))
  obtain ⟨⟨a₀, _, n, rfl⟩, ha₀⟩ := IsLocalization.surj (Submonoid.powers r₁) a
  -- the image of `c` in any algebra where `r₁` is invertible
  have key : ∀ (S : Type u) [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S],
      IsUnit (algebraMap R S r₁) → ∃ cS, (L.baseChange S).IsChartSection cS b ∧
        ∃ x : S, x • cS = L.baseChangeSection S c ∧
          x * algebraMap R S r₁ ^ n = algebraMap R S a₀ := by
    intro S _ _ _ _ hu
    let : Algebra R₁ S := (IsLocalization.Away.lift r₁ hu : R₁ →+* S).toAlgebra
    have : IsScalarTower R R₁ S :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq r₁ _ x).symm
    have : IsScalarTower k R₁ S := IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply k R S, IsScalarTower.algebraMap_apply k R R₁,
        ← IsScalarTower.algebraMap_apply R R₁ S]
    let e := L.baseChangeBaseChange R₁ S
    refine ⟨_, (hc'.baseChange S).map e, algebraMap R₁ S a, ?_, ?_⟩
    · rw [← baseChangeBaseChange_section L R₁ S c, ← ha, baseChangeSection_smul]
      refine Prod.ext ?_ ?_
      · exact (LinearMap.map_smul_of_tower e.equiv₀.toLinearMap _ _).symm
      · exact (LinearMap.map_smul_of_tower e.equiv₁.toLinearMap _ _).symm
    · rw [IsScalarTower.algebraMap_apply R R₁ S r₁, IsScalarTower.algebraMap_apply R R₁ S a₀,
        ← ha₀, map_mul, map_pow, map_pow]
  obtain ⟨cK, hcK, x, hx, hxa⟩ := key K (isUnit_iff_ne_zero.2 hr₁)
  have ha₀K : algebraMap R K a₀ ≠ 0 := by
    rw [← hxa]
    refine mul_ne_zero (fun h ↦ ?_) (pow_ne_zero _ hr₁)
    refine one_ne_zero (hK.injective 1 ?_)
    rw [one_smul, ← hx, h, zero_smul]
  refine ⟨r₁ * a₀, by rw [map_mul]; exact mul_ne_zero hr₁ ha₀K, fun S _ _ _ _ hu ↦ ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hu
  obtain ⟨cS, hcS, y, hy, hya⟩ := key S hu.1
  have hyu : IsUnit y := (IsUnit.mul_iff.1 (hya ▸ hu.2)).1
  rw [← hy]
  exact hcS.of_isGeneratingSection (hcS.toIsGeneratingSection.units_smul hyu.unit)

end Bundle

variable [IsAlgClosed k] {ι : Type u} [Fintype ι] [DecidableEq ι] {b : ι → C.A}

/-- Two tables with generating canonical sections whose bundles agree after a twist are equal. -/
theorem table_eq_of_iso_tensor {φ φ' : CoordTable (k := k) b R}
    (h : (divisorBundle φ).IsGeneratingSection (divisorSection φ))
    (h' : (divisorBundle φ').IsGeneratingSection (divisorSection φ')) (ξ : C.Bundle R)
    (e : Bundle.Iso ((divisorBundle φ).tensor ξ) ((divisorBundle φ').tensor ξ)) : φ = φ' := by
  have hs := isChartSection_divisorSection φ h
  have hs' := isChartSection_divisorSection φ' h'
  let e' := Bundle.Iso.tensorCancel ξ e
  rw [← table_divisorSection φ' hs'.toIsDivisorSection,
    ← table_divisorSection φ hs.toIsDivisorSection, ← hs.toIsDivisorSection.table_map e']
  exact (hs.map e').table_eq hs'

end ClassicalLanglands.Picard.TwoChartCurve
