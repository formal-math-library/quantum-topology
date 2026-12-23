import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ChartPoint
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ChartSectionField

/-!
# Charts of the moduli of bundles

For an element `f` of the ring of tables whose locus consists of tables with generating canonical
section, and a fixed bundle `ξ` on the curve, a bundle over `R` is in the chart when it is the
bundle of such a table, twisted by `ξ`. The table is unique, being in the chart is open, and every
bundle whose twist by `ξ⁻¹` has a chart section over a field is there in some chart.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.InChart.table_unique`: uniqueness.
* `ClassicalLanglands.Picard.TwoChartCurve.inChart_near`: openness.
* `ClassicalLanglands.Picard.TwoChartCurve.exists_inChart`: covering.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

attribute [local instance] chartAlgebra smulCommClass_chart

variable {k : Type u} [Field k] {C : TwoChartCurve k}

variable [IsAlgClosed k] {ι : Type u} [Fintype ι] [DecidableEq ι] {b : ι → C.A}

/-- The canonical section generates on the locus of `f`. -/
def IsGeneratingLocus (f : CoordRing k b) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] (φ : CoordTable (k := k) b R),
    IsUnit (CoordRing.lift φ f) → (divisorBundle φ).IsGeneratingSection (divisorSection φ)

/-- The bundle is, up to isomorphism, that of a table in the locus of `f`, twisted by `ξ`. -/
def InChart (f : CoordRing k b) (ξ : C.Bundle k) {R : Type u} [CommRing R] [Algebra k R]
    (L : C.Bundle R) : Prop :=
  ∃ φ : CoordTable (k := k) b R, IsUnit (CoordRing.lift φ f) ∧
    Nonempty (Bundle.Iso L ((divisorBundle φ).tensor (ξ.baseChange R)))

omit [IsAlgClosed k] in
/-- The map classifying an image table is the composite. -/
theorem coordRing_lift_map {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (φ : CoordTable (k := k) b R) (g : R →ₐ[k] R') :
    CoordRing.lift (φ.map g) = g.comp (CoordRing.lift φ) := by
  refine (CoordRing.homEquivTable k b R').injective ?_
  exact ((CoordRing.homEquivTable k b R').apply_symm_apply _).trans (CoordTable.ext
    (LinearMap.ext fun a ↦ funext fun l ↦ congrArg g (CoordRing.lift_gen φ a l).symm))

variable {f : CoordRing k b} {R : Type u} [CommRing R] [Algebra k R]

/-- The bundle of an image table is the pullback of the bundle. -/
theorem exists_iso_divisorBundle_map (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R']
    [IsScalarTower k R R'] {φ : CoordTable (k := k) b R}
    (h : (divisorBundle φ).IsGeneratingSection (divisorSection φ)) :
    Nonempty (Bundle.Iso ((divisorBundle φ).baseChange R')
      (divisorBundle (φ.map (IsScalarTower.toAlgHom k R R')))) := by
  have hs := isChartSection_divisorSection φ h
  obtain ⟨e, -⟩ := (hs.toIsDivisorSection.baseChange R').exists_iso_divisorBundle
  rw [hs.toIsDivisorSection.table_baseChange R', table_divisorSection φ hs.toIsDivisorSection] at e
  exact ⟨e⟩

variable {ξ : C.Bundle k} {L : C.Bundle R}

/-- Being in a chart is stable under change of base. -/
theorem InChart.baseChange (hf : IsGeneratingLocus f) (h : InChart f ξ L) (R' : Type u)
    [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R'] :
    InChart f ξ (L.baseChange R') := by
  obtain ⟨φ, hu, ⟨e⟩⟩ := h
  obtain ⟨e'⟩ := exists_iso_divisorBundle_map R' (hf R φ hu)
  refine ⟨φ.map (IsScalarTower.toAlgHom k R R'), ?_,
    ⟨((e.baseChange R').trans (Bundle.baseChangeTensor _ _ R')).trans
      (e'.tensor (ξ.baseChangeBaseChange R R'))⟩⟩
  rw [coordRing_lift_map]
  exact hu.map (IsScalarTower.toAlgHom k R R')

/-- The table of a point of a chart is unique. -/
theorem InChart.table_unique (hf : IsGeneratingLocus f) {φ φ' : CoordTable (k := k) b R}
    (hu : IsUnit (CoordRing.lift φ f)) (hu' : IsUnit (CoordRing.lift φ' f))
    (e : Bundle.Iso L ((divisorBundle φ).tensor (ξ.baseChange R)))
    (e' : Bundle.Iso L ((divisorBundle φ').tensor (ξ.baseChange R))) : φ = φ' :=
  table_eq_of_iso_tensor (hf R φ hu) (hf R φ' hu') (ξ.baseChange R) (e.symm.trans e')

variable (R ξ) in
/-- The twist by the dual of a bundle undoes the twist by the bundle, after change of base. -/
noncomputable def twistDualIso :
    Bundle.Iso ((ξ.baseChange R).tensor (ξ.dual.baseChange R)) (Bundle.trivial C R) :=
  ((Bundle.baseChangeTensor ξ ξ.dual R).symm.trans (ξ.tensorDual.baseChange R)).trans
    (Bundle.trivialBaseChange C k R)

/-- A twisted table bundle, untwisted. -/
noncomputable def untwistIso (M : C.Bundle R) :
    Bundle.Iso ((M.tensor (ξ.baseChange R)).tensor (ξ.dual.baseChange R)) M :=
  ((Bundle.tensorAssoc M _ _).trans ((Bundle.Iso.refl M).tensor (twistDualIso R ξ))).trans
    M.tensorTrivial

/-- **Openness**: a bundle in a chart over a field is in it near that point. -/
theorem inChart_near (hf : IsGeneratingLocus f) {K : Type u} [Field K] [Algebra k K] [Algebra R K]
    [IsScalarTower k R K] (h : InChart f ξ (L.baseChange K)) :
    ∃ r, algebraMap R K r ≠ 0 ∧ ∀ (S : Type u) [CommRing S] [Algebra k S] [Algebra R S]
      [IsScalarTower k R S], IsUnit (algebraMap R S r) → InChart f ξ (L.baseChange S) := by
  obtain ⟨φK, huK, ⟨eK⟩⟩ := h
  let L' := L.tensor (ξ.dual.baseChange R)
  -- the untwisted bundle over the field
  have e₀ : Bundle.Iso (L'.baseChange K) (divisorBundle φK) :=
    ((Bundle.baseChangeTensor _ _ K).trans (eK.tensor (ξ.dual.baseChangeBaseChange R K))).trans
      (untwistIso (divisorBundle φK))
  have hsK := isChartSection_divisorSection φK (hf K φK huK)
  have hcK := hsK.map e₀.symm
  have htab : hcK.table = φK :=
    (hsK.toIsDivisorSection.table_map e₀.symm).trans
      (table_divisorSection φK hsK.toIsDivisorSection)
  obtain ⟨r₁, hr₁, hnear⟩ := Bundle.hasChartSectionNear (L := L') (K := K) ⟨_, hcK⟩
  let R₁ := Localization.Away r₁
  obtain ⟨c, hc⟩ := hnear R₁ (IsLocalization.Away.algebraMap_isUnit r₁)
  obtain ⟨⟨a, _, n, rfl⟩, ha⟩ :=
    IsLocalization.surj (Submonoid.powers r₁) (CoordRing.lift hc.table f)
  have key : ∀ (S : Type u) [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S],
      IsUnit (algebraMap R S r₁) → ∃ cS, ∃ hS : (L'.baseChange S).IsChartSection cS b,
        CoordRing.lift hS.table f * algebraMap R S r₁ ^ n = algebraMap R S a := by
    intro S _ _ _ _ hu
    let : Algebra R₁ S := (IsLocalization.Away.lift r₁ hu : R₁ →+* S).toAlgebra
    have : IsScalarTower R R₁ S :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq r₁ _ x).symm
    have : IsScalarTower k R₁ S := IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply k R S, IsScalarTower.algebraMap_apply k R R₁,
        ← IsScalarTower.algebraMap_apply R R₁ S]
    let e := L'.baseChangeBaseChange R₁ S
    refine ⟨_, (hc.baseChange S).map e, ?_⟩
    have ht : ((hc.baseChange S).map e).table = hc.table.map (IsScalarTower.toAlgHom k R₁ S) := by
      rw [← hc.toIsDivisorSection.table_baseChange S]
      exact (hc.toIsDivisorSection.baseChange S).table_map e
    rw [ht, coordRing_lift_map, IsScalarTower.algebraMap_apply R R₁ S r₁,
      IsScalarTower.algebraMap_apply R R₁ S a, ← ha, map_mul, map_pow, map_pow]
    rfl
  obtain ⟨cK', hK', hKa⟩ := key K (isUnit_iff_ne_zero.2 hr₁)
  rw [hK'.table_eq hcK, htab] at hKa
  have haK : algebraMap R K a ≠ 0 :=
    hKa ▸ mul_ne_zero huK.ne_zero (pow_ne_zero _ hr₁)
  refine ⟨r₁ * a, by rw [map_mul]; exact mul_ne_zero hr₁ haK, fun S _ _ _ _ hu ↦ ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hu
  obtain ⟨cS, hS, hSa⟩ := key S hu.1
  obtain ⟨eS, -⟩ := hS.toIsDivisorSection.exists_iso_divisorBundle
  refine ⟨hS.table, (IsUnit.mul_iff.1 (hSa ▸ hu.2)).1, ⟨?_⟩⟩
  let e₁ : Bundle.Iso (L'.baseChange S) ((L.baseChange S).tensor (ξ.dual.baseChange S)) :=
    (Bundle.baseChangeTensor _ _ S).trans
      ((Bundle.Iso.refl _).tensor (ξ.dual.baseChangeBaseChange R S))
  let e₂ : Bundle.Iso ((ξ.dual.baseChange S).tensor (ξ.baseChange S)) (Bundle.trivial C S) :=
    (Bundle.tensorComm _ _).trans (twistDualIso S ξ)
  exact (((Bundle.tensorAssoc _ _ _).trans
      ((Bundle.Iso.refl (L.baseChange S)).tensor e₂)).trans (L.baseChange S).tensorTrivial).symm.trans
    ((e₁.symm.trans eS).tensor (Bundle.Iso.refl (ξ.baseChange S)))

/-- A divisor section with the table of a chart section generates. -/
theorem isGeneratingSection_of_table_eq {M M' : C.Bundle R} {c : M.M₀ × M.M₁} {c' : M'.M₀ × M'.M₁}
    (hd : M.IsDivisorSection c b) (h : M'.IsChartSection c' b) (heq : hd.table = h.table) :
    M.IsGeneratingSection c := by
  obtain ⟨e, he⟩ := hd.exists_iso_divisorBundle
  obtain ⟨e', he'⟩ := h.toIsDivisorSection.exists_iso_divisorBundle
  have hgen := h.toIsGeneratingSection.map e'
  rw [he'] at hgen
  rw [← heq] at hgen
  have hc := hgen.map e.symm
  rw [← he] at hc
  simpa using hc

/-- Every table of a chart section over a field is in some generating locus. -/
theorem exists_isGeneratingLocus {K : Type u} [Field K] [Algebra k K] {L : C.Bundle K} {c}
    (h : L.IsChartSection c b) :
    ∃ f : CoordRing k b, IsGeneratingLocus f ∧ IsUnit (CoordRing.lift h.table f) := by
  let φu := CoordRing.universalTable k b
  let : Algebra (CoordRing k b) K := (CoordRing.lift h.table).toRingHom.toAlgebra
  have : IsScalarTower k (CoordRing k b) K :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((CoordRing.lift h.table).commutes x).symm
  have hmap : φu.map (IsScalarTower.toAlgHom k (CoordRing k b) K) = h.table :=
    (CoordRing.homEquivTable k b K).apply_symm_apply h.table
  have hdK := (isDivisorSection_divisorSection φu).baseChange K
  have htK : hdK.table = h.table := by
    rw [(isDivisorSection_divisorSection φu).table_baseChange K, table_divisorSection, hmap]
  have hgenK := isGeneratingSection_of_table_eq hdK h htK
  obtain ⟨f, hfK, hf⟩ := Bundle.exists_isChartSection_baseChangeSection_near
    (cech_divisorSection φu) ⟨hgenK, hdK.sup₀, hdK.sup₁, hdK.bijective⟩
  refine ⟨f, fun S _ _ φ hu ↦ ?_, isUnit_iff_ne_zero.2 hfK⟩
  let : Algebra (CoordRing k b) S := (CoordRing.lift φ).toRingHom.toAlgebra
  have : IsScalarTower k (CoordRing k b) S :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((CoordRing.lift φ).commutes x).symm
  have hS := hf S hu
  have hmapS : φu.map (IsScalarTower.toAlgHom k (CoordRing k b) S) = φ :=
    (CoordRing.homEquivTable k b S).apply_symm_apply φ
  have hdS := isDivisorSection_divisorSection φ
  refine isGeneratingSection_of_table_eq hdS hS ?_
  rw [table_divisorSection φ hdS, (isDivisorSection_divisorSection φu).table_baseChange S,
    table_divisorSection, hmapS]

/-- **Covering**: over a field, a bundle whose twist has a chart section lies in a chart. -/
theorem exists_inChart {K : Type u} [Field K] [Algebra k K] {L : C.Bundle K} {c}
    (h : (L.tensor (ξ.dual.baseChange K)).IsChartSection c b) :
    ∃ f : CoordRing k b, IsGeneratingLocus f ∧ InChart f ξ L := by
  obtain ⟨f, hf, hu⟩ := exists_isGeneratingLocus h
  obtain ⟨e, -⟩ := h.toIsDivisorSection.exists_iso_divisorBundle
  exact ⟨f, hf, h.table, hu, ⟨(((Bundle.tensorAssoc _ _ _).trans
      ((Bundle.Iso.refl L).tensor ((Bundle.tensorComm _ _).trans (twistDualIso K ξ)))).trans
      L.tensorTrivial).symm.trans (e.tensor (Bundle.Iso.refl (ξ.baseChange K)))⟩⟩

end ClassicalLanglands.Picard.TwoChartCurve
