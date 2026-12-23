import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ClassGroup
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.DivisorChart
import Canon.Lemmas.ClassicalLanglands.Picard.Infinitesimal.Chart

/-!
# The universal class of a chart

The chart of an element `f` of the ring of tables and a class `ξ` over `k` is the spectrum of the
localisation at `f`, with the class of the universal table bundle twisted by `ξ`. Its points are
determined by their classes, even locally, and being the class of a point is an open condition.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.InChartClass`, `chartClass`.

## Main results

* `TwoChartCurve.algHom_ext_of_baseChange_chartClass`, `inChartClass_iff_exists_algHom`,
  `inChartClass_near`, `exists_inChartClass`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k} [IsAlgClosed k] {ι : Type u} [Fintype ι]
  [DecidableEq ι] {b : ι → C.A} (f : CoordRing k b) (ξ : C.BundleClass k)

/-- The class is that of a table in the locus of `f`, twisted by `ξ`. -/
def InChartClass {R : Type u} [CommRing R] [Algebra k R] (a : C.BundleClass R) : Prop :=
  ∃ φ : CoordTable (k := k) b R, IsUnit (CoordRing.lift φ f) ∧
    a = BundleClass.mk (divisorBundle φ) * BundleClass.baseChange R ξ

/-- The class over the chart: the universal table bundle twisted by `ξ`. -/
noncomputable def chartClass : C.BundleClass (Localization.Away f) :=
  BundleClass.mk (divisorBundle (chartUniversalTable b (Localization.Away f))) *
    BundleClass.baseChange (Localization.Away f) ξ

variable {f ξ}

theorem inChartClass_mk_iff {R : Type u} [CommRing R] [Algebra k R] (L : C.Bundle R)
    (ξ : C.Bundle k) : InChartClass f (BundleClass.mk ξ) (BundleClass.mk L) ↔ InChart f ξ L :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ BundleClass.mk_eq_mk_iff

omit [IsAlgClosed k] in
/-- A map out of the ring of a chart, on the coordinates of the universal table. -/
theorem lift_map_chartUniversalTable {R : Type u} [CommRing R] [Algebra k R]
    (χ : Localization.Away f →ₐ[k] R) :
    CoordRing.lift ((chartUniversalTable b (Localization.Away f)).map χ) =
      χ.comp (IsScalarTower.toAlgHom k (CoordRing k b) (Localization.Away f)) := by
  refine (CoordRing.homEquivTable k b R).injective ?_
  refine ((CoordRing.homEquivTable k b R).apply_symm_apply _).trans ?_
  exact CoordTable.ext (LinearMap.ext fun a ↦ funext fun l ↦ rfl)

omit [IsAlgClosed k] in
/-- The table of a point of a chart is in the locus of `f`. -/
theorem isUnit_lift_map_chartUniversalTable {R : Type u} [CommRing R] [Algebra k R]
    (χ : Localization.Away f →ₐ[k] R) :
    IsUnit (CoordRing.lift ((chartUniversalTable b (Localization.Away f)).map χ) f) := by
  rw [lift_map_chartUniversalTable]
  exact (IsLocalization.Away.algebraMap_isUnit f).map χ

variable (hf : IsGeneratingLocus f)
include hf

/-- The universal table generates. -/
theorem IsGeneratingLocus.chart :
    (divisorBundle (chartUniversalTable b (Localization.Away f))).IsGeneratingSection
      (divisorSection (chartUniversalTable b (Localization.Away f))) := by
  refine hf _ _ ?_
  have h := lift_map_chartUniversalTable (AlgHom.id k (Localization.Away f))
  rw [show (chartUniversalTable b (Localization.Away f)).map (AlgHom.id k _) =
    chartUniversalTable b (Localization.Away f) from
      CoordTable.ext (LinearMap.ext fun a ↦ funext fun l ↦ rfl)] at h
  rw [h]
  exact IsLocalization.Away.algebraMap_isUnit f

/-- A point of the chart pulls the universal class back to that of its table, twisted. -/
theorem baseChange_chartClass {R : Type u} [CommRing R] [Algebra k R]
    [Algebra (Localization.Away f) R] [IsScalarTower k (Localization.Away f) R] :
    BundleClass.baseChange R (chartClass f ξ) =
      BundleClass.mk (divisorBundle ((chartUniversalTable b (Localization.Away f)).map
        (IsScalarTower.toAlgHom k (Localization.Away f) R))) * BundleClass.baseChange R ξ := by
  rw [chartClass, map_mul, BundleClass.baseChange_baseChange, BundleClass.baseChange_mk]
  congr 1
  exact BundleClass.mk_eq_mk_iff.2 (exists_iso_divisorBundle_map R hf.chart)

omit [IsAlgClosed k] hf in
/-- A table in the locus of `f` is that of a point of the chart. -/
theorem exists_algHom_map_eq {R : Type u} [CommRing R] [Algebra k R]
    {φ : CoordTable (k := k) b R} (hu : IsUnit (CoordRing.lift φ f)) :
    ∃ χ : Localization.Away f →ₐ[k] R,
      (chartUniversalTable b (Localization.Away f)).map χ = φ := by
  let χ : Localization.Away f →ₐ[k] R :=
    IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := CoordRing.lift φ)
      fun ⟨_, n, hn⟩ ↦ hn ▸ by rw [map_pow]; exact hu.pow n
  refine ⟨χ, ((CoordRing.homEquivTable k b R).symm.injective (Eq.trans ?_ rfl))⟩
  refine (lift_map_chartUniversalTable χ).trans ?_
  exact AlgHom.ext fun a ↦ IsLocalization.lift_eq _ a

omit [IsAlgClosed k] hf in
/-- Points of a chart with the same table are equal. -/
theorem algHom_ext_of_map_eq {R : Type u} [CommRing R] [Algebra k R]
    {χ χ' : Localization.Away f →ₐ[k] R}
    (h : (chartUniversalTable b (Localization.Away f)).map χ =
      (chartUniversalTable b (Localization.Away f)).map χ') : χ = χ' :=
  IsLocalization.algHom_ext (Submonoid.powers f)
    ((lift_map_chartUniversalTable χ).symm.trans
      ((congrArg CoordRing.lift h).trans (lift_map_chartUniversalTable χ')))

/-- Points of a chart with the same class are equal. -/
theorem table_unique_class {R : Type u} [CommRing R] [Algebra k R]
    {φ φ' : CoordTable (k := k) b R} (hu : IsUnit (CoordRing.lift φ f))
    (hu' : IsUnit (CoordRing.lift φ' f))
    (h : BundleClass.mk (divisorBundle φ) * BundleClass.baseChange R ξ =
      BundleClass.mk (divisorBundle φ') * BundleClass.baseChange R ξ) : φ = φ' := by
  obtain ⟨ξ, rfl⟩ := BundleClass.mk_surjective ξ
  obtain ⟨e⟩ := BundleClass.mk_eq_mk_iff.1 h
  exact InChart.table_unique hf hu hu' (Bundle.Iso.refl _) e

/-- **Monomorphism**: points of a chart are determined by their classes locally on the base. -/
theorem algHom_ext_of_baseChange_chartClass {R : Type u} [CommRing R] [Algebra k R]
    (χ χ' : Localization.Away f →ₐ[k] R)
    (h : ∀ p : PrimeSpectrum R, ∃ r, r ∉ p.asIdeal ∧
      (letI := χ.toRingHom.toAlgebra
       haveI : IsScalarTower k (Localization.Away f) R :=
        .of_algebraMap_eq fun a ↦ (χ.commutes a).symm
       BundleClass.baseChange (Localization.Away r) (BundleClass.baseChange R (chartClass f ξ))) =
      (letI := χ'.toRingHom.toAlgebra
       haveI : IsScalarTower k (Localization.Away f) R :=
        .of_algebraMap_eq fun a ↦ (χ'.commutes a).symm
       BundleClass.baseChange (Localization.Away r) (BundleClass.baseChange R (chartClass f ξ)))) :
    χ = χ' := by
  have key : ∀ (ψ : Localization.Away f →ₐ[k] R) (S : Type u) [CommRing S] [Algebra k S]
      [Algebra R S] [IsScalarTower k R S],
      (letI := ψ.toRingHom.toAlgebra
       haveI : IsScalarTower k (Localization.Away f) R :=
        .of_algebraMap_eq fun a ↦ (ψ.commutes a).symm
       BundleClass.baseChange S (BundleClass.baseChange R (chartClass f ξ))) =
      BundleClass.mk (divisorBundle ((chartUniversalTable b (Localization.Away f)).map
        ((IsScalarTower.toAlgHom k R S).comp ψ))) * BundleClass.baseChange S ξ := by
    intro ψ S _ _ _ _
    let : Algebra (Localization.Away f) R := ψ.toRingHom.toAlgebra
    have : IsScalarTower k (Localization.Away f) R :=
      .of_algebraMap_eq fun a ↦ (ψ.commutes a).symm
    let : Algebra (Localization.Away f) S :=
      ((IsScalarTower.toAlgHom k R S).comp ψ).toRingHom.toAlgebra
    have : IsScalarTower k (Localization.Away f) S :=
      .of_algebraMap_eq fun a ↦ (((IsScalarTower.toAlgHom k R S).comp ψ).commutes a).symm
    have : IsScalarTower (Localization.Away f) R S := .of_algebraMap_eq fun a ↦ rfl
    rw [BundleClass.baseChange_baseChange, baseChange_chartClass hf]
    rfl
  refine AlgHom.ext fun a ↦ ?_
  rw [← sub_eq_zero]
  refine eq_zero_of_localization (R := R) _ fun P hP ↦ ?_
  obtain ⟨r, hr, heq⟩ := h ⟨P, hP.isPrime⟩
  rw [key χ, key χ'] at heq
  have hS := algHom_ext_of_map_eq (table_unique_class hf
    (isUnit_lift_map_chartUniversalTable _) (isUnit_lift_map_chartUniversalTable _) heq)
  have h0 : algebraMap R (Localization.Away r) (χ a - χ' a) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact AlgHom.congr_fun hS a
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers r) _ _).1 h0
  exact (IsLocalization.map_eq_zero_iff P.primeCompl _ _).2
    ⟨⟨r ^ n, fun hm ↦ hr (hP.isPrime.mem_of_pow_mem n hm)⟩, hn⟩

/-- The points of a chart over `R` give exactly the classes in the chart. -/
theorem inChartClass_iff_exists_algHom {R : Type u} [CommRing R] [Algebra k R]
    {a : C.BundleClass R} :
    InChartClass f ξ a ↔ ∃ χ : Localization.Away f →ₐ[k] R,
      letI := χ.toRingHom.toAlgebra
      haveI : IsScalarTower k (Localization.Away f) R :=
        .of_algebraMap_eq fun c ↦ (χ.commutes c).symm
      BundleClass.baseChange R (chartClass f ξ) = a := by
  constructor
  · rintro ⟨φ, hu, rfl⟩
    obtain ⟨χ, rfl⟩ := exists_algHom_map_eq hu
    let : Algebra (Localization.Away f) R := χ.toRingHom.toAlgebra
    have : IsScalarTower k (Localization.Away f) R :=
      .of_algebraMap_eq fun c ↦ (χ.commutes c).symm
    exact ⟨χ, baseChange_chartClass hf⟩
  · rintro ⟨χ, rfl⟩
    let : Algebra (Localization.Away f) R := χ.toRingHom.toAlgebra
    have : IsScalarTower k (Localization.Away f) R :=
      .of_algebraMap_eq fun c ↦ (χ.commutes c).symm
    exact ⟨_, isUnit_lift_map_chartUniversalTable χ, baseChange_chartClass hf⟩

/-- **Openness**: a class in a chart at a point with values in a field is in it near the point. -/
theorem inChartClass_near {R : Type u} [CommRing R] [Algebra k R] {a : C.BundleClass R}
    {K : Type u} [Field K] [Algebra k K] [Algebra R K] [IsScalarTower k R K]
    (h : InChartClass f ξ (BundleClass.baseChange K a)) :
    ∃ r, algebraMap R K r ≠ 0 ∧
      InChartClass f ξ (BundleClass.baseChange (Localization.Away r) a) := by
  obtain ⟨L, rfl⟩ := BundleClass.mk_surjective a
  obtain ⟨ξ, rfl⟩ := BundleClass.mk_surjective ξ
  rw [BundleClass.baseChange_mk, inChartClass_mk_iff] at h
  obtain ⟨r, hr, hnear⟩ := inChart_near hf h
  refine ⟨r, hr, ?_⟩
  rw [BundleClass.baseChange_mk, inChartClass_mk_iff]
  exact hnear _ (IsLocalization.Away.algebraMap_isUnit r)

omit hf

/-- **Covering**: a class whose untwisting has a chart section lies in a chart. -/
theorem exists_inChartClass {K : Type u} [Field K] [Algebra k K] {a : C.BundleClass K}
    {L : C.Bundle K} {c} (hc : L.IsChartSection c b)
    (h : BundleClass.mk L * BundleClass.baseChange K ξ = a) :
    ∃ f : CoordRing k b, IsGeneratingLocus f ∧ InChartClass f ξ a := by
  obtain ⟨f, hf, hu⟩ := exists_isGeneratingLocus hc
  obtain ⟨e, -⟩ := hc.toIsDivisorSection.exists_iso_divisorBundle
  exact ⟨f, hf, hc.table, hu, by rw [← BundleClass.mk_eq_mk_iff.2 ⟨e⟩, h]⟩

end ClassicalLanglands.Picard.TwoChartCurve
