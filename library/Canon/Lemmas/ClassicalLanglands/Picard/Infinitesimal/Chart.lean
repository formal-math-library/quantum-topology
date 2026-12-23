import Canon.Lemmas.ClassicalLanglands.Picard.Infinitesimal.Universal
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ChartSectionField
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ChartSectionLift
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Euler
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.TableBundle
import Canon.Lemmas.RingTheory.SmoothOfTangent
import Mathlib.RingTheory.Localization.InvSubmonoid

/-!
# The charts of the Picard functor are smooth of dimension `h¹(O)`

Over a localisation `B` of the ring of tables on `b` at which the canonical section generates,
the bundle of the universal table is universal: it determines the point of `B`, and bundles over
nil thickenings whose reduction is pulled back from it are pulled back from it. So `B` is formally
smooth with tangent spaces of dimension `h¹(O)`, and `Spec` of a basic such `B` is smooth.
-/

open scoped TensorProduct
open CategoryTheory

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

open Bundle

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} {ι : Type u} [Fintype ι]
  [DecidableEq ι] {b : ι → C.A}

omit [IsAlgClosed k] in
/-- The table of a chart section is carried along by isomorphisms. -/
theorem Bundle.IsChartSection.table_map {R : Type u} [CommRing R] [Algebra k R] {L L' : C.Bundle R}
    {c : L.M₀ × L.M₁} (h : L.IsChartSection c b) (e : Iso L L') : (h.map e).table = h.table := by
  refine (FreeQuotient.tableEquiv b).injective (Subtype.ext ?_)
  change (h.map e).table.ideal = h.table.ideal
  rw [(h.map e).ideal_table, h.ideal_table, ← e.equiv_ι₀]
  ext x
  simp only [LinearMap.mem_range, Module.Dual.eval_apply]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f.comp e.equiv.toLinearMap, hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f.comp e.equiv.symm.toLinearMap, by simpa using hf⟩⟩

variable {B : Type u} [CommRing B] [Algebra k B] [Algebra (CoordRing k b) B]
  [IsScalarTower k (CoordRing k b) B] (M : Submonoid (CoordRing k b)) [IsLocalization M B]

variable (b B) in
/-- The universal table over a ring over the ring of tables. -/
noncomputable abbrev chartUniversalTable : CoordTable (k := k) b B :=
  (CoordRing.universalTable k b).map (IsScalarTower.toAlgHom k (CoordRing k b) B)

variable (hgen : (divisorBundle (chartUniversalTable b B)).IsGeneratingSection
  (divisorSection (chartUniversalTable b B)))

include hgen

/-- A point of the ring of a chart pulls the universal bundle back to one with a chart section,
whose table is the pullback of the universal table. -/
theorem exists_isChartSection_pullback {R : Type u} [CommRing R] [Algebra k R] (χ : B →ₐ[k] R) :
    ∃ c, ∃ h : ((divisorBundle (chartUniversalTable b B)).pullback χ).IsChartSection c b,
      h.table = (CoordRing.universalTable k b).map
        (χ.comp (IsScalarTower.toAlgHom k (CoordRing k b) B)) := by
  let := χ.toRingHom.toAlgebra
  have : IsScalarTower k B R := .of_algebraMap_eq fun a ↦ (χ.commutes a).symm
  have h := isChartSection_divisorSection _ hgen
  refine ⟨_, h.baseChange R, (h.table_baseChange R).trans ?_⟩
  rw [table_divisorSection]
  exact CoordTable.ext (LinearMap.ext fun a ↦ funext fun l ↦ rfl)

include M

/-- A point of the ring of a chart is determined by the pullback of the universal bundle. -/
theorem algHom_ext_of_iso_pullback {R : Type u} [CommRing R] [Algebra k R] (χ χ' : B →ₐ[k] R)
    (e : Bundle.Iso ((divisorBundle (chartUniversalTable b B)).pullback χ)
      ((divisorBundle (chartUniversalTable b B)).pullback χ')) : χ = χ' := by
  obtain ⟨c, h, hh⟩ := exists_isChartSection_pullback hgen χ
  obtain ⟨c', h', hh'⟩ := exists_isChartSection_pullback hgen χ'
  have := (CoordRing.homEquivTable k b R).injective
    (hh.symm.trans ((h.table_map e).symm.trans (((h.map e).table_eq h').trans hh')))
  exact IsLocalization.algHom_ext M this

/-- A bundle over a nil thickening whose reduction is a pullback of the universal bundle is one. -/
theorem exists_iso_pullback_of_nilpotent {R R₀ : Type u} [CommRing R] [Algebra k R] [CommRing R₀]
    [Algebra k R₀] (f : R →ₐ[k] R₀) (hf : Function.Surjective f)
    (hnil : RingHom.ker f ≤ nilradical R) (L : C.Bundle R) (χ : B →ₐ[k] R₀)
    (e : Bundle.Iso (L.pullback f) ((divisorBundle (chartUniversalTable b B)).pullback χ)) :
    ∃ χ' : B →ₐ[k] R,
      Nonempty (Bundle.Iso L ((divisorBundle (chartUniversalTable b B)).pullback χ')) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R R₀ := .of_algebraMap_eq fun a ↦ (f.commutes a).symm
  obtain ⟨c₀, h₀, hh₀⟩ := exists_isChartSection_pullback hgen χ
  obtain ⟨c, h⟩ := exists_isChartSection_of_baseChange_nil (L := L) (S := R₀) hf hnil
    ⟨_, h₀.map e.symm⟩
  let ψ := CoordRing.lift h.table
  have hψ : (CoordRing.universalTable k b).map ψ = h.table :=
    (CoordRing.homEquivTable k b R).apply_symm_apply h.table
  have hcomp : f.comp ψ = χ.comp (IsScalarTower.toAlgHom k (CoordRing k b) B) := by
    refine (CoordRing.homEquivTable k b R₀).injective (Eq.trans ?_ hh₀)
    refine Eq.trans ?_ (((h₀.map e.symm).table_eq (h.baseChange R₀)).symm.trans (h₀.table_map _))
    refine Eq.trans ?_ (h.table_baseChange R₀).symm
    rw [← hψ]
    exact CoordTable.ext (LinearMap.ext fun a ↦ funext fun l ↦ rfl)
  have hu : ∀ y : M, IsUnit (ψ y) := fun y ↦ by
    have h1 : IsUnit (f (ψ y)) := by
      rw [← AlgHom.comp_apply, hcomp]
      exact (IsLocalization.map_units B y).map χ
    obtain ⟨v, hv⟩ := hf ↑h1.unit⁻¹
    have hn : IsNilpotent (ψ y * v - 1) := mem_nilradical.1 <| hnil <| by
      rw [RingHom.mem_ker, map_sub, map_mul, hv, map_one, IsUnit.mul_val_inv, sub_self]
    exact isUnit_of_mul_isUnit_left (y := v) (by simpa using hn.isUnit_add_one)
  let χ' : B →ₐ[k] R :=
    { (IsLocalization.lift hu : B →+* R) with
      commutes' := fun a ↦ by
        change IsLocalization.lift hu (algebraMap k B a) = _
        rw [IsScalarTower.algebraMap_apply k (CoordRing k b) B, IsLocalization.lift_eq]
        exact ψ.commutes a }
  obtain ⟨c', h', hh'⟩ := exists_isChartSection_pullback hgen χ'
  refine ⟨χ', ?_⟩
  have htable : h'.table = h.table := by
    rw [hh', ← hψ]
    congr 1
    exact AlgHom.ext fun a ↦ IsLocalization.lift_eq hu a
  obtain ⟨e₁⟩ := h.exists_iso_divisorBundle
  obtain ⟨e₂⟩ := h'.exists_iso_divisorBundle
  rw [htable] at e₂
  exact ⟨e₁.trans e₂.symm⟩

/-- The ring of a chart is formally smooth. -/
theorem formallySmooth_chart : Algebra.FormallySmooth k B :=
  formallySmooth_of_universal _ (fun _ _ _ ↦ algHom_ext_of_iso_pullback M hgen)
    fun _ _ _ _ _ _ ↦ exists_iso_pullback_of_nilpotent M hgen

/-- The point derivations of the ring of a chart at a rational point have dimension `h¹(O)`. -/
theorem finrank_derivation_chart [Algebra B k] [IsScalarTower k B k] :
    Module.finrank k (Derivation k B k) = Module.finrank k
      (C.A ⧸ LinearMap.range (C.i₀.toLinearMap.coprod C.i₁.toLinearMap)) :=
  finrank_derivation_of_universal _ (fun _ _ _ ↦ algHom_ext_of_iso_pullback M hgen)
    fun _ _ _ _ _ _ ↦ exists_iso_pullback_of_nilpotent M hgen

omit M hgen

omit [IsAlgClosed k] in
/-- The first cohomology of the structure bundle on the base field. -/
theorem h1_trivial : (Bundle.trivial C k).h1 = Module.finrank k
    (C.A ⧸ LinearMap.range (C.i₀.toLinearMap.coprod C.i₁.toLinearMap)) := by
  refine LinearEquiv.finrank_eq (Submodule.Quotient.equiv _ _ (TensorProduct.lid k C.A) ?_)
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨⟨p, q⟩, rfl⟩, rfl⟩
    refine ⟨(TensorProduct.lid k C.A₀ p, TensorProduct.lid k C.A₁ q), ?_⟩
    change _ = TensorProduct.lid k C.A (C.res₀ k p + C.res₁ k q)
    rw [map_add, LinearMap.coprod_apply]
    congr 1
    · induction p using TensorProduct.induction_on <;> simp_all
    · induction q using TensorProduct.induction_on <;> simp_all
  · rintro ⟨⟨p, q⟩, rfl⟩
    refine ⟨_, ⟨((1 : k) ⊗ₜ p, (1 : k) ⊗ₜ q), rfl⟩, ?_⟩
    change TensorProduct.lid k C.A (C.res₀ k _ + C.res₁ k _) = _
    simp

/-- The spectrum of a basic chart is smooth of relative dimension `h¹(O)`. -/
theorem smoothOfRelativeDimension_chart (f : CoordRing k b)
    (hgen : (divisorBundle (chartUniversalTable b (Localization.Away f))).IsGeneratingSection
      (divisorSection (chartUniversalTable b (Localization.Away f)))) :
    AlgebraicGeometry.SmoothOfRelativeDimension (Bundle.trivial C k).h1
      (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap k (Localization.Away f)))) := by
  have := C.finiteType
  have := CoordRing.finiteType (k := k) (b := b)
  have : Algebra.FiniteType (CoordRing k b) (Localization.Away f) :=
    IsLocalization.finiteType_of_monoid_fg (.powers f) _
  have : Algebra.FiniteType k (Localization.Away f) := .trans (S := CoordRing k b) ‹_› ‹_›
  have := formallySmooth_chart (.powers f) hgen
  exact AlgebraicGeometry.smoothOfRelativeDimension_of_tangent _ fun {_ _} ↦
    (finrank_derivation_chart (.powers f) hgen).trans h1_trivial.symm

end ClassicalLanglands.Picard.TwoChartCurve
