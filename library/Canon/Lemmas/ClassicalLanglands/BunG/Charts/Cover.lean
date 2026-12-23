/-
The two charts of a curve times an affine scheme.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Product
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists

/-!
# The two charts of a curve over an affine base

For a two-chart cover of a curve `X` over `k` and a `k`-algebra `R` the spectra of `R ⊗ A₀` and
`R ⊗ A₁` are an open pair of `X × Spec R` meeting in the spectrum of `R ⊗ A`, naturally in `R`.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCover.chart₀`, `chart₁`: the charts of `X × Spec R`.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.isOpenPair_chart`,
  `ClassicalLanglands.Picard.TwoChartCover.isPullback_chart`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TopologicalSpace Opposite
open AlgebraicGeometry BeilinsonDrinfeldGrassmannian ClassicalLanglands.CurveBridge
open scoped TensorProduct

namespace ClassicalLanglands.Picard.TwoChartCover

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The inclusion of an affine open subscheme as the spectrum of its functions. -/
theorem fromSpec_comp_hom {U : X.left.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (constants X.hom U)) := by
  have e := IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top _) hU le_top
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at e
  exact e.symm

variable [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- The first chart of the curve. -/
def ι₀ : (Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)) ⟶ X :=
  Over.homMk C.isAffineOpen₀.fromSpec (fromSpec_comp_hom C.isAffineOpen₀)

/-- The second chart of the curve. -/
def ι₁ : (Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k)) ⟶ X :=
  Over.homMk C.isAffineOpen₁.fromSpec (fromSpec_comp_hom C.isAffineOpen₁)

/-- The two charts cover the curve. -/
theorem isOpenPair_ι : IsOpenPair C.ι₀ C.ι₁ where
  left := C.isAffineOpen₀.isOpenImmersion_fromSpec
  right := C.isAffineOpen₁.isOpenImmersion_fromSpec
  covers x := by
    have hx : x ∈ C.U₀ ⊔ C.U₁ := by rw [C.sup_eq_top]; trivial
    rcases hx with hx | hx
    · exact .inl ((C.isAffineOpen₀.range_fromSpec.ge hx : x ∈ Set.range C.isAffineOpen₀.fromSpec))
    · exact .inr ((C.isAffineOpen₁.range_fromSpec.ge hx : x ∈ Set.range C.isAffineOpen₁.fromSpec))

/-- The charts meet in the spectrum of the functions on the intersection. -/
theorem isPullback_ι :
    IsPullback (algHomEquivSpec C.toTwoChartCurve.i₀) (algHomEquivSpec C.toTwoChartCurve.i₁)
      C.ι₀ C.ι₁ := by
  have hW : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  have h₀ := C.isAffineOpen₀.map_fromSpec hW (homOfLE inf_le_left).op
  have h₁ := C.isAffineOpen₁.map_fromSpec hW (homOfLE inf_le_right).op
  have : IsOpenImmersion C.ι₁.left := C.isAffineOpen₁.isOpenImmersion_fromSpec
  have : IsOpenImmersion (algHomEquivSpec C.toTwoChartCurve.i₀).left :=
    @IsOpenImmersion.of_comp _ _ _ (algHomEquivSpec C.toTwoChartCurve.i₀).left
      C.isAffineOpen₀.fromSpec C.isAffineOpen₀.isOpenImmersion_fromSpec
      (h₀.symm ▸ hW.isOpenImmersion_fromSpec)
  refine isPullback_of_preimage (Over.OverMorphism.ext (h₀.trans h₁.symm)) fun z y hy ↦ ?_
  have h : C.ι₀.left z ∈ C.U₀ ⊓ C.U₁ :=
    ⟨C.isAffineOpen₀.range_fromSpec.le ⟨z, rfl⟩, C.isAffineOpen₁.range_fromSpec.le ⟨y, hy⟩⟩
  obtain ⟨w, hw⟩ := hW.range_fromSpec.ge h
  exact ⟨w, C.isAffineOpen₀.fromSpec.isOpenEmbedding.injective ((congr($h₀ w)).trans hw)⟩

variable (R : Type u) [CommRing R] [Algebra k R]

/-- The first chart of `X × Spec R`. -/
def chart₀ : (Spec (.of (R ⊗[k] C.toTwoChartCurve.A₀))).asOver (Spec (.of k)) ⟶
    X ⊗ (Spec (.of R)).asOver (Spec (.of k)) :=
  prodChart C.ι₀ R

/-- The second chart of `X × Spec R`. -/
def chart₁ : (Spec (.of (R ⊗[k] C.toTwoChartCurve.A₁))).asOver (Spec (.of k)) ⟶
    X ⊗ (Spec (.of R)).asOver (Spec (.of k)) :=
  prodChart C.ι₁ R

/-- The charts cover `X × Spec R`. -/
theorem isOpenPair_chart : IsOpenPair (C.chart₀ R) (C.chart₁ R) :=
  isOpenPair_prodChart R C.isOpenPair_ι

/-- The charts meet in the spectrum of the functions on the overlap. -/
theorem isPullback_chart :
    IsPullback (algHomEquivSpec ((C.toTwoChartCurve.res₀ R).restrictScalars k))
      (algHomEquivSpec ((C.toTwoChartCurve.res₁ R).restrictScalars k))
      (C.chart₀ R) (C.chart₁ R) := by
  rw [show (C.toTwoChartCurve.res₀ R).restrictScalars k =
      Algebra.TensorProduct.map (AlgHom.id k R) C.toTwoChartCurve.i₀ from
        Algebra.TensorProduct.ext' fun _ _ ↦ rfl,
    show (C.toTwoChartCurve.res₁ R).restrictScalars k =
      Algebra.TensorProduct.map (AlgHom.id k R) C.toTwoChartCurve.i₁ from
        Algebra.TensorProduct.ext' fun _ _ ↦ rfl]
  exact isPullback_prodChart_inter R C.isPullback_ι

variable {R} {R' : Type u} [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')

/-- The first chart is natural in the parameter ring. -/
theorem map_chart₀ :
    algHomEquivSpec (Algebra.TensorProduct.map f (AlgHom.id k C.toTwoChartCurve.A₀)) ≫
      C.chart₀ R = C.chart₀ R' ≫ (X ◁ algHomEquivSpec f) :=
  algHomEquivSpec_map_prodChart f (by rw [algHomEquivSpec_id, Category.id_comp])

/-- The second chart is natural in the parameter ring. -/
theorem map_chart₁ :
    algHomEquivSpec (Algebra.TensorProduct.map f (AlgHom.id k C.toTwoChartCurve.A₁)) ≫
      C.chart₁ R = C.chart₁ R' ≫ (X ◁ algHomEquivSpec f) :=
  algHomEquivSpec_map_prodChart f (by rw [algHomEquivSpec_id, Category.id_comp])

end ClassicalLanglands.Picard.TwoChartCover
