/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.CurveGrassmannian
import Canon.Lemmas.ClassicalLanglands.BunG.Linked.PointTransition
import Canon.Lemmas.FurtherProofs.BundlePicard.WordCocycle
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.Vacua

/-!
# Glued bundles in the affine Grassmannian

A bundle glued by a point of the group over the overlap of two charts of a curve has a
trivialisation over the first chart.  If this chart is the complement of a rational point, then the bundle lies in
the affine Grassmannian at the point.

## Main definitions

* `ClassicalLanglands.CurveGrassmannian.glued`: the glued bundle with its trivialisation.
* `ClassicalLanglands.CurveGrassmannian.gluedHom`: maps of glued bundles that respect them.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open HopfAlgebra BeilinsonDrinfeldGrassmannian ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (trivialSection)
open StackVerlinde.Bridge (puncture)

namespace ClassicalLanglands.CurveGrassmannian

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X} (hC : C.U₀ = puncture x)
  {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']

include hC in
variable (R) in
/-- The complement of the point in a family of curves maps to the first chart. -/
theorem exists_puncture_hom :
    ∃ e : Over.mk ((punctureAt x ((Spec (.of R)).asOver (Spec (.of ℂ)))).ι ≫
        (X ⊗ (Spec (.of R)).asOver (Spec (.of ℂ))).hom) ⟶
          (Spec (.of (R ⊗[ℂ] C.toTwoChartCurve.A₀))).asOver (Spec (.of ℂ)),
      e ≫ C.chart₀ R = Over.homMk (punctureAt x _).ι := by
  have hc : IsOpenImmersion (C.chart₀ R).left := (C.isOpenPair_chart R).left
  have h : Set.range (punctureAt x ((Spec (.of R)).asOver (Spec (.of ℂ)))).ι ⊆
      Set.range (C.chart₀ R).left := by
    rw [Scheme.Opens.range_ι]
    intro y hy
    obtain ⟨q, hq⟩ : (fst X _).left y ∈ Set.range C.ι₀.left :=
      C.isAffineOpen₀.range_fromSpec.ge (hC.ge hy)
    exact (Scheme.exists_preimage_of_isPullback ((isPullback_prodChart C.ι₀ R).map (Over.forget _))
      y q hq.symm).imp fun _ h => h.1
  exact ⟨Over.homMk (IsOpenImmersion.lift (C.chart₀ R).left _ h)
    ((congrArg (_ ≫ ·) (Over.w (C.chart₀ R)).symm).trans (IsOpenImmersion.lift_fac_assoc _ _ h _)),
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ h)⟩

/-- The trivialisation of a glued bundle over the complement of the point. -/
def gluedSection (g : Points ℂ H (R ⊗[ℂ] C.toTwoChartCurve.A)) :
    Over.mk ((punctureAt x ((Spec (.of R)).asOver (Spec (.of ℂ)))).ι ≫
      (X ⊗ (Spec (.of R)).asOver (Spec (.of ℂ))).hom) ⟶ (gluedModel C g).E.tot :=
  (exists_puncture_hom hC R).choose ≫ (TwoChartTorsor.glue _ g).P₀.point
    (trivialSection (TwoChartTorsor.trivialisation₀ g)) ≫ (gluedModel C g).q₀

/-- The trivialisation lies over the complement of the point. -/
theorem gluedSection_proj (g : Points ℂ H (R ⊗[ℂ] C.toTwoChartCurve.A)) :
    gluedSection hC g ≫ (gluedModel C g).E.proj = Over.homMk (punctureAt x _).ι := by
  rw [gluedSection, Category.assoc, Category.assoc,
    (gluedModel C g).isRealisation.isBaseChange₀.isPullback.w,
    AffineTorsor.point_trivialSection_proj_assoc]
  exact (exists_puncture_hom hC R).choose_spec

/-- The bundle glued by a point of the group, with its trivialisation over the first chart. -/
def glued (g : Points ℂ H (R ⊗[ℂ] C.toTwoChartCurve.A)) :
    CurveGrassmannian x ((Spec (.of H)).asOver (Spec (.of ℂ))) where
  bundle := gluedBundle C g
  triv := gluedSection hC g
  triv_proj := gluedSection_proj hC g

variable (f : R →ₐ[ℂ] R') {g : Points ℂ H (R ⊗[ℂ] C.toTwoChartCurve.A)}
    {g' : Points ℂ H (R' ⊗[ℂ] C.toTwoChartCurve.A)}
    {u₁ : Points ℂ H (R' ⊗[ℂ] C.toTwoChartCurve.A₁)}

/-- The trivialisations of glued bundles agree. -/
theorem gluedSection_comp
    (h : C.toTwoChartCurve.Carries 1 u₁ (paramMap H C.toTwoChartCurve.A f g) g') :
    gluedSection hC g' ≫ (Bun.Hom.map (gluedMap C f h)).hom =
      punctureMap x (algHomEquivSpec f) ≫ gluedSection hC g := by
  have hc : IsOpenImmersion (C.chart₀ R).left := (C.isOpenPair_chart R).left
  have hφ := ((TwoChartTorsor.isTransition_glue g).exists_hom
    (TwoChartTorsor.isTransition_glue g') f 1 u₁ h).choose_spec.1
  set φ := ((TwoChartTorsor.isTransition_glue g).exists_hom
    (TwoChartTorsor.isTransition_glue g') f 1 u₁ h).choose
  rw [AffineTorsor.translateLeft_one] at hφ
  obtain ⟨-, h₁, -⟩ := (gluedModel C g).map_spec (gluedModel C g') φ
  have h₂ : (TwoChartTorsor.glue _ g').P₀.point
      (trivialSection (TwoChartTorsor.trivialisation₀ g')) ≫ φ.hom₀.specMap =
        algHomEquivSpec (Algebra.TensorProduct.map f (AlgHom.id ℂ _)) ≫
          (TwoChartTorsor.glue _ g).P₀.point
            (trivialSection (TwoChartTorsor.trivialisation₀ g)) := by
    rw [AffineTorsor.comp_point, ← LanglandsSpectral.trivialSection_mapTrivialisation φ.hom₀, hφ]
    exact (algHomEquivSpec_comp _ _).symm
  have h₃ : (exists_puncture_hom hC R').choose ≫
      algHomEquivSpec (Algebra.TensorProduct.map f (AlgHom.id ℂ _)) =
        punctureMap x (algHomEquivSpec f) ≫ (exists_puncture_hom hC R).choose := by
    refine Over.OverMorphism.ext ((cancel_mono (C.chart₀ R).left).1
      (congrArg CommaMorphism.left (?_ : (_ ≫ _) ≫ C.chart₀ R = (_ ≫ _) ≫ C.chart₀ R)))
    rw [Category.assoc, Category.assoc, C.map_chart₀, (exists_puncture_hom hC R).choose_spec,
      ← Category.assoc, (exists_puncture_hom hC R').choose_spec, punctureMap_comp]
  have h₄ (m : (gluedModel C g').E.tot ⟶ (gluedModel C g).E.tot)
      (hm : (gluedModel C g').q₀ ≫ m = φ.hom₀.specMap ≫ (gluedModel C g).q₀) :
      gluedSection hC g' ≫ m = punctureMap x (algHomEquivSpec f) ≫ gluedSection hC g := by
    rw [gluedSection, gluedSection, Category.assoc, Category.assoc, hm, reassoc_of% h₂,
      reassoc_of% h₃]
  exact h₄ _ h₁

/-- **Maps of glued bundles that respect the trivialisations** are given by points of the group over
the second chart. -/
def gluedHom (h : C.toTwoChartCurve.Carries 1 u₁ (paramMap H C.toTwoChartCurve.A f g) g') :
    glued hC g' ⟶ glued hC g where
  map := gluedMap C f h
  triv_map := gluedSection_comp hC f h

end ClassicalLanglands.CurveGrassmannian
