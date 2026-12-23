import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Genus
import Canon.Lemmas.ClassicalLanglands.LocalSystemCohomology.ChartForms
import Canon.Lemmas.ClassicalLanglands.LocalSystemCohomology.ProjectiveCurve

/-!
# The first de Rham cohomology of a projective curve

For a local system over a field on a smooth projective curve of genus `g`, the first de Rham
cohomology of the trivial representation has dimension `2 g`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.finrank_functionDiff`: the functions on the
  overlap of two charts modulo those of the charts, after extension of the field.
* `LocalSystemCohomology.finrank_deRhamCohomology_one`.
-/

noncomputable section

universe w w' u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood KaehlerDifferential Module
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.CurveBridge (constants)
open ClassicalLanglands.DetCohomology.Lattice ClassicalLanglands.DetCohomology.Trace
  ClassicalLanglands.Picard DeRhamPairing LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

namespace AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

variable {K : Type u} [Field K] [Algebra k K]

/-- The functions on the overlap of two charts modulo those of the charts have the same dimension
after extension of the field. -/
theorem finrank_functionDiff {Y : Over (Spec (CommRingCat.of K))} (π : Y.left ⟶ X.left)
    (hπ : IsPullback π Y.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (C : TwoChartCover X.hom) :
    let U₀ := π ⁻¹ᵁ C.U₀
    let U₁ := π ⁻¹ᵁ C.U₁
    letI := (constants Y.hom U₀).toAlgebra
    letI := (constants Y.hom U₁).toAlgebra
    letI := (constants Y.hom (U₀ ⊓ U₁)).toAlgebra
    letI := (Y.left.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op).hom.toAlgebra
    letI := (Y.left.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op).hom.toAlgebra
    haveI : IsScalarTower K Γ(Y.left, U₀) Γ(Y.left, U₀ ⊓ U₁) :=
      .of_algebraMap_eq fun c => (CurveBridge.map_constants Y.hom inf_le_left c).symm
    haveI : IsScalarTower K Γ(Y.left, U₁) Γ(Y.left, U₀ ⊓ U₁) :=
      .of_algebraMap_eq fun c => (CurveBridge.map_constants Y.hom inf_le_right c).symm
    finrank K (Γ(Y.left, U₀ ⊓ U₁) ⧸
        LinearMap.range (functionDiff K Γ(Y.left, U₀) Γ(Y.left, U₁) Γ(Y.left, U₀ ⊓ U₁))) =
      finrank k (C.toTwoChartCurve.A ⧸ (LinearMap.range C.toTwoChartCurve.i₀.toLinearMap ⊔
        LinearMap.range C.toTwoChartCurve.i₁.toLinearMap)) := by
  intro U₀ U₁
  have hC : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  let _ := (constants Y.hom U₀).toAlgebra
  let _ := (constants Y.hom U₁).toAlgebra
  let _ := (constants Y.hom (U₀ ⊓ U₁)).toAlgebra
  let _ := (Y.left.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op).hom.toAlgebra
  let _ := (Y.left.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op).hom.toAlgebra
  have : IsScalarTower K Γ(Y.left, U₀) Γ(Y.left, U₀ ⊓ U₁) :=
    .of_algebraMap_eq fun c => (CurveBridge.map_constants Y.hom inf_le_left c).symm
  have : IsScalarTower K Γ(Y.left, U₁) Γ(Y.left, U₀ ⊓ U₁) :=
    .of_algebraMap_eq fun c => (CurveBridge.map_constants Y.hom inf_le_right c).symm
  let _ : Algebra k Γ(Y.left, U₀) := groundAlgebra k Y U₀
  let _ : Algebra k Γ(Y.left, U₁) := groundAlgebra k Y U₁
  let _ : Algebra k Γ(Y.left, U₀ ⊓ U₁) := groundAlgebra k Y (U₀ ⊓ U₁)
  have : IsScalarTower k K Γ(Y.left, U₀) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k K Γ(Y.left, U₁) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k K Γ(Y.left, U₀ ⊓ U₁) := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra C.toTwoChartCurve.A₀ Γ(Y.left, U₀) := (π.app C.U₀).hom.toAlgebra
  let _ : Algebra C.toTwoChartCurve.A₁ Γ(Y.left, U₁) := (π.app C.U₁).hom.toAlgebra
  let _ : Algebra C.toTwoChartCurve.A Γ(Y.left, U₀ ⊓ U₁) := (π.app (C.U₀ ⊓ C.U₁)).hom.toAlgebra
  have : IsScalarTower k C.toTwoChartCurve.A₀ Γ(Y.left, U₀) :=
    .of_algebraMap_eq fun c => (app_algebraMap π hπ C.U₀ c).symm
  have : IsScalarTower k C.toTwoChartCurve.A₁ Γ(Y.left, U₁) :=
    .of_algebraMap_eq fun c => (app_algebraMap π hπ C.U₁ c).symm
  have : IsScalarTower k C.toTwoChartCurve.A Γ(Y.left, U₀ ⊓ U₁) :=
    .of_algebraMap_eq fun c => (app_algebraMap π hπ (C.U₀ ⊓ C.U₁) c).symm
  have : Algebra.IsPushout k K C.toTwoChartCurve.A₀ Γ(Y.left, U₀) :=
    isPushout_sections π hπ C.isAffineOpen₀
  have : Algebra.IsPushout k K C.toTwoChartCurve.A₁ Γ(Y.left, U₁) :=
    isPushout_sections π hπ C.isAffineOpen₁
  have : Algebra.IsPushout k K C.toTwoChartCurve.A Γ(Y.left, U₀ ⊓ U₁) :=
    isPushout_sections π hπ hC
  exact finrank_functionDiff_of_isPushout
    (fun a => (app_restrictSections π inf_le_left a).symm)
    (fun a => (app_restrictSections π inf_le_right a).symm)

/-- The first hypercohomology of the trivial bundle on the curve after extension of the field,
through two charts and their residue. -/
theorem finrank_hypercohomology_one_of_field (C : TwoChartCover X.hom)
    (R : ChartDuality (mulUnit k (coordUnit C.toTwoChartCurve)) C.toTwoChartCurve.i₀.toLinearMap
      C.toTwoChartCurve.i₁.toLinearMap (kaehlerMap C.toTwoChartCurve.i₀)
      (kaehlerMap C.toTwoChartCurve.i₁))
    (hR : ∀ a w, R.B a w = R.B 1 (a • w)) (hexact : ∀ a, R.B 1 (D k C.toTwoChartCurve.A a) = 0)
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))}
    (c : P.ConnectionAlongFst)
    (hplus : CochainComplex.IsStrictlyGE (HomologicalComplex.double
      (c.covariantDerivative (A := CommRingCat.of K) (𝟙 _) (FDComod.unitObj k H))
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 0) :
    finrank K (doubleHypercohomology
        (c.covariantDerivative (A := CommRingCat.of K) (𝟙 _) (FDComod.unitObj k H)) hplus 1) =
      2 * finrank k (C.toTwoChartCurve.A ⧸ (LinearMap.range C.toTwoChartCurve.i₀.toLinearMap ⊔
        LinearMap.range C.toTwoChartCurve.i₁.toLinearMap)) := by
  let S := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  let sK : S.left ⟶ Spec (CommRingCat.of K) := 𝟙 _
  let π := (CartesianMonoidalCategory.fst X S).left
  let Y := (X ⊗ S).left
  let f := (CartesianMonoidalCategory.snd X S).left
  let U₀ := π ⁻¹ᵁ C.U₀
  let U₁ := π ⁻¹ᵁ C.U₁
  let _ := (constants f U₀).toAlgebra
  let _ := (constants f U₁).toAlgebra
  let _ := (constants f (U₀ ⊓ U₁)).toAlgebra
  let _ := (Y.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op).hom.toAlgebra
  let _ := (Y.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op).hom.toAlgebra
  have : IsScalarTower K Γ(Y, U₀) Γ(Y, U₀ ⊓ U₁) :=
    .of_algebraMap_eq fun c => (CurveBridge.map_constants f inf_le_left c).symm
  have : IsScalarTower K Γ(Y, U₁) Γ(Y, U₀ ⊓ U₁) :=
    .of_algebraMap_eq fun c => (CurveBridge.map_constants f inf_le_right c).symm
  have hπ : IsPullback π f X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨hU₀, hU₁, hcover, ht₀, ht₁⟩ := preimage_twoChartCover (Y := Over.mk f) π hπ C
  obtain ⟨hi₀, hi₁, v, ρ, hv₀, hv₁, hρ, -⟩ :=
    exists_chartResidue (Y := Over.mk f) π hπ C R hR hexact
  obtain ⟨θ₀, hθ₀⟩ := exists_isFormsMap S.hom (X := X) hU₀
  obtain ⟨θ₁, hθ₁⟩ := exists_isFormsMap S.hom (X := X) hU₁
  obtain ⟨θ, hθ⟩ := exists_isFormsMap S.hom (X := X) (W := U₀ ⊓ U₁)
    (Eq.subst (motive := IsAffineOpen) ht₀.symm (hU₀.basicOpen _))
  have : IsLocalization.Away (π.app C.U₀ C.t) Γ(Y, U₀ ⊓ U₁) :=
    hU₀.isLocalization_of_eq_basicOpen (π.app C.U₀ C.t) (homOfLE inf_le_left) ht₀
  have : IsLocalization.Away (π.app C.U₁ C.s) Γ(Y, U₀ ⊓ U₁) :=
    hU₁.isLocalization_of_eq_basicOpen (π.app C.U₁ C.s) (homOfLE inf_le_right) ht₁
  have : Y.IsSeparated := LocalSystemPoint.isSeparated_product (X := X) (CommAlgCat.of k K)
  have h := finrank_hypercohomology_one (A := CommRingCat.of K) sK c (Field.toIsField K)
    (LocalSystemCohomology.bijective_globalScalars_snd (CommAlgCat.of k K)).2
    (fun r => (presheaf_map_globalScalars S.hom U₀ r).symm)
    (fun r => (presheaf_map_globalScalars S.hom U₁ r).symm)
    (fun r => (presheaf_map_globalScalars S.hom (U₀ ⊓ U₁) r).symm)
    (fun _ => rfl) (fun _ => rfl) hθ₀ hθ₁ hθ hρ
    (hasFormFrames S.hom P _) hU₀ hU₁ hcover hi₀ hi₁ hv₀ hv₁ hplus
  exact h.trans (congrArg (2 * ·) (finrank_functionDiff (Y := Over.mk f) π hπ C))

end AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

namespace LocalSystemCohomology

variable [CharZero k]

/-- The same for a ring that is a field. -/
theorem finrank_hypercohomology_one_of_isField {K : Type u} [CommRing K] (hK : IsField K)
    [Algebra k K] (C : TwoChartCover X.hom)
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))}
    (c : P.ConnectionAlongFst)
    (hplus : CochainComplex.IsStrictlyGE (HomologicalComplex.double
      (c.covariantDerivative (A := CommRingCat.of K) (𝟙 _) (FDComod.unitObj k H))
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 0) :
    finrank K (doubleHypercohomology
        (c.covariantDerivative (A := CommRingCat.of K) (𝟙 _) (FDComod.unitObj k H)) hplus 1) =
      2 * finrank k (C.toTwoChartCurve.A ⧸ (LinearMap.range C.toTwoChartCurve.i₀.toLinearMap ⊔
        LinearMap.range C.toTwoChartCurve.i₁.toLinearMap)) := by
  obtain ⟨F, rfl⟩ : ∃ F : Field K, F.toCommRing = ‹CommRing K› := ⟨hK.toField, rfl⟩
  obtain ⟨R, hR⟩ := exists_functionDuality C.toTwoChartCurve
  exact SchemeTorsor.ConnectionAlongFst.finrank_hypercohomology_one_of_field C R hR.1 hR.2 c hplus

/-- **On a smooth projective curve of genus `g` the first cohomology of the trivial representation
has dimension `2 g`.** -/
theorem finrank_deRhamCohomology_one [HasDerivedCategory.{w} X.left.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))]
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) :
    finrank A.toBunPoint.algebra (A.deRhamCohomology (FDComod.unitObj k H) 1) =
      2 * finrank k (Scheme.Modules.cohomologyModule X.hom
        (SheafOfModules.unit X.left.ringCatSheaf) 1) := by
  obtain ⟨C⟩ := AlgebraicGeometry.DetCohomology.nonempty_twoChartCover X.hom
  rw [C.finrank_cohomology_one_unit]
  exact finrank_hypercohomology_one_of_isField hA C A.connection
    ((CochainComplex.isStrictlyGE_iff _ _).2 fun _ _ =>
      HomologicalComplex.isZero_double_X _ _ _ (by omega) (by omega))

end LocalSystemCohomology

end
