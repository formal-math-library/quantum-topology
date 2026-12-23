/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Chart.GluedSections
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedBundle

/-!
# The transition of a torsor with points over two charts

Points of a torsor over the two charts of a curve are the sections of trivialisations there, so the
torsor is glued by the function with values in the group by which they differ on the overlap.

## Main definitions

* `HopfAlgebra.AffineTorsor.point`: the point of the total space of a map of algebras.

## Main results

* `ClassicalLanglands.BunG.nonempty_gluedBundle_iso`
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry MonoidalCategory
open HopfAlgebra BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (trivialSection groupPoint)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing L] [Algebra k L]

variable [Algebra.FinitePresentation k H] (T : AffineTorsor k H B)

/-- The point of the total space of a torsor given by a map of algebras. -/
def point (x : T.A →ₐ[k] L) : (Spec (.of L)).asOver (Spec (.of k)) ⟶ T.torsor.tot :=
  algHomEquivSpec x

/-- All points over affine schemes are given by maps of algebras. -/
theorem exists_point_eq (t : (Spec (.of L)).asOver (Spec (.of k)) ⟶ T.torsor.tot) :
    ∃ x, T.point x = t :=
  algHomEquivSpec.surjective t

/-- The image of a point in the base. -/
@[reassoc]
theorem point_proj (x : T.A →ₐ[k] L) : T.point x ≫ T.torsor.proj =
    algHomEquivSpec (x.comp (IsScalarTower.toAlgHom k B T.A)) :=
  (algHomEquivSpec_comp _ _).symm

variable {T} in
/-- Points that lie over a map of algebras are maps over it. -/
theorem apply_algebraMap_of_point_proj {x : T.A →ₐ[k] L} {ψ : B →ₐ[k] L}
    (h : T.point x ≫ T.torsor.proj = algHomEquivSpec ψ) (b : B) : x (algebraMap B T.A b) = ψ b :=
  DFunLike.congr_fun (algHomEquivSpec.injective ((T.point_proj x).symm.trans h)) b

/-- Points restrict along maps of affine schemes. -/
@[reassoc]
theorem comp_point {L' : Type u} [CommRing L'] [Algebra k L'] (φ : L →ₐ[k] L') (x : T.A →ₐ[k] L) :
    algHomEquivSpec φ ≫ T.point x = T.point (φ.comp x) :=
  (algHomEquivSpec_comp _ _).symm

/-- The action of the group on points. -/
theorem lift_point (x : T.A →ₐ[k] L) (g : Points k H L) :
    CartesianMonoidalCategory.lift (T.point x) (groupPoint g) ≫ T.torsor.act =
      T.point (T.isAlgebraCoaction.act x (g : WithConv (H →ₐ[k] L))) :=
  SchemeTorsor.lift_specAct _ _ _

variable {T} {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y} {q : T.torsor.tot ⟶ P.tot}

/-- The point of a trivialisation lies over the base. -/
@[reassoc]
theorem point_trivialSection_proj (φ : T.Trivialisation) :
    T.point (trivialSection φ) ≫ T.torsor.proj = 𝟙 _ := by
  rw [point_proj, ← algHomEquivSpec_id]
  exact congrArg _ (AlgHom.ext (LanglandsSpectral.trivialSection_algebraMap φ))

/-- The point of a translated trivialisation differs by the inverse. -/
theorem point_translateLeft (h : IsBaseChange T.torsor P j q) (g : Points k H B)
    (φ : T.Trivialisation) : T.point (trivialSection (translateLeft g φ)) ≫ q =
      CartesianMonoidalCategory.lift (T.point (trivialSection φ) ≫ q) (groupPoint g⁻¹) ≫ P.act := by
  rw [LanglandsSpectral.trivialSection_translateLeft, ← lift_point, h.lift_act]

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {R : Type u} [CommRing R] [Algebra k R]

open AffineTorsor

variable {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {T : TwoChartTorsor H C.toTwoChartCurve R}
  {q₀ : T.P₀.torsor.tot ⟶ P.tot} {q₁ : T.P₁.torsor.tot ⟶ P.tot}

/-- The points of trivialisations over the charts differ by their transition. -/
theorem IsRealisation.lift_point_trivialSection (h : IsRealisation P T q₀ q₁)
    {φ₀ : T.P₀.Trivialisation} {φ₁ : T.P₁.Trivialisation}
    {g : Points k H (R ⊗[k] C.toTwoChartCurve.A)} (hg : T.IsTransition φ₀ φ₁ g) :
    CartesianMonoidalCategory.lift (algHomEquivSpec ((C.toTwoChartCurve.res₀ R).restrictScalars k) ≫
      T.P₀.point (trivialSection φ₀) ≫ q₀) (groupPoint g) ≫ P.act =
        algHomEquivSpec ((C.toTwoChartCurve.res₁ R).restrictScalars k) ≫
          T.P₁.point (trivialSection φ₁) ≫ q₁ := by
  have key {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {χ : B →ₐ[k] B'}
      {U : AffineTorsor k H B} {U' : AffineTorsor k H B'} (e : AffineTorsor.Hom χ U U')
      (φ : U.Trivialisation) (q : U.torsor.tot ⟶ P.tot) :
      U'.point (trivialSection (e.mapTrivialisation φ)) ≫ e.specMap ≫ q =
        algHomEquivSpec χ ≫ U.point (trivialSection φ) ≫ q := by
    rw [comp_point_assoc, ← LanglandsSpectral.trivialSection_mapTrivialisation e φ,
      ← Category.assoc]
    exact congrArg (· ≫ q) (algHomEquivSpec_comp _ _).symm
  have e₀ := key T.ι₀ φ₀ q₀
  have e₁ := key T.ι₁ φ₁ q₁
  rw [hg, point_translateLeft (T.ι₀.isBaseChange.comp h.isBaseChange₀)] at e₀
  rw [← h.comm] at e₁
  rw [← e₀, e₁, ← P.action.act_mul, ← LanglandsSpectral.groupPoint_mul, inv_mul_cancel, groupPoint,
    Units.val_one, algHomEquivSpec_one, P.action.act_one_point]

/-- **A bundle with points over two charts is glued** by the point of the group by which they
differ. -/
theorem nonempty_gluedBundle_iso
    {σ₀ : (Spec (.of (R ⊗[k] C.toTwoChartCurve.A₀))).asOver (Spec (.of k)) ⟶ P.tot}
    {σ₁ : (Spec (.of (R ⊗[k] C.toTwoChartCurve.A₁))).asOver (Spec (.of k)) ⟶ P.tot}
    (h₀ : σ₀ ≫ P.proj = C.chart₀ R) (h₁ : σ₁ ≫ P.proj = C.chart₁ R)
    {g : Points k H (R ⊗[k] C.toTwoChartCurve.A)}
    (hg : CartesianMonoidalCategory.lift
      (algHomEquivSpec ((C.toTwoChartCurve.res₀ R).restrictScalars k) ≫ σ₀) (groupPoint g) ≫ P.act =
        algHomEquivSpec ((C.toTwoChartCurve.res₁ R).restrictScalars k) ≫ σ₁) :
    Nonempty (gluedBundle C g ≅ (⟨_, P⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k))))) := by
  obtain ⟨T, q₀, q₁, h⟩ := exists_isRealisation_family C P
  obtain ⟨φ⟩ := ((h.isGluedBy h₀ h₁ hg.symm).nonempty_hom_iff (f := AlgHom.id k R)
    (TwoChartTorsor.isGluedBy_iff.2 ⟨_, _, TwoChartTorsor.isTransition_glue g⟩)).2
      ⟨1, 1, by rw [map_one, map_one, one_mul, mul_one, paramMap_id]⟩
  let m : gluedBundle C g ⟶ (⟨_, P⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) :=
    (⟨P, q₀, q₁, h⟩ : Model T).map (gluedModel C g) φ
  have : IsIso (Bun.toBase.map m) := by
    rw [show Bun.toBase.map m = 𝟙 _ from algHomEquivSpec_id]
    exact IsIso.id ((Spec (.of R)).asOver (Spec (.of k)))
  have : IsIso m := Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := Bun.toBase) m
  exact ⟨asIso m⟩

end ClassicalLanglands.BunG
