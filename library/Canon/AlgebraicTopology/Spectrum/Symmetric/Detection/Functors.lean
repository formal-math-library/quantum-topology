import Canon.AlgebraicTopology.Spectrum.Symmetric.Detection

open CategoryTheory OnePoint
open scoped Matrix

universe u

namespace SymmetricSpectrum.ReplacementSetting

open MatrixGroupSpectrum (permGroup)

open Simplicial MonoidalCategory in
structure SpaceRealization
    (T : ReplacementSetting.{_, _, u} (MatrixGroupSpectrum.{u} ℝ permGroup))
    extends T.Realization where
  levelIso (m : ℕ) (X : MatrixGroupSpectrum.{u} ℝ permGroup) :
    (T.level m).obj X ≅ TopCat.of (X.level m)
  levelIso_natural (m : ℕ) {X Y : MatrixGroupSpectrum.{u} ℝ permGroup} (f : X ⟶ Y) :
    (T.level m).map f ≫ (levelIso m Y).hom =
      (levelIso m X).hom ≫ TopCat.ofHom (MatrixGroupSpectrum.levelMap f m).1
  sing_act (m : ℕ) (X : MatrixGroupSpectrum.{u} ℝ permGroup) (γ : Equiv.Perm (Fin m)) :
    ((sing.obj X).act m γ).hom ≫ (singLevel m X).hom ≫ TopCat.toSSet.map (levelIso m X).hom =
      (singLevel m X).hom ≫ TopCat.toSSet.map (levelIso m X).hom ≫
        TopCat.toSSet.map (TopCat.ofHom ⟨X.act m ⟨Matrix.permMatrixHom γ, γ, rfl⟩,
          (X.continuous_act m).comp (continuous_const.prodMk continuous_id)⟩)
  sing_base (m : ℕ) (X : MatrixGroupSpectrum.{u} ℝ permGroup) (k : SimplexCategoryᵒᵖ)
    (u : (𝟙_ SSet.{u}).obj k) :
    TopCat.toSSetObjEquiv _ k ((TopCat.toSSet.map (levelIso m X).hom).app k
      ((singLevel m X).hom.app k (((sing.obj X).base m).app k u))) =
        ContinuousMap.const _ (X.base m)
  sing_σ (m : ℕ) (X : MatrixGroupSpectrum.{u} ℝ permGroup) (k : SimplexCategoryᵒᵖ)
    (x : ((sing.obj X).X m).obj k) (t : (Δ[1] : SSet.{u}).obj k)
    (p : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) :
    TopCat.toSSetObjEquiv _ k ((TopCat.toSSet.map (levelIso (m + 1) X).hom).app k
      ((singLevel (m + 1) X).hom.app k (((sing.obj X).σ m).app k (x, t)))) p =
        X.σ m 1 (m + 1) rfl (TopCat.toSSetObjEquiv _ k
          ((TopCat.toSSet.map (levelIso m X).hom).app k ((singLevel m X).hom.app k x)) p)
          (OnePoint.circleToSphere (_root_.stdSimplex.map (SSet.stdSimplex.asOrderHom t) p))

end SymmetricSpectrum.ReplacementSetting

namespace SSet.SymmetricSpectrum

structure FlatResolution (IsFlat : ObjectProperty SSet.SymmetricSpectrum.{u}) where
  functor : SSet.SymmetricSpectrum.{u} ⥤ SSet.SymmetricSpectrum.{u}
  r : functor ⟶ 𝟭 _
  flat (A : SSet.SymmetricSpectrum.{u}) : IsFlat (functor.obj A)
  levelEquivalence (A : SSet.SymmetricSpectrum.{u}) : levelEquivalences (r.app A)
  isIso_zero (A : SSet.SymmetricSpectrum.{u}) : IsIso (Hom.app (r.app A) 0)

namespace FlatResolution

open MatrixGroupSpectrum (permGroup)

variable {IsFlat : ObjectProperty SSet.SymmetricSpectrum.{u}} (F : FlatResolution IsFlat)
  {C : Type*} [Category C] {S : _root_.SymmetricSpectrum.ReplacementSetting.{_, _, u} C}
  (R : S.Realization)

def realize : C ⥤ C := R.sing ⋙ F.functor ⋙ R.real

def realizeπ : R.sing ⋙ F.functor ⋙ R.real ⟶ 𝟭 C :=
  Functor.whiskerLeft R.sing (Functor.whiskerRight F.r R.real ≫ R.real.leftUnitor.hom) ≫
    R.adj.counit

variable [OrthogonalSpectrum.toSymmetric.{u}.IsRightAdjoint]
  {T : _root_.SymmetricSpectrum.ReplacementSetting.{_, _, u}
    (MatrixGroupSpectrum.{u} ℝ permGroup)}

noncomputable def orthogonalDetection (R : T.SpaceRealization) :
    MatrixGroupSpectrum.{u} ℝ permGroup ⥤ MatrixGroupSpectrum.{u} ℝ permGroup :=
  F.realize R.toRealization ⋙ OrthogonalSpectrum.prolongation ⋙ OrthogonalSpectrum.toSymmetric

noncomputable def simplicialDetection (R : T.SpaceRealization) :
    SSet.SymmetricSpectrum.{u} ⥤ SSet.SymmetricSpectrum.{u} :=
  F.functor ⋙ R.real ⋙ OrthogonalSpectrum.prolongation ⋙ OrthogonalSpectrum.toSymmetric ⋙ R.sing

end FlatResolution

end SSet.SymmetricSpectrum
