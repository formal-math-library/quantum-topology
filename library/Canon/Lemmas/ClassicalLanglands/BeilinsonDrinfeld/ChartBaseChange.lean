import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartPoint
import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Charts of a point under change of the base

A localisation of `R ⊗ B`, for an affine open `Spec B` of `X`, is open in `X × Spec R`.  Along a
map `R → R'` the pushout of a chart around a point is a chart around the composite point, and the
pushout of a graph chart is a graph chart.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped TensorProduct

namespace BeilinsonDrinfeldGrassmannian

open Polynomial

section Pushout

variable {R : Type*} [CommRing R]
variable {S R' S' : Type*} [CommRing S] [Algebra R S] [CommRing R'] [Algebra R R'] [CommRing S']
  [Algebra R' S'] [Algebra S S'] [Algebra R S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
  [Algebra.IsPushout R R' S S']

variable (R' S') in
/-- The section of a pushout given by a section. -/
def sectionOfIsPushout (s : S →ₐ[R] R) : S' →ₐ[R'] R' :=
  (baseChangeSection R' s).comp (Algebra.IsPushout.equiv R R' S S').symm.toAlgHom

/-- The section of a pushout extends the section. -/
theorem sectionOfIsPushout_algebraMap (s : S →ₐ[R] R) (a : S) :
    sectionOfIsPushout R' S' s (algebraMap S S' a) = algebraMap R R' (s a) := by
  rw [sectionOfIsPushout, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    Algebra.IsPushout.equiv_symm_algebraMap_right, baseChangeSection_tmul, one_mul]

/-- **A pushout of a graph chart is a graph chart.** -/
theorem IsGraphChart.of_isPushout {x : S} {l : List (S →ₐ[R] R)} (h : IsGraphChart x l) :
    IsGraphChart (algebraMap S S' x) (l.map (sectionOfIsPushout R' S')) := by
  have := (h.baseChange R').map_algEquiv (Algebra.IsPushout.equiv R R' S S')
  rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul, List.map_map] at this
  exact this

end Pushout

end BeilinsonDrinfeldGrassmannian

namespace AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {A R S : Type u} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] [CommRing S]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S]

section OpenImmersion

variable (w : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X) [IsOpenImmersion w.left]

/-- The product of an open immersion with a scheme is an open immersion. -/
theorem isOpenImmersion_whiskerRight_left (T : Over (Spec (CommRingCat.of k))) :
    IsOpenImmersion (w ▷ T).left := by
  have lower : IsPullback (fst X T).left (snd X T).left X.hom T.hom :=
    IsPullback.of_hasPullback X.hom T.hom
  have outer : IsPullback (fst _ T).left ((w ▷ T).left ≫ (snd X T).left) (w.left ≫ X.hom)
      T.hom := by
    rw [← Over.comp_left, whiskerRight_snd, Over.w w]
    exact IsPullback.of_hasPullback _ T.hom
  exact MorphismProperty.of_isPullback (IsPullback.of_bot outer
    (congrArg CommaMorphism.left (whiskerRight_fst w T)).symm lower) inferInstance

variable [Algebra (R ⊗[k] A) S] [IsScalarTower k (R ⊗[k] A) S] [IsScalarTower R (R ⊗[k] A) S]

/-- **A localisation of the product with an affine open is open in the product.** -/
theorem isOpenImmersion_chartMap_of_isLocalizationAway (g : R ⊗[k] A) [IsLocalization.Away g S] :
    IsOpenImmersion (chartMap R w
      ((IsScalarTower.toAlgHom k (R ⊗[k] A) S).comp Algebra.TensorProduct.includeRight)).left := by
  have heq : chartMap R w
      ((IsScalarTower.toAlgHom k (R ⊗[k] A) S).comp Algebra.TensorProduct.includeRight) =
      algHomEquivSpec (IsScalarTower.toAlgHom k (R ⊗[k] A) S) ≫ specTensorHom R A ≫
        (β_ _ _).hom ≫ w ▷ _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [chartMap, specTensorHom, algHomEquivSpec_comp]
    · have : IsScalarTower.toAlgHom k R S =
          (IsScalarTower.toAlgHom k (R ⊗[k] A) S).comp Algebra.TensorProduct.includeLeft :=
        AlgHom.ext fun r => IsScalarTower.algebraMap_apply R (R ⊗[k] A) S r
      simp [chartMap, specTensorHom, ← algHomEquivSpec_comp, this]
  have := isOpenImmersion_whiskerRight_left w ((Spec (.of R)).asOver (Spec (.of k)))
  have h1 : IsOpenImmersion (algHomEquivSpec (IsScalarTower.toAlgHom k (R ⊗[k] A) S)).left :=
    IsOpenImmersion.of_isLocalization g
  rw [heq, Over.comp_left, Over.comp_left, Over.comp_left]
  have h2 : IsIso (specTensorHom (k := k) R A).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (specTensorHom (k := k) R A)))
  have h3 : IsIso (β_ ((Spec (.of R)).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k)))).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (β_ ((Spec (.of R)).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k)))).hom))
  infer_instance

end OpenImmersion

namespace IsPointChart

variable {w : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} {a : A →ₐ[k] S} {I : Type u} [Finite I]
  {x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I} {σ : I → S →ₐ[R] R}
  {R' S' : Type u} [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
  [CommRing S'] [Algebra k S'] [Algebra R' S'] [IsScalarTower k R' S'] [Algebra S S']
  [IsScalarTower k S S'] [Algebra R S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
  [Algebra.IsPushout R R' S S']

open BeilinsonDrinfeldGrassmannian in
/-- **A pushout of a chart around a point is a chart around the composite point.** -/
theorem of_isPushout (h : IsPointChart w a x σ) :
    IsPointChart w ((IsScalarTower.toAlgHom k S S').comp a)
      (algHomEquivSpec (IsScalarTower.toAlgHom k R R') ≫ x)
      (fun i => sectionOfIsPushout R' S' (σ i)) := by
  let f := algHomEquivSpec (IsScalarTower.toAlgHom k R R')
  refine ⟨?_, fun i => ?_⟩
  · let c := chartMap R w a
    let c' := chartMap R' w ((IsScalarTower.toAlgHom k S S').comp a)
    let ψ := algHomEquivSpec (IsScalarTower.toAlgHom k S S')
    have hw : ψ ≫ c = c' ≫ X ◁ f := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [c, c', ψ, chartMap, algHomEquivSpec_comp]
      · have : (IsScalarTower.toAlgHom k S S').comp (IsScalarTower.toAlgHom k R S) =
            (IsScalarTower.toAlgHom k R' S').comp (IsScalarTower.toAlgHom k R R') :=
          AlgHom.ext fun r => (IsScalarTower.algebraMap_apply R S S' r).symm.trans
            (IsScalarTower.algebraMap_apply R R' S' r)
        simp [c, c', ψ, f, chartMap, ← algHomEquivSpec_comp, this]
    have lower : IsPullback (X ◁ f).left (snd X _).left (snd X _).left f.left := by
      refine IsPullback.of_right ?_ (congrArg CommaMorphism.left (whiskerLeft_snd X f))
        (IsPullback.of_hasPullback X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom)
      rw [Over.w f]
      show IsPullback ((X ◁ f).left ≫ (fst X _).left) _ _ _
      rw [← Over.comp_left, whiskerLeft_fst]
      exact IsPullback.of_hasPullback X.hom _
    have outer : IsPullback ψ.left (c'.left ≫ (snd X _).left) (c.left ≫ (snd X _).left) f.left := by
      rw [← Over.comp_left, ← Over.comp_left,
        show c ≫ snd X _ = algHomEquivSpec (IsScalarTower.toAlgHom k R S) from lift_snd _ _,
        show c' ≫ snd X _ = algHomEquivSpec (IsScalarTower.toAlgHom k R' S') from lift_snd _ _]
      exact (isPullback_SpecMap_of_isPushout _ _ _ _
        (CommRingCat.isPushout_iff_isPushout (R := R) (S := S) (R' := R') (S' := S').2
          inferInstance)).flip
    have sq : IsPullback ψ.left c'.left c.left (X ◁ f).left :=
      IsPullback.of_bot outer (congrArg CommaMorphism.left hw) lower
    exact MorphismProperty.of_isPullback sq h.isOpenImmersion
  · rw [coord_comp, h.coord_eq, ← algHomEquivSpec_comp_assoc]
    congr 2
    refine AlgHom.ext fun b => ?_
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, IsScalarTower.coe_toAlgHom']
    exact (sectionOfIsPushout_algebraMap (R' := R') (S' := S') (σ i) (a b)).symm

end IsPointChart

end AlgebraicGeometry.BeilinsonDrinfeld
