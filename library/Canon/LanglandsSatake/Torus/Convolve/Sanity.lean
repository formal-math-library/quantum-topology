import Canon.LanglandsSatake.Torus.Convolve
import Canon.LanglandsSatake.Torus.TwistedExterior.Sanity
import Canon.LanglandsStatement.Satake.Torus.Sanity
import Canon.Lemmas.LanglandsSatake.Torus.ConvolveDirectImage
import Canon.Lemmas.LanglandsStatement.Torus.CocharacterPoint
import Canon.Lemmas.LanglandsStatement.Torus.Stalks

/-!
# Tests for the convolution of objects of the Satake category of a torus
-/

noncomputable section

set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 2000

universe w w' u

open CategoryTheory MonoidalCategory Limits LanglandsStatement

namespace LanglandsSatake.ConvolveTests

open scoped Classical
open LanglandsSatake.Torus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- The stalks of a delta module. -/
abbrev deltaStalks (a : TorusGrassmannianPoints k M) :
    (stalks k M).obj (TorusSatakeCat.delta a) ≅
      (GradedObject.single a).obj (𝟙_ (ModuleCat.{u} k)) :=
  TorusSatakeCat.stalksDeltaIso a

/-- The stalks of a convolution of two delta modules. -/
def deltaConvolveStalks (a b y : TorusGrassmannianPoints k M) :
    (stalks k M).obj (convolve (TorusSatakeCat.delta a) (TorusSatakeCat.delta b)) y ≅
      convolution ((GradedObject.single a).obj (𝟙_ (ModuleCat.{u} k)))
        ((GradedObject.single b).obj (𝟙_ (ModuleCat.{u} k))) y :=
  (GradedObject.eval y).mapIso ((IsTorusSatakeFamily (k := k) (M := M)).ι.mapIso
      ((familyEquivalence k M).unitIso.app ⟨_, isTorusSatakeFamily_convolution
        (TorusSatakeCat.delta a) (TorusSatakeCat.delta b)⟩).symm ≪≫
    convolutionMapIso.{u} (deltaStalks a) (deltaStalks b))

/-- A summand that vanishes off one point. -/
theorem isZero_summand {a b : TorusGrassmannianPoints k M} {q : TwistedPoints k M}
    (h : q ≠ TwistedPoints.ofPair a b) :
    IsZero (twistedExterior ((GradedObject.single a).obj (𝟙_ (ModuleCat.{u} k)))
      ((GradedObject.single b).obj (𝟙_ (ModuleCat.{u} k))) q) := by
  by_cases ha : TwistedPoints.basePoint q = a
  · have hb : TwistedPoints.fibrePoint q ≠ b := fun hb => h (TwistedPoints.ext
      (ha.trans (TwistedPoints.basePoint_ofPair a b).symm)
      (hb.trans (TwistedPoints.fibrePoint_ofPair a b).symm))
    have := ModuleCat.subsingleton_of_isZero
      (GradedObject.isInitialSingleObjApply b (𝟙_ (ModuleCat.{u} k)) _ hb).isZero
    exact @ModuleCat.isZero_of_subsingleton k _ _
      (inferInstanceAs (Subsingleton (TensorProduct k _ _)))
  · have := ModuleCat.subsingleton_of_isZero
      (GradedObject.isInitialSingleObjApply a (𝟙_ (ModuleCat.{u} k)) _ ha).isZero
    exact @ModuleCat.isZero_of_subsingleton k _ _
      (inferInstanceAs (Subsingleton (TensorProduct k _ _)))

/-! ### Tests -/

/-- The convolution of the delta modules at `a` and `b` vanishes away from `a + b`. -/
theorem isZero_stalks_convolve_delta {a b y : TorusGrassmannianPoints k M} (h : y ≠ a + b) :
    IsZero ((stalks k M).obj (convolve (TorusSatakeCat.delta a) (TorusSatakeCat.delta b)) y) := by
  refine IsZero.of_iso ?_ (deltaConvolveStalks a b y)
  rw [IsZero.iff_id_eq_zero]
  refine GradedObject.mapObj_ext _ _ _ _ fun q hq => ?_
  refine (isZero_summand fun he => h ?_).eq_of_src _ _
  rw [← hq, he, TwistedPoints.convolutionMap_ofPair]

/-- The convolution of the delta modules at `a` and `b` is a line at `a + b`. -/
theorem nonempty_stalks_convolve_delta (a b : TorusGrassmannianPoints k M) :
    Nonempty ((stalks k M).obj (convolve (TorusSatakeCat.delta a) (TorusSatakeCat.delta b))
      (a + b) ≅ 𝟙_ (ModuleCat.{u} k)) := by
  refine ⟨deltaConvolveStalks a b (a + b) ≪≫ Iso.trans
    { hom := GradedObject.descMapObj _ _ fun q _ =>
        if h : q = TwistedPoints.ofPair a b then eqToHom (by rw [h]) else 0
      inv := GradedObject.ιMapObj _ TwistedPoints.convolutionMap
        (TwistedPoints.ofPair a b) (a + b) (TwistedPoints.convolutionMap_ofPair a b)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
    (tensorIso (GradedObject.singleObjApplyIsoOfEq a (𝟙_ (ModuleCat.{u} k)) _
        (TwistedPoints.basePoint_ofPair a b))
      (GradedObject.singleObjApplyIsoOfEq b (𝟙_ (ModuleCat.{u} k)) _
        (TwistedPoints.fibrePoint_ofPair a b)) ≪≫ λ_ _)⟩
  · refine GradedObject.mapObj_ext _ _ _ _ fun q hq => ?_
    by_cases h : q = TwistedPoints.ofPair a b
    · subst h
      simp
    · exact (isZero_summand h).eq_of_src _ _
  · simp

section Lattice

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The convolution of the delta modules at `t^λ` and `t^μ` sits at `t^(λ+μ)`. -/
theorem nonempty_stalks_convolve_cocharacters (lam mu : M →+ ℤ) :
    Nonempty ((stalks k M).obj (convolve (TorusSatakeCat.delta (cocharacterPoint k lam))
      (TorusSatakeCat.delta (cocharacterPoint k mu))) (cocharacterPoint k (lam + mu)) ≅
        𝟙_ (ModuleCat.{u} k)) := by
  rw [cocharacterPoint_map_add]
  exact nonempty_stalks_convolve_delta _ _

/-- It is not the delta module at `t^λ` unless `μ = 0`. -/
theorem not_nonempty_iso_delta {lam mu : M →+ ℤ} (h : mu ≠ 0) :
    ¬ Nonempty (convolve (TorusSatakeCat.delta (cocharacterPoint k lam))
      (TorusSatakeCat.delta (cocharacterPoint k mu)) ≅
        TorusSatakeCat.delta (cocharacterPoint k lam)) := fun ⟨e⟩ => by
  have hne : cocharacterPoint k lam ≠ cocharacterPoint k lam + cocharacterPoint k mu := by
    rw [← cocharacterPoint_map_add]
    exact fun he => h (left_eq_add.1 ((cocharacterPoint_bijective k).1 he))
  have hz := (isZero_stalks_convolve_delta hne).of_iso
    ((GradedObject.eval _).mapIso ((stalks k M).mapIso e ≪≫ deltaStalks _)).symm
  have hz' := hz.of_iso
    (GradedObject.singleObjApplyIso (cocharacterPoint k lam) (𝟙_ (ModuleCat.{u} k))).symm
  exact one_ne_zero (α := k) ((ModuleCat.subsingleton_of_isZero hz').elim _ _)

end Lattice

/-- For any two objects the stalk of their convolution at `y` is the sum of `A a ⊗ B (y - a)`. -/
theorem nonempty_stalks_convolve_iso_sum (A B : TorusSatakeCat k M)
    (y : TorusGrassmannianPoints k M) :
    Nonempty ((stalks k M).obj (convolve A B) y ≅
      ∐ fun a => (stalks k M).obj A a ⊗ (stalks k M).obj B (y - a)) :=
  (TwistedExteriorTests.nonempty_convolution_iso_sum
      ((stalks k M).obj A) ((stalks k M).obj B) y).map fun e =>
    (GradedObject.eval y).mapIso ((IsTorusSatakeFamily (k := k) (M := M)).ι.mapIso
      ((familyEquivalence k M).unitIso.app ⟨_, isTorusSatakeFamily_convolution A B⟩).symm) ≪≫ e

section DirectImage

open AlgebraicGeometry DerivedGeometry ClassicalLanglands

attribute [local instance] LanglandsStatement.Satake.TorusTests.smooth_discretePoints

/-- Convolution is the direct image of D-modules along the convolution map: a universal pairing of
`A` and `B` along the two projections has as target a D-module whose direct image is `A ⋆ B`, in
degree zero. -/
theorem exists_externalProduct_directImage_convolve [CharZero k]
    [HasDerivedCategory.{w} (SheafOfModules.{u}
      (differentialOperatorSheaf (discretePoints k (TwistedPoints k M))))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u}
      (differentialOperatorSheaf (discretePoints k (TorusGrassmannianPoints k M))))]
    (A B : TorusSatakeCat k M) :
    ∃ (E : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k (TwistedPoints k M))))
      (ψ : DModulePairing (indexMap (k := k) (TwistedPoints.basePoint (M := M)))
        (indexMap (k := k) (TwistedPoints.fibrePoint (M := M)))
        (ofFamily.{u} k ((stalks k M).obj A)) (ofFamily.{u} k ((stalks k M).obj B)) E),
      ψ.IsExternalProduct ∧
        Nonempty ((directImage.{w, w', u} (indexMap (k := k)
            (TwistedPoints.convolutionMap.{u} (M := M)))).obj
            ((DerivedCategory.singleFunctor _ 0).obj E) ≅
          (DerivedCategory.singleFunctor _ 0).obj (convolve A B).obj) :=
  exists_externalProduct_directImage A B

end DirectImage

end LanglandsSatake.ConvolveTests

end
