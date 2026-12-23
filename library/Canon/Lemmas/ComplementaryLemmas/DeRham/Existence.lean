import Canon.AlgebraicGeometry.DeRham.Comparison
import Canon.Lemmas.ComplementaryLemmas.DeRham.AffineSections
import Canon.Lemmas.ComplementaryLemmas.DeRham.ExteriorBaseChange
import Canon.Lemmas.ComplementaryLemmas.DeRham.FormsFunctor
import Canon.Lemmas.RingTheory.BaseChangeMapLocalization

/-!
# Existence of the algebraic de Rham complex

Every scheme over a field has an algebraic de Rham complex: the complex of the sheaves associated
with the differential forms on open subsets. Over affine opens these sheaves have the differential
forms of the ring of functions as sections, since the forms of a localization are the localization
of the forms.

## Main definitions

* `ComplementaryLemmas.DeRham.deRhamComplex s`: the algebraic de Rham complex of a scheme over a field.

## Main results

* `ComplementaryLemmas.DeRham.bijective_toSheafify_formsPresheaf`: its sections over affine opens.
-/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace KaehlerDifferential DerivedGeometry
  Limits ZeroObject

universe u

noncomputable section

namespace ComplementaryLemmas.DeRham

variable {E : Type u} [Field E] {X : Scheme.{u}} (s : X ⟶ Spec (.of E))

/-- The functions on a scheme over a field, as a presheaf of algebras over the field. -/
def sectionsFunctor : X.Opensᵒᵖ ⥤ CommAlgCat.{u} E where
  obj U := letI := Scheme.sectionsAlgebraOverSpec s U.unop; CommAlgCat.of E Γ(X, U.unop)
  map {U V} i :=
    letI := Scheme.sectionsAlgebraOverSpec s U.unop
    letI := Scheme.sectionsAlgebraOverSpec s V.unop
    CommAlgCat.ofHom
      { (X.presheaf.map i).hom with
        commutes' := fun c => by
          change (((Scheme.ΓSpecIso (.of E)).inv ≫ s.appTop ≫
            X.presheaf.map (homOfLE le_top).op) ≫ X.presheaf.map i).hom c = _
          rw [Category.assoc, Category.assoc, ← X.presheaf.map_comp]
          rfl }
  map_id U := by
    refine CommAlgCat.hom_ext (DFunLike.ext _ _ fun x => ?_)
    exact congrArg (fun f => f.hom x) (X.presheaf.map_id U)
  map_comp i j := by
    refine CommAlgCat.hom_ext (DFunLike.ext _ _ fun x => ?_)
    exact congrArg (fun f => f.hom x) (X.presheaf.map_comp i j)

/-- The differential forms of degree `p` on the open subsets of a scheme over a field. -/
abbrev formsPresheaf (p : ℕ) : X.Opensᵒᵖ ⥤ ModuleCat.{u} E := sectionsFunctor s ⋙ formsFunctor E p

instance (p : ℕ) (U : X.Opens) : Module Γ(X, U) ((formsPresheaf s p).obj (op U)) :=
  (inferInstance : Module ((sectionsFunctor s).obj (op U))
    (⋀[(sectionsFunctor s).obj (op U)]^p Ω[(sectionsFunctor s).obj (op U)⁄E]))

/-- The sheaf of forms of degree `p` has the forms of the ring of functions as sections over affine
opens. -/
theorem bijective_toSheafify_formsPresheaf (p : ℕ) (U : X.affineOpens) :
    Function.Bijective ((toSheafify (Opens.grothendieckTopology X)
      (formsPresheaf s p)).app (op U.1)).hom := by
  have hsmul {V W : X.Opens} (h : W ≤ V) (a : Γ(X, V)) (x : (formsPresheaf s p).obj (op V)) :
      ((formsPresheaf s p).map (homOfLE h).op).hom (a • x) =
        X.presheaf.map (homOfLE h).op a • ((formsPresheaf s p).map (homOfLE h).op).hom x :=
    (canonicalModuleMap ((sectionsFunctor s).map (homOfLE h).op).hom p).map_smulₛₗ a x
  have hbc {V : X.Opens} (hV : IsAffineOpen V) (f : Γ(X, V)) :
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.IsBaseChangeMap
        ((formsPresheaf s p).map (homOfLE (X.basicOpen_le f)).op).hom.toAddMonoidHom := by
    let φ := ((sectionsFunctor s).map (homOfLE (X.basicOpen_le f)).op).hom
    have hφ : φ.toRingHom.FormallyEtale := by
      let := φ.toRingHom.toAlgebra
      let f' : (sectionsFunctor s).obj (op V) := f
      have : IsLocalization.Away f' ((sectionsFunctor s).obj (op (X.basicOpen f))) :=
        hV.isLocalization_basicOpen f
      exact Algebra.FormallyEtale.of_isLocalization (Submonoid.powers f')
    exact isBaseChangeMap_canonicalModuleMap φ hφ p
  have hloc {V : X.Opens} (hV : IsAffineOpen V) (f : Γ(X, V)) :=
    (RingHom.isBaseChangeMap_iff_of_away f (hV.isLocalization_basicOpen f)
      (hsmul (X.basicOpen_le f))).1 (hbc hV f)
  exact bijective_of_isLocallyBijective (F := (presheafToSheaf _ _).obj (formsPresheaf s p)) hsmul
    (fun hV f => (hloc hV f).1) (fun hV f => (hloc hV f).2) _ U.2

/-- The sheaf of differential forms of degree `p` on a scheme over a field, zero for `p < 0`. -/
def formsSheaf : ℤ → Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E)
  | .ofNat p => (presheafToSheaf _ _).obj (formsPresheaf s p)
  | .negSucc _ => 0

/-- The exterior derivative on the sheaf of differential forms of degree `p`. -/
def formsSheafD : ∀ p : ℤ, formsSheaf s p ⟶ formsSheaf s (p + 1)
  | .ofNat p => (presheafToSheaf _ _).map (Functor.whiskerLeft (sectionsFunctor s) (formsD E p))
  | .negSucc _ => 0

theorem formsSheafD_comp (p : ℤ) : formsSheafD s p ≫ formsSheafD s (p + 1) = 0 := by
  match p with
  | .ofNat p =>
    change (presheafToSheaf _ _).map _ ≫ (presheafToSheaf _ _).map _ = 0
    rw [← Functor.map_comp, ← Functor.whiskerLeft_comp, formsD_comp]
    exact Functor.map_zero _ _ _
  | .negSucc _ => exact zero_comp

/-- On sections that come from the presheaf, the derivative of the sheaf of forms is the exterior
derivative. -/
theorem formsSheafD_toSheafify (p : ℕ) (U : X.Opens) (x : (formsPresheaf s p).obj (op U)) :
    ((formsSheafD s p).hom.app (op U)).hom
      (((toSheafify (Opens.grothendieckTopology X) (formsPresheaf s p)).app (op U)).hom x) =
    ((toSheafify (Opens.grothendieckTopology X) (formsPresheaf s (p + 1))).app (op U)).hom
      (exteriorDerivPower E ((sectionsFunctor s).obj (op U)) p x) :=
  (congrArg (fun f => (f.app (op U)).hom x) (toSheafify_naturality (Opens.grothendieckTopology X)
    (Functor.whiskerLeft (sectionsFunctor s) (formsD E p)))).symm

/-- The algebraic de Rham complex of a scheme over a field. -/
def deRhamComplex : Scheme.DeRhamComplex s where
  complex := CochainComplex.of (formsSheaf s) (formsSheafD s) (formsSheafD_comp s)
  isZero_X_of_neg p hp := by
    match p, hp with
    | .negSucc _, _ => exact isZero_zero _
  sectionsEquiv U p := (AddEquiv.ofBijective _ (bijective_toSheafify_formsPresheaf s p U)).symm
  sectionsEquiv_smul U p c x := by
    let e := AddEquiv.ofBijective _ (bijective_toSheafify_formsPresheaf s p U)
    let := Scheme.sectionsAlgebraOverSpec s U.1
    obtain ⟨y, rfl⟩ := e.surjective x
    refine (AddEquiv.symm_apply_eq e).2 (Eq.trans ?_
      (congrArg (fun z => e (algebraMap E Γ(X, U.1) c • z)) (e.symm_apply_apply y).symm))
    refine Eq.trans ?_ (congrArg e
      (algebraMap_smul Γ(X, U.1) c (show ⋀[Γ(X, U.1)]^p Ω[Γ(X, U.1)⁄E] from y)).symm)
    exact (map_smul ((toSheafify (Opens.grothendieckTopology X)
      (formsPresheaf s p)).app (op U.1)).hom c y).symm
  sectionsEquiv_restrict U V h p a b := by
    refine (AddEquiv.symm_apply_eq
      (AddEquiv.ofBijective _ (bijective_toSheafify_formsPresheaf s p V))).2 ?_
    refine (NatTrans.naturality_apply (toSheafify (Opens.grothendieckTopology X)
      (formsPresheaf s p)) (homOfLE h).op _).symm.trans ?_
    exact congrArg ((toSheafify (Opens.grothendieckTopology X)
      (formsPresheaf s p)).app (op V.1)).hom
      (canonicalModuleMap_smul_ιMulti ((sectionsFunctor s).map (homOfLE h).op).hom a b)
  sectionsEquiv_d U p a b := by
    have hd : (CochainComplex.of (formsSheaf s) (formsSheafD s) (formsSheafD_comp s)).d (p : ℤ)
        ((p + 1 : ℕ) : ℤ) = formsSheafD s p := CochainComplex.of_d ..
    refine (AddEquiv.symm_apply_eq
      (AddEquiv.ofBijective _ (bijective_toSheafify_formsPresheaf s (p + 1) U))).2 ?_
    rw [hd]
    refine (formsSheafD_toSheafify s p U.1 _).trans ?_
    exact congrArg ((toSheafify (Opens.grothendieckTopology X)
      (formsPresheaf s (p + 1))).app (op U.1)).hom
      (exteriorDerivPower_smul_ιMulti (A := (sectionsFunctor s).obj (op U.1)) a b)

end ComplementaryLemmas.DeRham

end
