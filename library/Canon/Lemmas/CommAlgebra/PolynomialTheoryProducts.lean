import Canon.Lemmas.CommAlgebra.PolynomialTheory
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Product-preserving presheaves on polynomial algebras

The coproduct of finitely many polynomial algebras is the polynomial algebra on all their
variables. Hence a presheaf of sets on a class of polynomial algebras preserves finite products
if and only if it is productive, and commutative algebras are equivalent to the presheaves that
preserve finite products.

* `CommAlgCat.PolynomialTheory.isProductive_iff_preservesFiniteProducts`: the two conditions on
  a presheaf agree.
* `CommAlgCat.PolynomialTheory.toFiniteProductPresheaf_isEquivalence`: the resulting equivalence.
-/

universe u

open CategoryTheory Limits Opposite MvPolynomial

noncomputable section

namespace CommAlgCat

namespace PolynomialTheory

variable {k : Type u} [CommRing k] {P : ObjectProperty (CommAlgCat.{u} k)}
  (hP : IsPolynomialClass P)

/-- The polynomial algebra on `n` variables is the coproduct in `P` of `n` copies of the algebra
on one variable. -/
def isColimitPowerCofan (n : ℕ) :
    IsColimit (Cofan.mk (polyObj hP n) fun i : Fin n => pointHom hP (B := polyObj hP n) (X i)) :=
  Cofan.IsColimit.mk _ (fun t => polyHom hP fun i => (t.inj i).hom.hom (X 0))
    (fun t i => ObjectProperty.hom_ext _ (poly_hom_ext fun l => by
      rw [Subsingleton.elim l 0]
      show (point (X i) ≫ polyMap fun i => (t.inj i).hom.hom (X 0)).hom (X 0) = _
      rw [point_comp, polyMap_X, polyMap_X]))
    (fun t m hm => ObjectProperty.hom_ext _ (poly_hom_ext fun i => by
      refine Eq.trans ?_ (polyMap_X (fun i => (t.inj i).hom.hom (X 0)) i).symm
      rw [← hm i]
      show _ = (point (X i) ≫ m.hom).hom (X 0)
      rw [point_comp, polyMap_X]))

/-- A presheaf that preserves finite products is productive. -/
lemma isProductive_of_preservesFiniteProducts (F : P.FullSubcategoryᵒᵖ ⥤ Type u)
    [PreservesFiniteProducts F] : IsProductive hP F := by
  intro n
  have t := isLimitFanMkObjOfIsLimit F (fun _ : Fin n => op (polyObj hP 1))
    (fun i => (pointHom hP (B := polyObj hP n) (X i)).op)
    (Cofan.IsColimit.op (isColimitPowerCofan hP n))
  let g (a : Fin n → F.obj (op (polyObj hP 1))) :=
    Fan.IsLimit.lift t fun i => TypeCat.ofHom fun _ : PUnit.{u + 1} => a i
  refine ⟨fun x y h => ?_, fun a => ⟨g a PUnit.unit, funext fun i => ?_⟩⟩
  · have e : TypeCat.ofHom (fun _ : PUnit.{u + 1} => x) = TypeCat.ofHom fun _ => y :=
      Fan.IsLimit.hom_ext t _ _ fun i => by
        ext
        exact congrFun h i
    exact ConcreteCategory.congr_hom e PUnit.unit
  · exact ConcreteCategory.congr_hom (Fan.IsLimit.fac t
      (fun i => TypeCat.ofHom fun _ : PUnit.{u + 1} => a i) i) PUnit.unit

section

variable {J : Type} [Finite J] (n : J → ℕ)

/-- The number of all variables of a finite family of polynomial algebras. -/
def totalVars : ℕ := Nat.card (Σ j, Fin (n j))

/-- A numbering of all variables of a finite family of polynomial algebras. -/
def varsEquiv : (Σ j, Fin (n j)) ≃ Fin (totalVars n) := Finite.equivFin _

/-- The cofan of a finite family of polynomial algebras on all their variables. -/
def sumCofan : Cofan fun j => poly k (n j) :=
  Cofan.mk (poly k (totalVars n)) fun j => polyMap fun i => X (varsEquiv n ⟨j, i⟩)

/-- The polynomial algebra on all variables of a finite family is its coproduct. -/
def isColimitSumCofan : IsColimit (sumCofan (k := k) n) :=
  Cofan.IsColimit.mk _
    (fun t => polyMap fun m => (t.inj ((varsEquiv n).symm m).1).hom (X ((varsEquiv n).symm m).2))
    (fun t j => poly_hom_ext fun i => by
      show (polyMap (fun i => X (varsEquiv n ⟨j, i⟩)) ≫ polyMap _).hom (X i) = _
      rw [polyMap_comp, polyMap_X, polyMap_X, Equiv.symm_apply_apply])
    (fun t m hm => poly_hom_ext fun l => by
      rw [polyMap_X, ← hm]
      suffices ∀ g : poly k (totalVars n) ⟶ t.pt, g.hom (X l) =
          (polyMap (fun i => X (varsEquiv n ⟨((varsEquiv n).symm l).1, i⟩)) ≫ g).hom
            (X ((varsEquiv n).symm l).2) from this m
      intro g
      rw [polyMap_comp, polyMap_X, Sigma.eta, Equiv.apply_symm_apply])

end

include hP in
/-- The inclusion of `P` in all commutative algebras preserves finite coproducts. -/
lemma preservesFiniteCoproducts_ι : PreservesFiniteCoproducts P.ι where
  preserves N := by
    constructor
    intro K
    choose n e using fun j : Fin N => hP.exists_iso (K.obj ⟨j⟩).property
    let c : Cofan fun j => polyObj hP (n j) :=
      Cofan.mk (polyObj hP (totalVars n))
        fun j => polyHom hP (B := polyObj hP (totalVars n)) fun i => X (varsEquiv n ⟨j, i⟩)
    have hc : IsColimit (P.ι.mapCocone c) :=
      (Cofan.isColimitMapCoconeEquiv P.ι _ c).symm (isColimitSumCofan n)
    have : PreservesColimit (Discrete.functor fun j => polyObj hP (n j)) P.ι :=
      preservesColimit_of_preserves_colimit_cocone (isColimitOfReflects P.ι hc) hc
    exact preservesColimit_of_iso_diagram P.ι
      (K₁ := Discrete.functor fun j => polyObj hP (n j))
      (Discrete.natIso fun j => P.isoMk (e j.as).some)

/-- A productive presheaf preserves finite products. -/
lemma preservesFiniteProducts_of_isProductive {F : P.FullSubcategoryᵒᵖ ⥤ Type u}
    (hF : IsProductive hP F) : PreservesFiniteProducts F := by
  have := preservesFiniteCoproducts_ι hP
  have := preservesFiniteProducts_op P.ι
  refine ⟨fun N => ?_⟩
  have : PreservesLimitsOfShape (Discrete (Fin N)) (yoneda.obj (algebraOf hP hF)) :=
    inferInstance
  exact preservesLimitsOfShape_of_natIso
    (show P.ι.op ⋙ yoneda.obj (algebraOf hP hF) ≅ F from (isoRestrictedYoneda hP hF).symm)

/-- A presheaf on `P` is productive exactly when it preserves finite products. -/
theorem isProductive_iff_preservesFiniteProducts (F : P.FullSubcategoryᵒᵖ ⥤ Type u) :
    IsProductive hP F ↔ PreservesFiniteProducts F :=
  ⟨preservesFiniteProducts_of_isProductive hP,
    fun _ => isProductive_of_preservesFiniteProducts hP F⟩

variable (P) in
/-- The presheaves of sets on `P` that preserve finite products. -/
abbrev finiteProductPresheaf : ObjectProperty (P.FullSubcategoryᵒᵖ ⥤ Type u) :=
  fun F => PreservesFiniteProducts F

/-- Commutative algebras, as presheaves on `P` that preserve finite products. -/
abbrev toFiniteProductPresheaf :
    CommAlgCat.{u} k ⥤ (finiteProductPresheaf P).FullSubcategory :=
  (finiteProductPresheaf P).lift (restrictedYoneda P) fun A =>
    preservesFiniteProducts_of_isProductive hP (isProductive_restrictedYoneda hP A)

/-- Commutative algebras are equivalent to the presheaves of sets on the polynomial algebras in
finitely many variables that preserve finite products. -/
theorem toFiniteProductPresheaf_isEquivalence : (toFiniteProductPresheaf hP).IsEquivalence where
  faithful := by
    have := restrictedYoneda_faithful hP
    infer_instance
  full := by
    have := restrictedYoneda_full hP
    infer_instance
  essSurj := ⟨fun G =>
    have := G.property
    ⟨algebraOf hP (isProductive_of_preservesFiniteProducts hP G.obj),
      ⟨(finiteProductPresheaf P).isoMk (isoRestrictedYoneda hP _).symm⟩⟩⟩

end PolynomialTheory

end CommAlgCat
