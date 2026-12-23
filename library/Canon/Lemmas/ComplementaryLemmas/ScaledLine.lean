/-
The multiplicative group acting on the points of the affine line by scaling.
-/
import Canon.RepresentationTheory.GeometricLanglands.WeakAction
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The scaling action on the points of the affine line

The points `R ↦ X(R)` of an affine scheme `X` over the rational numbers are a family of categories
with identities as the only morphisms. An action of an affine group scheme on `X` is a weak action
on this family.

## Main definitions

* `ptsF`: the points of an affine scheme.
* `ptsAction`: the weak action on the points that belongs to a coaction on the functions.
* `gmScaling`: the multiplicative group acting on the points of the affine line by scaling.
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry AlgebraicGeometry.AffineGroupScheme
open scoped TensorProduct

namespace ComplementaryLemmas.ScaledLine

/-- `X = Spec O` by its functor of points `R ↦ X(R) = Hom(O, R)`, as discrete
categories. -/
abbrev ptsF (Ob : CommAlgCat.{0} ℚ) : CommAlgCat.{0} ℚ ⥤ Cat.{0, 0} :=
  coyoneda.obj (op Ob) ⋙ typeToCat

instance (Ob R : CommAlgCat.{0} ℚ) (x y : (ptsF Ob).obj R) : Subsingleton (x ⟶ y) :=
  Discrete.instSubsingletonDiscreteHom (α := Ob ⟶ R) x y

theorem ptsF_map_obj (Ob : CommAlgCat.{0} ℚ) {R R' : CommAlgCat.{0} ℚ} (f : R ⟶ R')
    (x : Ob ⟶ R) : ((ptsF Ob).map f).toFunctor.obj (Discrete.mk x : (ptsF Ob).obj R) =
      (Discrete.mk (x ≫ f) : (ptsF Ob).obj R') := rfl

/-- on a family of categories with at most one morphism between two objects, a weak
action is an action on objects: `act*` with the base change, unit and associativity laws. -/
def weakActionOfThin {A : Type} [CommRing A] [HopfAlgebra ℚ A] (F : CommAlgCat.{0} ℚ ⥤ Cat.{0, 0})
    [∀ R (x y : F.obj R), Subsingleton (x ⟶ y)]
    (act : ∀ R : CommAlgCat.{0} ℚ, F.obj R ⥤ F.obj (prodH ℚ A R))
    (hbc : ∀ {R R' : CommAlgCat.{0} ℚ} (f : R ⟶ R') (x : F.obj R),
      (act R').obj ((F.map f).toFunctor.obj x) =
        (F.map (prodMapH ℚ A f)).toFunctor.obj ((act R).obj x))
    (hu : ∀ (R : CommAlgCat.{0} ℚ) (x : F.obj R),
      (F.map (unitSection ℚ A R)).toFunctor.obj ((act R).obj x) = x)
    (ha : ∀ (R : CommAlgCat.{0} ℚ) (x : F.obj R),
      (act (prodH ℚ A R)).obj ((act R).obj x) =
        (F.map (multH ℚ A R)).toFunctor.obj ((act R).obj x)) :
    WeakAction ℚ A F where
  act := act
  baseChange f := NatIso.ofComponents (fun x => eqToIso (hbc f x))
    fun _ => Subsingleton.elim _ _
  unitIso R := NatIso.ofComponents (fun x => eqToIso (hu R x)) fun _ => Subsingleton.elim _ _
  assocIso R := NatIso.ofComponents (fun x => eqToIso (ha R x)) fun _ => Subsingleton.elim _ _
  baseChange_id _ _ := Subsingleton.elim _ _
  baseChange_comp _ _ _ := Subsingleton.elim _ _
  unit_natural _ _ := Subsingleton.elim _ _
  assoc_natural _ _ := Subsingleton.elim _ _
  unit_right _ _ := Subsingleton.elim _ _
  unit_left _ _ := Subsingleton.elim _ _
  pentagon _ _ := Subsingleton.elim _ _

section Points

variable {A : Type} [CommRing A] [HopfAlgebra ℚ A] (Ob : CommAlgCat.{0} ℚ)
  (ρ : Ob ⟶ Ob ⊗ CommAlgCat.of ℚ A)

/-- `ρ` is a right `O(H)`-coaction on `O`, i.e. an action `X × H → X`. -/
structure IsCoaction : Prop where
  counit : ρ ≫ Ob ◁ counitH ℚ A ≫ (ρ_ Ob).hom = 𝟙 Ob
  coassoc : ρ ≫ ρ ▷ CommAlgCat.of ℚ A = ρ ≫ Ob ◁ comulH ℚ A ≫ (α_ _ _ _).inv

variable {Ob ρ}

theorem pts_baseChange {R R' : CommAlgCat.{0} ℚ} (f : R ⟶ R') (x : Ob ⟶ R) :
    ρ ≫ (x ≫ f) ▷ CommAlgCat.of ℚ A = (ρ ≫ x ▷ _) ≫ f ▷ _ := by
  rw [comp_whiskerRight, Category.assoc]

theorem pts_unit (hρ : IsCoaction Ob ρ) {R : CommAlgCat.{0} ℚ} (x : Ob ⟶ R) :
    (ρ ≫ x ▷ _) ≫ unitSection ℚ A R = x := by
  rw [unitSection, Category.assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
    ← Category.assoc, ← Category.assoc, Category.assoc ρ, hρ.counit, Category.id_comp]

theorem pts_assoc (hρ : IsCoaction Ob ρ) {R : CommAlgCat.{0} ℚ} (x : Ob ⟶ R) :
    ρ ≫ (ρ ≫ x ▷ _) ▷ CommAlgCat.of ℚ A = (ρ ≫ x ▷ _) ≫ multH ℚ A R := by
  rw [multH, comp_whiskerRight, ← Category.assoc, hρ.coassoc, Category.assoc, Category.assoc,
    Category.assoc, ← associator_inv_naturality_left, ← whisker_exchange_assoc]

variable (ρ) in
/-- `act*_S(x) = a ∘ (x × id)`. -/
def ptsAct (R : CommAlgCat.{0} ℚ) : (ptsF Ob).obj R ⥤ (ptsF Ob).obj (prodH ℚ A R) :=
  Discrete.functor fun x : Ob ⟶ R => Discrete.mk (ρ ≫ x ▷ CommAlgCat.of ℚ A)

theorem ptsAct_obj (R : CommAlgCat.{0} ℚ) (x : Ob ⟶ R) :
    (ptsAct ρ R).obj (Discrete.mk x : (ptsF Ob).obj R) =
      (Discrete.mk (ρ ≫ x ▷ CommAlgCat.of ℚ A) : (ptsF Ob).obj (prodH ℚ A R)) := rfl

theorem pts_bc_obj {R R' : CommAlgCat.{0} ℚ} (f : R ⟶ R') (x : Ob ⟶ R) :
    (ptsAct ρ R').obj (((ptsF Ob).map f).toFunctor.obj (Discrete.mk x : (ptsF Ob).obj R)) =
      ((ptsF Ob).map (prodMapH ℚ A f)).toFunctor.obj
        ((ptsAct ρ R).obj (Discrete.mk x : (ptsF Ob).obj R)) := by
  rw [ptsF_map_obj, ptsAct_obj, ptsAct_obj, ptsF_map_obj, pts_baseChange]

theorem pts_unit_obj (hρ : IsCoaction Ob ρ) {R : CommAlgCat.{0} ℚ} (x : Ob ⟶ R) :
    ((ptsF Ob).map (unitSection ℚ A R)).toFunctor.obj
      ((ptsAct ρ R).obj (Discrete.mk x : (ptsF Ob).obj R)) = Discrete.mk x := by
  rw [ptsAct_obj, ptsF_map_obj, pts_unit hρ]

theorem pts_assoc_obj (hρ : IsCoaction Ob ρ) {R : CommAlgCat.{0} ℚ} (x : Ob ⟶ R) :
    (ptsAct ρ (prodH ℚ A R)).obj ((ptsAct ρ R).obj (Discrete.mk x : (ptsF Ob).obj R)) =
      ((ptsF Ob).map (multH ℚ A R)).toFunctor.obj
        ((ptsAct ρ R).obj (Discrete.mk x : (ptsF Ob).obj R)) := by
  rw [ptsAct_obj, ptsAct_obj, ptsF_map_obj, pts_assoc hρ]

/-- an action of `H = Spec A` on `X = Spec O` is a weak action on `R ↦ X(R)`:
`act*_S(x) = a ∘ (x × id) : S × H → X`. -/
def ptsAction (hρ : IsCoaction Ob ρ) : WeakAction ℚ A (ptsF Ob) :=
  weakActionOfThin (ptsF Ob) (ptsAct ρ) (fun f x => pts_bc_obj f x.as)
    (fun _ x => pts_unit_obj hρ x.as) (fun _ x => pts_assoc_obj hρ x.as)

end Points

open Polynomial LaurentPolynomial

/-- `O(𝔸¹) = ℚ[X]`. -/
abbrev affLine : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℚ[X]

/-- `O(𝔾m) = ℚ[T, T⁻¹]`. -/
abbrev gmRing : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ (LaurentPolynomial ℚ)

/-- the scaling coaction `X ↦ X ⊗ T` of `O(𝔾m) = ℚ[T, T⁻¹]` on `O(𝔸¹)`,
`(x, t) ↦ t x`. -/
def scaleCo : affLine ⟶ affLine ⊗ gmRing :=
  CommAlgCat.ofHom (aeval ((X : ℚ[X]) ⊗ₜ[ℚ] (T 1 : LaurentPolynomial ℚ)))

theorem scaleCo_isCoaction : IsCoaction affLine scaleCo where
  counit := by
    apply CommAlgCat.hom_ext
    apply Polynomial.algHom_ext
    simp [scaleCo]
    change Algebra.TensorProduct.rid ℚ ℚ ℚ[X] (X ⊗ₜ 1) = X
    simp
  coassoc := by
    apply CommAlgCat.hom_ext
    apply Polynomial.algHom_ext
    simp [scaleCo, LaurentPolynomial.comul_T]

/-- the scaling action of `𝔾m` on the points of `𝔸¹`. -/
abbrev gmScaling : WeakAction ℚ (LaurentPolynomial ℚ) (ptsF affLine) :=
  ptsAction scaleCo_isCoaction

end ComplementaryLemmas.ScaledLine
