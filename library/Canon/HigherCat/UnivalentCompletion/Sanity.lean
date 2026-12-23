import Canon.HigherCat.UnivalentCompletion
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.InftyCategory
import Canon.Lemmas.HigherCat.DiscreteNerveComplete

/-!
# Tests of univalent completions

* Form: the source of a univalent completion is an n-fold Segal space, its target is an
  `(∞, n)`-category and the map is a Dwyer–Kan equivalence; the notion is that of a completion
  map; without any direction it is a weak homotopy equivalence into a Kan complex.
* The left adjoint of a full inclusion: an n-uple simplicial space is its own univalent
  completion, by the identity, exactly when it is an `(∞, n)`-category; every object of the
  completion is equivalent to the image of an object; the path components of the space of
  objects of the completion are the objects up to equivalence; the completion is unique, up to
  weak homotopy equivalence without any direction and up to isomorphism among nerves of
  categories; the completion of a product is the product of the completions.
* Examples: the classification diagram of a category is the univalent completion of its nerve;
  the nerve of a preordered set is completed by the nerve of its partially ordered quotient;
  the category with two isomorphic objects is completed by the point; the multiplicative
  monoid of natural numbers, as a category with one object, is its own univalent completion.
* Non-examples: the identity of the nerve of the category with two isomorphic objects is a
  Dwyer–Kan equivalence and no univalent completion; the inclusion of the boundary of the
  2-simplex into the 2-simplex is a Dwyer–Kan equivalence into an `(∞, 1)`-category and no
  univalent completion, the boundary not being a Segal space; a functor between categories
  gives a univalent completion of nerves only if it is an equivalence.
-/

namespace HigherCat

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory NUpleSimplicialSpace

variable {n : ℕ}

/-! ### The form of the definition -/

/-- A univalent completion is a Dwyer–Kan equivalence from an n-fold Segal space, a flagged
`(∞, n)`-category, to an `(∞, n)`-category. -/
theorem isUnivalentCompletion_iff {C Ĉ : NUpleSimplicialSpace.{u} n} (η : C ⟶ Ĉ) :
    IsUnivalentCompletion η ↔
      IsNFoldSegal C ∧ IsInftyNCategory Ĉ ∧ IsDwyerKanEquivalence η :=
  Iff.rfl

/-- The univalent completions are the completion maps of n-fold Segal spaces. -/
theorem isUnivalentCompletion_iff_isCompletion {C Ĉ : NUpleSimplicialSpace.{u} n} (η : C ⟶ Ĉ) :
    IsUnivalentCompletion η ↔ IsCompletion η :=
  Iff.rfl

/-- The univalent completion is an `(∞, n)`-category. -/
theorem IsUnivalentCompletion.isInftyNCategory {C Ĉ : NUpleSimplicialSpace.{u} n} {η : C ⟶ Ĉ}
    (h : IsUnivalentCompletion η) : IsInftyNCategory Ĉ :=
  h.2.1

/-- Without any direction, a univalent completion of a space is a weak homotopy equivalence
into a Kan complex. -/
theorem isUnivalentCompletion_zero_iff {X Y : NUpleSimplicialSpace.{u} 0} (η : X ⟶ Y) :
    IsUnivalentCompletion η ↔
      SSet.KanComplex (Y.obj (op (zeroIndex 0))) ∧
        IsWeakEquivalence (η.app (op (zeroIndex 0))) :=
  isCompletion_zero_iff η

/-! ### The left adjoint of a full inclusion -/

/-- An n-uple simplicial space is its own univalent completion, by the identity map, exactly
when it is an `(∞, n)`-category. -/
theorem isUnivalentCompletion_id_iff (C : NUpleSimplicialSpace.{u} n) :
    IsUnivalentCompletion (𝟙 C) ↔ IsInftyNCategory C :=
  isCompletion_id_iff C

/-- Every object of the univalent completion is equivalent to the image of an object. -/
theorem IsUnivalentCompletion.exists_isEquivalentObj {C Ĉ : NUpleSimplicialSpace.{u} (n + 1)}
    {η : C ⟶ Ĉ} (h : IsUnivalentCompletion η) (y : Ĉ.Obj) :
    ∃ x : C.Obj, IsEquivalentObj Ĉ (objMap η x) y :=
  IsCompletion.exists_isEquivalentObj h y

/-- The path components of the space of objects of the univalent completion of a Segal space
are the objects of the Segal space up to equivalence. -/
theorem IsUnivalentCompletion.exists_quot_equiv_π₀ {Z Z' : SimplicialObject SSet.{u}}
    {φ : Z ⟶ Z'} (hφ : IsUnivalentCompletion (ofSimplicial.map φ)) :
    ∃ e : Quot (IsEquivalentObj (ofSimplicial.obj Z)) ≃ SSet.π₀ (Z' _⦋0⦌),
      ∀ x : (Z _⦋0⦌) _⦋0⦌, e (Quot.mk _ x) = SSet.π₀.mk ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) :=
  IsCompletion.exists_quot_equiv_π₀ hφ

/-- Without any direction the univalent completion of a space is unique up to weak homotopy
equivalence: between two of them there is a weak homotopy equivalence that carries one unit to
the other up to homotopy. -/
theorem IsUnivalentCompletion.exists_isWeakEquivalence_of_zero
    {X Y Y' : NUpleSimplicialSpace.{u} 0} {η : X ⟶ Y} {η' : X ⟶ Y'}
    (h : IsUnivalentCompletion η) (h' : IsUnivalentCompletion η') :
    ∃ g : Y.obj (op (zeroIndex 0)) ⟶ Y'.obj (op (zeroIndex 0)),
      HomotopyClass.mk (η.app (op (zeroIndex 0)) ≫ g) =
        HomotopyClass.mk (η'.app (op (zeroIndex 0))) ∧ IsWeakEquivalence g :=
  IsCompletion.exists_isWeakEquivalence_of_zero h h'

/-- Among nerves of categories the univalent completion of the nerve of a category is unique
up to an isomorphism that carries one unit to the other. -/
theorem IsUnivalentCompletion.exists_iso_of_nerveMap {C D D' : Type u} [Category.{v} C]
    [Category.{v} D] [Category.{v} D'] {F : C ⥤ D} {F' : C ⥤ D'}
    (hF : IsUnivalentCompletion (discreteSpace.map (nerveMap F)))
    (hF' : IsUnivalentCompletion (discreteSpace.map (nerveMap F'))) :
    ∃ e : discreteSpace.obj (nerve D) ≅ discreteSpace.obj (nerve D'),
      discreteSpace.map (nerveMap F) ≫ e.hom = discreteSpace.map (nerveMap F') :=
  IsCompletion.exists_iso_of_nerveMap hF hF'

/-- The univalent completion of a product is the product of the univalent completions. -/
theorem IsUnivalentCompletion.tensorHom {X X' Y Y' : NUpleSimplicialSpace.{u} n} {η : X ⟶ Y}
    {η' : X' ⟶ Y'} (h : IsUnivalentCompletion η) (h' : IsUnivalentCompletion η') :
    IsUnivalentCompletion (η ⊗ₘ η') :=
  IsCompletion.tensorHom h h'

/-! ### Examples -/

/-- The classification diagram of a category `C`, whose level `k` is the nerve of the groupoid
of the chains of `k` arrows of `C` and their isomorphisms, is the univalent completion of the
nerve of `C`, by the natural map. -/
theorem isUnivalentCompletion_isoNerveIncl (C : Type u) [Category.{v} C] :
    IsUnivalentCompletion (ofSimplicial.map (isoNerveIncl C)) :=
  isCompletion_isoNerveIncl C

/-- A functor induces a univalent completion between the nerves of its source and target, with
discrete levels, exactly when it is an equivalence of categories and every isomorphism of the
target is an identity arrow. -/
theorem isUnivalentCompletion_nerveMap_iff {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) :
    IsUnivalentCompletion (discreteSpace.map (nerveMap F)) ↔
      F.IsEquivalence ∧ ∀ (a b : D) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h :=
  isCompletion_nerveMap_iff F

/-- The nerve of a preordered set is completed by the nerve of its partially ordered
quotient. -/
theorem isUnivalentCompletion_nerveMap_toAntisymmetrization (P : Type u) [Preorder P] :
    IsUnivalentCompletion (discreteSpace.map (nerveMap
      (toAntisymmetrization_mono (α := P)).functor)) :=
  isCompletion_nerveMap_toAntisymmetrization P

/-- The category with two objects and exactly one arrow between any two of them is completed by
the point: the two objects, which are isomorphic, become one. -/
theorem isUnivalentCompletion_nerveMap_star_codiscrete_bool :
    IsUnivalentCompletion (discreteSpace.map (nerveMap (Functor.star (Codiscrete Bool)))) :=
  isCompletion_nerveMap_codiscrete_bool.1

/-- The multiplicative monoid of natural numbers, as a category with one object, is its own
univalent completion: its only invertible element is `1`. -/
theorem isUnivalentCompletion_id_nerve_singleObj_nat :
    IsUnivalentCompletion (𝟙 (discreteSpace.obj (nerve (SingleObj ℕ)))) :=
  (isUnivalentCompletion_id_iff _).2 discreteSpace.isCompleteNFoldSegal_nerve_singleObj_nat

/-! ### Non-examples -/

/-- The target must be univalent: the identity of the nerve of the category with two isomorphic
objects is a Dwyer–Kan equivalence of a Segal space and no univalent completion. -/
theorem not_isUnivalentCompletion_id_nerve_codiscrete_bool :
    IsNFoldSegal (discreteSpace.obj (nerve (Codiscrete Bool))) ∧
      IsDwyerKanEquivalence (𝟙 (discreteSpace.obj (nerve (Codiscrete Bool)))) ∧
        ¬ IsUnivalentCompletion (𝟙 (discreteSpace.obj (nerve (Codiscrete Bool)))) :=
  isDwyerKanEquivalence_id_and_not_isCompletion_codiscrete_bool

/-- The source must be a Segal space: the inclusion of the boundary of the 2-simplex into the
nerve of the ordered set `0 < 1 < 2`, an `(∞, 1)`-category, is a Dwyer–Kan equivalence and no
univalent completion. -/
theorem not_isUnivalentCompletion_boundary_ι :
    IsDwyerKanEquivalence (discreteSpace.map
        ((SSet.boundary.{u} 2).ι ≫ (SSet.stdSimplex.isoNerve 2).hom)) ∧
      IsInftyNCategory (discreteSpace.obj (nerve (ULift.{u} (Fin 3)))) ∧
        ¬ IsUnivalentCompletion (discreteSpace.map
          ((SSet.boundary.{u} 2).ι ≫ (SSet.stdSimplex.isoNerve 2).hom)) :=
  isDwyerKanEquivalence_boundary_ι_and_not_isCompletion

/-- The unit need not be a weak homotopy equivalence of the levels: the univalent completion of
the category with two isomorphic objects sends its two objects to one point. -/
theorem not_isWeakEquivalence_app_of_isUnivalentCompletion :
    IsUnivalentCompletion (discreteSpace.map (nerveMap (Functor.star (Codiscrete Bool)))) ∧
      ¬ IsWeakEquivalence ((discreteSpace.map
        (nerveMap (Functor.star (Codiscrete Bool)))).app (op (zeroIndex 1))) :=
  ⟨isCompletion_nerveMap_codiscrete_bool.1, not_isWeakEquivalence_nerveMap_codiscrete_bool_app.2⟩

end HigherCat
