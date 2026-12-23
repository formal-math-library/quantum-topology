import Canon.HigherCat.SymmMonoidalStructure
import Canon.HigherCat.SymmMonoidalFunctor.Sanity
import Canon.HigherCat.GammaComplete.Sanity
import Canon.TensorCat.TC.Presentation.Sanity
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.HoPullbackComplete

/-!
# Tests for symmetric monoidal structures on (∞,n)-categories

* Examples: a commutative monoid, as a discrete space constant in all directions, with its
  addition, the natural numbers among them; the vector spaces over a field under the tensor
  product; a commutative monoid with an antisymmetric preorder.
* What a structure forces: the space is a complete n-fold Segal space and it has an object.
  So the empty space has no structure, and the objects of a preordered commutative monoid
  carry one exactly when the preorder is antisymmetric.
* The product and the unit of a structure, read on the space itself: there is a unit object,
  any two unit objects are equivalent, every two objects have a product, the product is
  symmetric and the unit law holds.  For a commutative monoid the product is the sum and the
  unit object is zero.
* A structure is a datum: the two-element set carries two structures with different unit
  objects, the addition and the multiplication of the integers modulo two.
* Symmetric monoidal functors between the structures of two commutative monoids are the
  additive maps.
-/

namespace HigherCat

namespace SymmMonoidalStructureSanity

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace TensorCat

variable {n : ℕ} {C D : NUpleSimplicialSpace.{u} n}

/-! ### Structures and symmetric monoidal complete n-fold Segal spaces -/

/-- A symmetric monoidal complete n-fold Segal space is a symmetric monoidal structure on its
value at `⟨1⟩`. -/
def ofGamma (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (h : IsSymmetricMonoidalComplete A) :
    SymmMonoidalStructure (A.obj (1 : ℕ)) :=
  ⟨A, h, Iso.refl _⟩

/-- An n-uple simplicial space has a symmetric monoidal structure exactly when it is isomorphic
to the underlying space of a symmetric monoidal complete n-fold Segal space. -/
theorem nonempty_symmMonoidalStructure_iff (C : NUpleSimplicialSpace.{u} n) :
    Nonempty (SymmMonoidalStructure C) ↔
      ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n,
        IsSymmetricMonoidalComplete A ∧ Nonempty (A.obj (1 : ℕ) ≅ C) :=
  ⟨fun ⟨s⟩ => ⟨s.gamma, s.isSymmetricMonoidalComplete, ⟨s.underlyingIso⟩⟩,
    fun ⟨A, h, ⟨e⟩⟩ => ⟨⟨A, h, e⟩⟩⟩

/-- A structure moved along an isomorphism of n-uple simplicial spaces. -/
def transport (s : SymmMonoidalStructure C) (e : C ≅ D) : SymmMonoidalStructure D :=
  ⟨s.gamma, s.isSymmetricMonoidalComplete, s.underlyingIso ≪≫ e⟩

/-- Isomorphic n-uple simplicial spaces have a symmetric monoidal structure together. -/
theorem nonempty_symmMonoidalStructure_congr (e : C ≅ D) :
    Nonempty (SymmMonoidalStructure C) ↔ Nonempty (SymmMonoidalStructure D) :=
  ⟨fun ⟨s⟩ => ⟨transport s e⟩, fun ⟨s⟩ => ⟨transport s e.symm⟩⟩

/-! ### What a structure forces -/

/-- An n-uple simplicial space with a symmetric monoidal structure is a complete n-fold Segal
space, an (∞,n)-category. -/
theorem isCompleteNFoldSegal_of_symmMonoidalStructure (s : SymmMonoidalStructure C) :
    IsCompleteNFoldSegal C :=
  IsCompleteNFoldSegal.of_iso s.underlyingIso (s.isSymmetricMonoidalComplete.2 _)

/-- An n-uple simplicial space that is not a complete n-fold Segal space has no symmetric
monoidal structure. -/
theorem isEmpty_symmMonoidalStructure_of_not_isCompleteNFoldSegal
    (h : ¬ IsCompleteNFoldSegal C) : IsEmpty (SymmMonoidalStructure C) :=
  ⟨fun s => h (isCompleteNFoldSegal_of_symmMonoidalStructure s)⟩

/-- An n-uple simplicial space with a symmetric monoidal structure has an object, the unit. -/
theorem nonempty_obj_of_symmMonoidalStructure (s : SymmMonoidalStructure C) :
    Nonempty C.Obj := by
  obtain ⟨x⟩ := GammaCompleteSanity.nonempty_obj_obj_one s.isSymmetricMonoidalComplete
  exact ⟨objMap s.underlyingIso.hom x⟩

/-- The empty space, constant in all directions, has no symmetric monoidal structure: there is
no unit object. -/
theorem isEmpty_symmMonoidalStructure_const_pempty (n : ℕ) :
    IsEmpty (SymmMonoidalStructure (const n (discrete.obj PEmpty.{u + 1}))) :=
  ⟨fun s => by
    obtain ⟨x⟩ := nonempty_obj_of_symmMonoidalStructure s
    exact PEmpty.elim (show PEmpty.{u + 1} from x)⟩

/-! ### Examples -/

/-- The symmetric monoidal structure of a commutative monoid on its set of elements, as a
discrete space constant in all directions, here the space of functions from a one-element set
to the monoid. -/
def ofAddCommMonoid (n : ℕ) (M : Type u) [AddCommMonoid M] :
    SymmMonoidalStructure (((gammaConst n).obj (AddCommMonCat.of M)).obj (1 : ℕ)) :=
  ofGamma _ (SymmMonoidalFunctorSanity.isSymmetricMonoidalComplete_gammaConst n M)

/-- The discrete space of a commutative monoid, constant in all directions, has a symmetric
monoidal structure. -/
theorem nonempty_symmMonoidalStructure_const_discrete (n : ℕ) (M : Type u) [AddCommMonoid M] :
    Nonempty (SymmMonoidalStructure (const n (discrete.obj M))) :=
  ⟨transport (ofAddCommMonoid n M)
    ((Functor.const _).mapIso (discrete.mapIso (Equiv.funUnique (Fin 1) M).toIso))⟩

/-- The example of the source: the natural numbers under addition. -/
theorem nonempty_symmMonoidalStructure_const_discrete_nat (n : ℕ) :
    Nonempty (SymmMonoidalStructure (const n (discrete.obj ℕ))) :=
  nonempty_symmMonoidalStructure_const_discrete n ℕ

/-- The vector spaces over a field under the tensor product: a symmetric monoidal structure on
the complete Segal space of vector spaces. -/
theorem nonempty_symmMonoidalStructure_vectGamma_obj_one (K : Type u) [Field K] :
    Nonempty (SymmMonoidalStructure ((vectGamma K).obj (1 : ℕ))) :=
  ⟨ofGamma _ (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K)⟩

/-- The objects of a commutative monoid with a preorder for which multiplication is monotone,
with a morphism from `x` to `y` exactly when `x ≤ y`, carry a symmetric monoidal structure
exactly when the preorder is antisymmetric: otherwise two different elements are isomorphic
objects, and the Segal space is not complete. -/
theorem nonempty_symmMonoidalStructure_orderedGamma_obj_one_iff (M : Type u) [CommMonoid M]
    [Preorder M] [MulLeftMono M] :
    Nonempty (SymmMonoidalStructure ((orderedGamma M).obj (1 : ℕ))) ↔
      ∀ x y : M, x ≤ y → y ≤ x → x = y := by
  refine ⟨fun ⟨s⟩ x y hxy hyx => ?_, fun h =>
    ⟨ofGamma _ ((GammaCompleteSanity.isSymmetricMonoidalComplete_orderedGamma_iff M).2 h)⟩⟩
  by_contra hne
  exact not_isCompleteNFoldSegal_orderedGamma_obj_one M hxy hyx hne
    (isCompleteNFoldSegal_of_symmMonoidalStructure s)

/-! ### The product and the unit -/

/-- The object `z` of `C` is a product of the objects `x` and `y` for the structure `s`. -/
def IsProduct (s : SymmMonoidalStructure C) (x y z : C.Obj) : Prop :=
  IsTensorObj s.gamma (objMap s.underlyingIso.inv x) (objMap s.underlyingIso.inv y)
    (objMap s.underlyingIso.inv z)

/-- The object `x` of `C` is a unit object for the structure `s`. -/
def IsUnit (s : SymmMonoidalStructure C) (x : C.Obj) : Prop :=
  IsUnitObj s.gamma (objMap s.underlyingIso.inv x)

/-- The two maps of the isomorphism of a structure are inverse to each other on objects. -/
theorem objMap_inv_objMap_hom (s : SymmMonoidalStructure C) (a : (s.gamma.obj (1 : ℕ)).Obj) :
    objMap s.underlyingIso.inv (objMap s.underlyingIso.hom a) = a :=
  congrArg (fun φ => objMap φ a) s.underlyingIso.hom_inv_id

/-- The two maps of the isomorphism of a structure are inverse to each other on objects. -/
theorem objMap_hom_objMap_inv (s : SymmMonoidalStructure C) (x : C.Obj) :
    objMap s.underlyingIso.hom (objMap s.underlyingIso.inv x) = x :=
  congrArg (fun φ => objMap φ x) s.underlyingIso.inv_hom_id

/-- Every symmetric monoidal structure has a unit object. -/
theorem exists_isUnit (s : SymmMonoidalStructure C) : ∃ x, IsUnit s x := by
  obtain ⟨u, hu⟩ := exists_isUnitObj_of_isSymmetricMonoidal s.isSymmetricMonoidalComplete.1
  exact ⟨objMap s.underlyingIso.hom u, by rwa [IsUnit, objMap_inv_objMap_hom]⟩

/-- Any two unit objects of a symmetric monoidal structure are equivalent. -/
theorem isEquivalentObj_of_isUnit (s : SymmMonoidalStructure C) {x y : C.Obj}
    (hx : IsUnit s x) (hy : IsUnit s y) : IsEquivalentObj C x y := by
  have h := isEquivalentObj_objMap s.underlyingIso.hom
    (hx.isEquivalentObj s.isSymmetricMonoidalComplete.1 (s.isSymmetricMonoidalComplete.2 _) hy)
  rwa [objMap_hom_objMap_inv, objMap_hom_objMap_inv] at h

/-- Any two objects have a product. -/
theorem exists_isProduct (s : SymmMonoidalStructure C) (x y : C.Obj) :
    ∃ z, IsProduct s x y z := by
  have : SSet.KanComplex ((s.gamma.obj (1 : ℕ)).obj (op (zeroIndex n))) :=
    (s.isSymmetricMonoidalComplete.2 (1 : ℕ)).2.1 _
  obtain ⟨c, hc⟩ := exists_isTensorObj_of_isSymmetricMonoidal
    s.isSymmetricMonoidalComplete.1 (objMap s.underlyingIso.inv x)
    (objMap s.underlyingIso.inv y)
  exact ⟨objMap s.underlyingIso.hom c, by rwa [IsProduct, objMap_inv_objMap_hom]⟩

/-- The product is symmetric: a product of `x` and `y` is a product of `y` and `x`. -/
theorem IsProduct.symm {s : SymmMonoidalStructure C} {x y z : C.Obj} (h : IsProduct s x y z) :
    IsProduct s y x z :=
  IsTensorObj.symm h

/-- The unit law: every object `x` is a product of a unit object and `x`, and of `x` and that
unit object. -/
theorem exists_isUnit_and_isProduct (s : SymmMonoidalStructure C) (x : C.Obj) :
    ∃ u, IsUnit s u ∧ IsProduct s u x x ∧ IsProduct s x u x := by
  obtain ⟨v, hv, h1, h2⟩ := exists_isUnitObj_and_isTensorObj s.gamma
    s.isSymmetricMonoidalComplete.1 (objMap s.underlyingIso.inv x)
  refine ⟨objMap s.underlyingIso.hom v, ?_, ?_, ?_⟩
  · rwa [IsUnit, objMap_inv_objMap_hom]
  · rwa [IsProduct, objMap_inv_objMap_hom]
  · rwa [IsProduct, objMap_inv_objMap_hom]

section Monoid

variable {M : Type u} [AddCommMonoid M]

/-- For the structure of a commutative monoid the product is the sum: `z` is a product of `x`
and `y` exactly when `z = x + y`. -/
theorem isProduct_ofAddCommMonoid_iff (x y z : M) :
    IsProduct (ofAddCommMonoid n M) (gammaConst.ofElement n _ x) (gammaConst.ofElement n _ y)
      (gammaConst.ofElement n _ z) ↔ z = x + y :=
  isTensorObj_gammaConst_iff x y z

/-- For the structure of a commutative monoid the unit object is zero. -/
theorem isUnit_ofAddCommMonoid_iff (x : M) :
    IsUnit (ofAddCommMonoid n M) (gammaConst.ofElement n _ x) ↔ x = 0 :=
  isUnitObj_gammaConst_iff x

/-- In the natural numbers under addition, `3` is a product of `1` and `2`, `4` is not, and
`1` is not a unit object. -/
theorem isProduct_ofAddCommMonoid_nat :
    IsProduct (ofAddCommMonoid n ℕ) (gammaConst.ofElement n _ 1) (gammaConst.ofElement n _ 2)
        (gammaConst.ofElement n _ 3) ∧
      ¬ IsProduct (ofAddCommMonoid n ℕ) (gammaConst.ofElement n _ 1)
        (gammaConst.ofElement n _ 2) (gammaConst.ofElement n _ 4) ∧
        ¬ IsUnit (ofAddCommMonoid n ℕ) (gammaConst.ofElement n _ 1) :=
  ⟨(isProduct_ofAddCommMonoid_iff 1 2 3).2 rfl,
    fun h => absurd ((isProduct_ofAddCommMonoid_iff 1 2 4).1 h) (by decide),
    fun h => absurd ((isUnit_ofAddCommMonoid_iff 1).1 h) (by decide)⟩

end Monoid

/-! ### A structure is a datum -/

/-- The structure on the two-element set given by the multiplication of the integers modulo
two, on the same space as the structure given by their addition. -/
def zmodTwoMul (n : ℕ) :
    SymmMonoidalStructure (((gammaConst n).obj (AddCommMonCat.of (ZMod 2))).obj (1 : ℕ)) :=
  ⟨(gammaConst n).obj (AddCommMonCat.of (Additive (ZMod 2))),
    SymmMonoidalFunctorSanity.isSymmetricMonoidalComplete_gammaConst n (Additive (ZMod 2)),
    Iso.refl _⟩

/-- One space may carry several symmetric monoidal structures: on the two-element set, zero is
a unit object for the addition of the integers modulo two and not for their multiplication,
whose unit object is one. -/
theorem isUnit_ofAddCommMonoid_zmod_two_and_not_isUnit_zmodTwoMul (n : ℕ) :
    IsUnit (ofAddCommMonoid n (ZMod 2)) (gammaConst.ofElement n _ 0) ∧
      ¬ IsUnit (zmodTwoMul n) (gammaConst.ofElement n _ 0) ∧
        IsUnit (zmodTwoMul n) (gammaConst.ofElement n _ 1) :=
  ⟨(isUnit_ofAddCommMonoid_iff 0).2 rfl,
    fun h => absurd ((isUnitObj_gammaConst_iff (M := Additive (ZMod 2)) (n := n)
      (Additive.ofMul (0 : ZMod 2))).1 h) (by decide),
    (isUnitObj_gammaConst_iff (M := Additive (ZMod 2)) (n := n)
      (Additive.ofMul (1 : ZMod 2))).2 rfl⟩

/-! ### Symmetric monoidal functors -/

/-- The symmetric monoidal functors between the structures of two commutative monoids are the
additive maps, through their values at the objects. -/
theorem exists_equiv_addMonoidHom (M N : Type) [AddCommMonoid M] [AddCommMonoid N] :
    ∃ e : SymmMonoidalFunctor (ofAddCommMonoid n M).gamma (ofAddCommMonoid n N).gamma ≃
        (M →+ N),
      ∀ Z a, e Z a = gammaConst.toElement
        (SymmMonoidalFunctorSanity.value Z (gammaConst.ofElement n (op (zeroIndex n)) a)) :=
  SymmMonoidalFunctorSanity.exists_equiv_addMonoidHom.2.2

end SymmMonoidalStructureSanity

end HigherCat
