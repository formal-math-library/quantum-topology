/-
The factorization algebra of pointed categories, and its factorization objects.
-/
import Canon.Lemmas.ComplementaryLemmas.CatHomomorphism.Inclusion
import Canon.Lemmas.ComplementaryLemmas.CatHomomorphism.Transformation
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategories.Functor
import Canon.RepresentationTheory.GeometricLanglands.BoundaryTheory

/-!
# Factorization categories

Let every point `x` of a set `P` carry a category `A_x` with an object `a_x`.  The products `Z_F`
of the categories `A_x` over the points of finite families `F` of finite subsets of `P`, with the
functors that put `a_x` at new points `x`, are a unital factorization algebra on `P` with values in
categories.  Objects `T_x` of `A_x` with morphisms `p_x : a_x ⟶ T_x` are a factorization object of
it: its value at `F` is the family of the objects `T_x`, and its map from the unit is the family of
the morphisms `p_x`.

* `ComplementaryLemmas.FactorizationCategories.factorizationAlgebra A a`: the factorization algebra.
* `ComplementaryLemmas.FactorizationCategories.factorizationObject p`: the factorization object.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace ComplementaryLemmas.FactorizationCategories

variable {P : Type w} (A : P → Type u) [∀ x, Category.{v} (A x)] (a T : ∀ x, A x)

/-- The unital factorization algebra on `P` with values in categories of categories `A_x` with
objects `a_x`. -/
def factorizationAlgebra :
    UnitalFactorizationAlgebra CatCartesian.symMonBicat.{max w v, max w u} P where
  toHomomorphism := CatHomomorphism.ofBraided (functor A a)
  isEquivalence_map f hf :=
    ⟨(restrict f).toCatHom,
      ⟨eqToIso (congrArg Functor.toCatHom (extend_comp_restrict A a f)).symm⟩,
      ⟨eqToIso (congrArg Functor.toCatHom (restrict_comp_extend A a f hf))⟩⟩

/-- The value of the factorization algebra at a family `F` is the product of the categories `A_x`
over the points of `F`. -/
theorem factorizationAlgebra_obj (F : FinsetFamily P) :
    (factorizationAlgebra A a).toHomomorphism.obj ⟨F⟩ = Cat.of (Value A F) :=
  rfl

/-- The functor of the factorization algebra at a disjoint inclusion puts the objects `a_x` at the
new points `x`. -/
theorem factorizationAlgebra_map {F G : FinsetFamily P} (f : F ⟶ G) :
    (factorizationAlgebra A a).toHomomorphism.map f.toLoc = (extend A a f).toCatHom :=
  rfl

/-- The factorization algebra is a strict homomorphism to categories. -/
instance : CatHomomorphism.IsStrictHom (factorizationAlgebra A a).toHomomorphism :=
  inferInstanceAs (CatHomomorphism.IsStrictHom (CatHomomorphism.ofBraided (functor A a)))

/-! ### The section of a family of objects -/

/-- The constant functor `Z_F ⥤ Z_G` at the family of the objects `T_x`. -/
def constant (F G : FinsetFamily P) : Value A F ⥤ Value A G :=
  (Functor.const _).obj fun q => T q.2.1

/-- If no point is new, the functor `Z_F ⥤ Z_G` sends the family of the objects `T_x` to the family
of the objects `T_x`. -/
theorem constant_comp_extend (E : FinsetFamily P) {F G : FinsetFamily P} (f : F ⟶ G)
    (hf : FinsetFamily.exact P f) : constant A T E F ⋙ extend A a f = constant A T E G := by
  refine Functor.pi_ext _ _ ?_
  rintro ⟨l, x, hx⟩
  obtain ⟨k, rfl, hk⟩ := hf l x hx
  exact congrArg (constant A T E F ⋙ ·) (extend_comp_eval A a f k x hk hx)

/-- The functor of the disjoint inclusion of the empty family puts the object `a_x` at every
point `x`. -/
theorem extend_of_empty {F : FinsetFamily P} (f : FinsetFamily.empty P ⟶ F) :
    extend A a f = constant A a (FinsetFamily.empty P) F :=
  Functor.pi_ext _ _ fun q => extend_comp_eval_of_notMem A a f q fun k => k.elim

/-- Finite families of finite subsets of `P` with the exact maps. -/
abbrev ExactFamily (P : Type w) : SymMonBicat :=
  LocallyDiscrete.symMonBicat (WideSubcategory (FinsetFamily.exact P))

/-- The constant homomorphism `F ↦ Z_()` on exact maps. -/
abbrev source : SymmetricMonoidalHomomorphism (ExactFamily P)
    CatCartesian.symMonBicat.{max w v, max w u} :=
  (LocallyDiscrete.symmetricMonoidalHomomorphism (FinsetFamily.constEmpty P)).comp
    (factorizationAlgebra A a).toHomomorphism

/-- The homomorphism `F ↦ Z_F` on exact maps. -/
abbrev target : SymmetricMonoidalHomomorphism (ExactFamily P)
    CatCartesian.symMonBicat.{max w v, max w u} :=
  (LocallyDiscrete.symmetricMonoidalHomomorphism
    (wideSubcategoryInclusion (FinsetFamily.exact P))).comp
    (factorizationAlgebra A a).toHomomorphism

/-- The section `F ↦ (T_x)` of the factorization algebra of a family of objects `T_x` of `A_x`. -/
def sectionOf : SymmetricMonoidalTransformation (source A a) (target A a) :=
  CatHomomorphism.transformation (fun F => (constant A T (FinsetFamily.empty P) F.as.obj).toCatHom)
    (fun f => congrArg Functor.toCatHom
      (constant_comp_extend A a T (FinsetFamily.empty P) f.as.1 f.as.2).symm)
    (fun F G => by
      refine congrArg Functor.toCatHom (Functor.pi_ext _ _ ?_)
      have h (k) (x) := extend_comp_eval A a (𝟙 (F.as.obj.sum G.as.obj)) k x
      rintro ⟨k | k, x, hx⟩
      · exact congrArg (((constant A T (FinsetFamily.empty P) F.as.obj).prod
          (constant A T (FinsetFamily.empty P) G.as.obj) ⋙ juxtapose A _ _) ⋙ ·)
          (h (Sum.inl k) x hx hx)
      · exact congrArg (((constant A T (FinsetFamily.empty P) F.as.obj).prod
          (constant A T (FinsetFamily.empty P) G.as.obj) ⋙ juxtapose A _ _) ⋙ ·)
          (h (Sum.inr k) x hx hx))
    (congrArg Functor.toCatHom (Functor.pi_ext _ _ fun p => p.1.elim))

/-- The section of a family of objects is a strict transformation. -/
instance : CatHomomorphism.IsStrictTransformation (sectionOf A a T) where
  naturality _ := Cat.Hom₂.IsEqToHom.eqToIso_hom _
  tensorMod _ _ := Cat.Hom₂.IsEqToHom.eqToIso_hom _
  unitMod := Cat.Hom₂.IsEqToHom.eqToIso_hom _

/-- The unit of the factorization algebra is a strict transformation. -/
instance : CatHomomorphism.IsStrictTransformation (factorizationAlgebra A a).unit :=
  inferInstanceAs (CatHomomorphism.IsStrictTransformation
    ((LocallyDiscrete.symmetricMonoidalTransformation (FinsetFamily.fromEmpty P)).postWhisker
      (factorizationAlgebra A a).toHomomorphism))

/-! ### The map from the unit -/

section Heq

variable {C : Type*} [Category C] {D : Type*} [Category D]

/-- Morphisms of a product category between equal objects with equal components are equal. -/
theorem pi_heq {I : Type*} {C : I → Type*} [∀ i, Category (C i)] {X X' Y Y' : ∀ i, C i}
    (hX : X = X') (hY : Y = Y') {f : X ⟶ Y} {g : X' ⟶ Y'} (h : ∀ i, HEq (f i) (g i)) :
    HEq f g := by
  subst hX hY
  exact heq_of_eq (funext fun i => eq_of_heq (h i))

/-- Equal functors have equal values at a morphism. -/
theorem functor_map_heq {S S' : C ⥤ D} (h : S = S') {X Y : C} (f : X ⟶ Y) :
    HEq (S.map f) (S'.map f) := by
  subst h
  rfl

/-- A functor has equal values at equal morphisms. -/
theorem map_heq (S : C ⥤ D) {X X' Y Y' : C} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y}
    {g : X' ⟶ Y'} (h : HEq f g) : HEq (S.map f) (S.map g) := by
  subst hX hY
  rw [eq_of_heq h]

/-- Pairs of equal morphisms are equal. -/
theorem prod_heq {X X' Y Y' : C} {Z Z' W W' : D} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (hW : W = W') {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Z ⟶ W} {g' : Z' ⟶ W'} (h : HEq f f')
    (h' : HEq g g') :
    HEq ((f, g) : (X, Z) ⟶ (Y, W)) ((f', g') : (X', Z') ⟶ (Y', W')) := by
  subst hX hY hZ hW
  rw [eq_of_heq h, eq_of_heq h']

end Heq

variable {A a T} (p : ∀ x, a x ⟶ T x)

/-- The family of the morphisms `p_x` over the points of `F`, a morphism of `Z_F`. -/
def family (F : FinsetFamily P) :
    (fun q => a q.2.1 : Value A F) ⟶ (fun q => T q.2.1 : Value A F) :=
  fun q => p q.2.1

/-- If no point is new, the functor `Z_F ⥤ Z_G` sends the family of the morphisms `p_x` to the
family of the morphisms `p_x`. -/
theorem extend_map_family {F G : FinsetFamily P} (f : F ⟶ G) (hf : FinsetFamily.exact P f) :
    HEq ((extend A a f).map (family p F)) (family p G) := by
  refine pi_heq ?_ ?_ ?_
  · exact Functor.congr_obj (constant_comp_extend A a a F f hf) fun q => a q.2.1
  · exact Functor.congr_obj (constant_comp_extend A a T F f hf) fun q => a q.2.1
  · rintro ⟨l, x, hx⟩
    obtain ⟨k, rfl, hk⟩ := hf l x hx
    exact functor_map_heq (extend_comp_eval A a f k x hk hx) (family p F)

/-- The functor `Z_F × Z_G ⥤ Z_(F, G)` sends the two families of the morphisms `p_x` to the family
of the morphisms `p_x`. -/
theorem juxtapose_map_family (F G : FinsetFamily P) :
    HEq ((juxtapose A F G ⋙ extend A a (𝟙 (F.sum G))).map (family p F ×ₘ family p G))
      (family p (F.sum G)) := by
  rw [extend_id]
  refine pi_heq ?_ ?_ ?_
  · funext q
    obtain ⟨k | k, x⟩ := q <;> rfl
  · funext q
    obtain ⟨k | k, x⟩ := q <;> rfl
  · rintro ⟨k | k, x⟩ <;> rfl

/-- The natural transformation from the unit to the section of the objects `T_x` with the
morphisms `p_x` as components. -/
def unitApp (F : (ExactFamily P).carrier) :
    (factorizationAlgebra A a).unit.app F ⟶ (sectionOf A a T).app F :=
  eqToHom (congrArg Functor.toCatHom
    (extend_of_empty A a ((FinsetFamily.fromEmpty P).app F.as))) ≫
      ((Functor.const (Value A (FinsetFamily.empty P))).map (family p F.as.obj)).toCatHom₂

/-- The component of `unitApp` is the family of the morphisms `p_x`. -/
theorem unitApp_heq (F : (ExactFamily P).carrier) (X : Value A (FinsetFamily.empty P)) :
    HEq ((unitApp p F).toNatTrans.app X) (family p F.as.obj) := by
  obtain ⟨h, e⟩ := (Cat.Hom₂.IsEqToHom.of_eq (congrArg Functor.toCatHom
    (extend_of_empty A a ((FinsetFamily.fromEmpty P).app F.as)))).exists_eq X
  have : (unitApp p F).toNatTrans.app X = eqToHom h ≫ family p F.as.obj := by
    rw [← e]
    rfl
  rw [this]
  exact eqToHom_comp_heq _ _

/-- The unit has the value `(a_x)` at `F`. -/
theorem unit_obj (F : (ExactFamily P).carrier) (X : Value A (FinsetFamily.empty P)) :
    ((factorizationAlgebra A a).unit.app F).toFunctor.obj X =
      (fun q => a q.2.1 : Value A F.as.obj) :=
  Functor.congr_obj (extend_of_empty A a ((FinsetFamily.fromEmpty P).app F.as)) X

/-- The factorization object of a family of objects `T_x` of `A_x` with morphisms
`p_x : a_x ⟶ T_x`. -/
def factorizationObject : (factorizationAlgebra A a).FactorizationObject where
  toTransformation := sectionOf A a T
  fromUnit := CatHomomorphism.modification _ _ (unitApp p)
    (fun {F G} f X => (unitApp_heq p G _).trans ((map_heq (extend A a f.as.1) (unit_obj F X) rfl
      (unitApp_heq p F X)).trans (extend_map_family p f.as.1 f.as.2)).symm)
    (fun F G X Y => ((map_heq (juxtapose A F.as.obj G.as.obj ⋙ extend A a (𝟙 _))
      (congrArg₂ Prod.mk (unit_obj F X) (unit_obj G Y)) rfl (prod_heq (unit_obj F X) rfl
        (unit_obj G Y) rfl (unitApp_heq p F X) (unitApp_heq p G Y))).trans
      (juxtapose_map_family p _ _)).trans
        (unitApp_heq p ((ExactFamily P).monoidal.tensorObj F G) _).symm)
    ⟨fun _ => ⟨funext fun q => q.1.elim, funext fun q => q.1.elim⟩⟩

/-- The value at `F` of the factorization object of the objects `T_x` is the family `(T_x)`. -/
theorem factorizationObject_app_obj (F : FinsetFamily P)
    (X : Cat.chosenTerminal.{max w v, max w u}) :
    ((factorizationObject p).app F).toFunctor.obj X = (fun q => T q.2.1 : Value A F) :=
  rfl

/-- The unit morphism at `F` of the factorization object of the morphisms `p_x` is the family
`(p_x)`. -/
theorem factorizationObject_unitMap_app (F : FinsetFamily P)
    (X : Cat.chosenTerminal.{max w v, max w u}) :
    HEq (((factorizationObject p).unitMap F).toNatTrans.app X) (family p F) :=
  unitApp_heq p ⟨⟨F⟩⟩ _

end ComplementaryLemmas.FactorizationCategories

end
