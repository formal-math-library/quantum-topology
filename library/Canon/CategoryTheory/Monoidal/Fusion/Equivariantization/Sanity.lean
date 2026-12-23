/-
Tests for the equivariant objects of a monoidal functor to autoequivalences and the forgetful
functor of the equivariantization.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Equivariantization
import Canon.Lemmas.CategoryTheory.CategoryActionSingleObj
import Canon.Lemmas.CategoryTheory.CategoryActionSwap
import Canon.Lemmas.CategoryTheory.CategoryActionTrivial
import Canon.Lemmas.TensorCat.EquivariantObject
import Canon.Lemmas.TensorCat.EquivariantObjectLink
import Canon.TensorCat.CategoryGroupAction.Examples
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for the equivariantization and its forgetful functor

For an action `T` of a group `G` on a category `C`, given as a monoidal functor to the
autoequivalences of `C`, the tests below concern the equivariant objects
`CategoryTheory.CategoryAction.EquivariantObject`, their morphisms
`CategoryTheory.CategoryAction.EquivariantObject.Hom` and the forgetful functor from the
equivariantization to `C`, the helper `Equivariantization.forget` below.

* General properties: the forgetful functor is faithful and reflects isomorphisms; it is the
  forgetful functor of `TensorCat.EquivariantObject` under the equivalence of the two notions;
  the structure isomorphism at the unit element is the unit isomorphism of the action; when
  `C` is idempotent complete, so is the equivariantization; sums and scalar multiples of
  morphisms are computed in `C`.
* The trivial group: the forgetful functor is an equivalence.
* The trivial action: equivariant structures are representations of the group, every object
  carries one, and the forgetful functor is essentially surjective but neither full nor
  injective on isomorphism classes (the set `Bool` with two actions of its permutations).
* An action in which every element, the unit element included, moves every object: the
  forgetful functor returns the underlying object and not a translate of it.
* The group of order three acting on the cyclic group of order seven by doubling: a morphism
  between two coboundary structures on the one object is the difference of the coboundaries,
  so the morphisms depend on the action, here by elements that are not their own inverses.
* Translations of a non-trivial group on its own discrete category: there is no equivariant
  object, so the forgetful functor is not essentially surjective.
-/

namespace CategoryTheory.CategoryAction.EquivariantizationSanity

open TensorCat (CategoryGroupAction)

universe w v u

/-- The forgetful functor from the equivariantization to `C`, which sends an
equivariant object `(X, u)` to `X` and a morphism of equivariant objects to its underlying
morphism of `C`. -/
def Equivariantization.forget {G : Type w} [Group G] {C : Type u} [Category.{v} C]
    (T : CategoryAction G C) : T.Equivariantization ⥤ C where
  obj X := X.obj
  map f := f.hom

section General

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] (T : CategoryAction G C)

/-- The forgetful functor sends an equivariant object to its underlying object and a morphism
to its underlying morphism. -/
theorem forget_obj_and_map {X Y : T.Equivariantization} (f : X ⟶ Y) :
    (Equivariantization.forget T).obj X = X.obj ∧ (Equivariantization.forget T).map f = f.hom :=
  ⟨rfl, rfl⟩

/-- The forgetful functor is faithful: a morphism of equivariant objects is determined by its
underlying morphism. -/
theorem forget_faithful : (Equivariantization.forget T).Faithful where
  map_injective h := Equivariantization.hom_ext h

/-- The identity of an equivariant object is the identity of the underlying object, and the
composite of two morphisms of equivariant objects is their composite in `C`. -/
theorem id_hom_and_comp_hom {X Y Z : T.Equivariantization} (f : X ⟶ Y) (f' : Y ⟶ Z) :
    (𝟙 X : X ⟶ X).hom = 𝟙 X.obj ∧ (f ≫ f').hom = f.hom ≫ f'.hom :=
  ⟨rfl, rfl⟩

/-- The isomorphisms `T.mulIso g h` from acting by `h` and then by `g` to acting by `g * h`
are associative. -/
theorem mulIso_assoc (g h k : G) (X : C) :
    (T.mulIso g h).hom.app ((T.act k).obj X) ≫ (T.mulIso (g * h) k).hom.app X =
      (T.act g).map ((T.mulIso h k).hom.app X) ≫ (T.mulIso g (h * k)).hom.app X ≫
        eqToHom (congrArg (fun m => (T.act m).obj X) (mul_assoc g h k).symm) :=
  CategoryAction.mulIso_assoc T g h k X

/-- Under the equivalence with the equivariant objects of `TensorCat.EquivariantObject`, the
forgetful functor is the forgetful functor of that notion. -/
theorem equivalence_functor_comp_forget :
    (TensorCat.EquivariantObject.equivalenceOfCategoryAction T).functor ⋙
        TensorCat.EquivariantObject.forget (CategoryGroupAction.ofCategoryAction T) =
      Equivariantization.forget T :=
  rfl

/-- The structure isomorphism of an equivariant object at the unit element is the unit
isomorphism of the action at the underlying object: it is not an additional datum. -/
theorem iso_one (X : T.Equivariantization) :
    (X.iso 1).hom = (CategoryGroupAction.ofCategoryAction T).unitIso.hom.app X.obj :=
  ((TensorCat.EquivariantObject.equivalenceOfCategoryAction T).functor.obj X).u_one

/-- The forgetful functor reflects isomorphisms: a morphism of equivariant objects whose
underlying morphism is an isomorphism of `C` is an isomorphism. -/
theorem isIso_of_isIso_forget_map {X Y : T.Equivariantization} (f : X ⟶ Y)
    [IsIso ((Equivariantization.forget T).map f)] : IsIso f := by
  have hf : IsIso f.hom := ‹IsIso ((Equivariantization.forget T).map f)›
  have hinv (g : G) : (T.act g).map (inv f.hom) ≫ (X.iso g).hom = (Y.iso g).hom ≫ inv f.hom := by
    rw [← cancel_epi ((T.act g).map f.hom), ← Functor.map_comp_assoc, IsIso.hom_inv_id,
      Functor.map_id, Category.id_comp, ← Category.assoc, f.comm g, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  exact ⟨⟨⟨inv f.hom, hinv⟩, Equivariantization.hom_ext (IsIso.hom_inv_id f.hom),
    Equivariantization.hom_ext (IsIso.inv_hom_id f.hom)⟩⟩

end General

section IdempotentComplete

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] (T : CategoryAction G C)

/-- When `C` is idempotent complete, so is the equivariantization: an idempotent endomorphism
of an equivariant object splits in `C`, and the image carries the equivariant structure for
which the two morphisms of the splitting are morphisms of equivariant objects. -/
theorem isIdempotentComplete_equivariantization [IsIdempotentComplete C] :
    IsIdempotentComplete T.Equivariantization := by
  refine ⟨fun X p hp => ?_⟩
  have hp' : p.hom ≫ p.hom = p.hom := congrArg EquivariantObject.Hom.hom hp
  obtain ⟨Y, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split X.obj p.hom hp'
  have hip : i ≫ p.hom = i := by rw [← hei, ← Category.assoc, hie, Category.id_comp]
  have hpe : p.hom ≫ e = e := by rw [← hei, Category.assoc, hie, Category.comp_id]
  have hiso (g : G) :
      (T.act g).map i ≫ (X.iso g).hom ≫ e ≫ i = (T.act g).map i ≫ (X.iso g).hom := by
    rw [hei, ← p.comm g, ← Functor.map_comp_assoc, hip]
  have hiso' (g : G) :
      (T.act g).map e ≫ (T.act g).map i ≫ (X.iso g).hom ≫ e = (X.iso g).hom ≫ e := by
    rw [← Functor.map_comp_assoc, hei, reassoc_of% (p.comm g), hpe]
  let Y' : T.Equivariantization :=
    { obj := Y
      iso := fun g =>
        { hom := (T.act g).map i ≫ (X.iso g).hom ≫ e
          inv := i ≫ (X.iso g).inv ≫ (T.act g).map e
          hom_inv_id := by
            rw [Category.assoc, Category.assoc, reassoc_of% (hiso g), Iso.hom_inv_id_assoc,
              ← Functor.map_comp, hie, Functor.map_id]
          inv_hom_id := by
            rw [Category.assoc, Category.assoc, hiso' g, Iso.inv_hom_id_assoc, hie] }
      iso_mul := fun g h => by
        have hnat := (T.mulIso g h).hom.naturality i
        rw [Functor.comp_map] at hnat
        change (T.mulIso g h).hom.app Y ≫ (T.act (g * h)).map i ≫ (X.iso (g * h)).hom ≫ e =
          (T.act g).map ((T.act h).map i ≫ (X.iso h).hom ≫ e) ≫
            (T.act g).map i ≫ (X.iso g).hom ≫ e
        rw [← reassoc_of% hnat, reassoc_of% (X.iso_mul g h), Functor.map_comp, Functor.map_comp,
          Category.assoc, Category.assoc, hiso' g] }
  refine ⟨Y', ⟨i, fun g => ?_⟩, ⟨e, fun g => hiso' g⟩, Equivariantization.hom_ext hie,
    Equivariantization.hom_ext hei⟩
  change _ = ((T.act g).map i ≫ (X.iso g).hom ≫ e) ≫ i
  rw [Category.assoc, Category.assoc, hiso g]

end IdempotentComplete

section Linear

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  (T : CategoryAction G C)

/-- The forgetful functor is additive: the sum of two morphisms of equivariant objects is
computed in `C`. -/
theorem forget_map_add [∀ g, (T.act g).Additive] {X Y : T.Equivariantization} (f f' : X ⟶ Y) :
    (Equivariantization.forget T).map (f + f') =
      (Equivariantization.forget T).map f + (Equivariantization.forget T).map f' :=
  rfl

/-- The forgetful functor is linear: the multiple of a morphism of equivariant objects by a
scalar is computed in `C`. -/
theorem forget_map_smul {k : Type w} [Semiring k] [Linear k C] [∀ g, (T.act g).Linear k]
    {X Y : T.Equivariantization} (r : k) (f : X ⟶ Y) :
    (Equivariantization.forget T).map (r • f) = r • (Equivariantization.forget T).map f :=
  rfl

end Linear

section TrivialGroup

variable {G : Type w} [Group G] [Subsingleton G] {C : Type u} [Category.{v} C]
  (T : CategoryAction G C)

/-- For the trivial group every morphism of `C` between the underlying objects of two
equivariant objects is a morphism of equivariant objects. -/
theorem forget_full_of_subsingleton : (Equivariantization.forget T).Full where
  map_surjective {X Y} f := by
    refine ⟨⟨f, fun g => ?_⟩, rfl⟩
    obtain rfl : g = 1 := Subsingleton.elim _ _
    rw [iso_one, iso_one]
    exact (CategoryGroupAction.ofCategoryAction T).unitIso.hom.naturality f

/-- For an action of the trivial group, in the sense of `TensorCat.CategoryGroupAction`, every
object carries an equivariant structure, given by the unit isomorphism of the action. -/
theorem exists_equivariantObject_obj_eq_of_subsingleton (S : CategoryGroupAction G C) (X : C) :
    ∃ E : TensorCat.EquivariantObject S, E.obj = X := by
  have hX (g : G) : (S.F g).obj X = (S.F 1).obj X :=
    congrArg (fun m => (S.F m).obj X) (Subsingleton.elim g 1)
  refine ⟨{ obj := X
            u := fun g =>
              { hom := eqToHom (hX g) ≫ S.unitIso.hom.app X
                inv := S.unitIso.inv.app X ≫ eqToHom (hX g).symm
                hom_inv_id := by
                  rw [Category.assoc, Iso.hom_inv_id_app_assoc, eqToHom_trans, eqToHom_refl]
                inv_hom_id := by
                  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
                    Iso.inv_hom_id_app]
                  rfl }
            comm := fun g h => ?_ }, rfl⟩
  obtain rfl : g = 1 := Subsingleton.elim _ _
  obtain rfl : h = 1 := Subsingleton.elim _ _
  have key := S.map_unitIso_hom_app X
  rw [NatTrans.comp_app, S.congrIso_hom_app] at key
  change (S.γ 1 1).hom.app X ≫ eqToHom (hX (1 * 1)) ≫ S.unitIso.hom.app X =
    (S.F 1).map (eqToHom (hX 1) ≫ S.unitIso.hom.app X) ≫ eqToHom (hX 1) ≫ S.unitIso.hom.app X
  rw [eqToHom_refl, Category.id_comp, key, Category.assoc]

/-- For the trivial group every object of `C` carries an equivariant structure. -/
theorem forget_essSurj_of_subsingleton : (Equivariantization.forget T).EssSurj where
  mem_essImage X := by
    obtain ⟨E, rfl⟩ := exists_equivariantObject_obj_eq_of_subsingleton
      (CategoryGroupAction.ofCategoryAction T) X
    exact ⟨(TensorCat.EquivariantObject.equivalenceOfCategoryAction T).inverse.obj E,
      ⟨Iso.refl _⟩⟩

/-- For the trivial group the forgetful functor from the equivariantization to `C` is an
equivalence of categories. -/
theorem forget_isEquivalence_of_subsingleton : (Equivariantization.forget T).IsEquivalence where
  faithful := forget_faithful T
  full := forget_full_of_subsingleton T
  essSurj := forget_essSurj_of_subsingleton T

end TrivialGroup

section Trivial

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C]

/-- In the trivial action every element acts by the identity functor, and the isomorphisms
`mulIso` are identities. -/
theorem trivial_act_and_mulIso (g h : G) (X : C) :
    (trivial G C).act g = 𝟭 C ∧ ((trivial G C).mulIso g h).hom.app X = 𝟙 X :=
  ⟨rfl, rfl⟩

/-- For the trivial action the structure isomorphisms of an equivariant object are
multiplicative: they form a representation of the group on the object. -/
theorem trivial_iso_mul (X : (trivial G C).Equivariantization) (g h : G) :
    (X.iso (g * h)).hom = (X.iso h).hom ≫ (X.iso g).hom :=
  (Category.id_comp _).symm.trans (X.iso_mul g h)

/-- For the trivial action, a family of automorphisms of an object that is multiplicative in
this sense is an equivariant structure. -/
theorem trivial_exists_of_mul (X : C) (a : G → (X ≅ X))
    (ha : ∀ g h, (a (g * h)).hom = (a h).hom ≫ (a g).hom) :
    ∃ E : (trivial G C).Equivariantization, E.obj = X ∧ ∀ g, HEq (E.iso g) (a g) :=
  ⟨{ obj := X, iso := a, iso_mul := fun g h => (Category.id_comp _).trans (ha g h) }, rfl,
    fun _ => HEq.rfl⟩

/-- For the trivial action every object carries an equivariant structure, so that the
forgetful functor is essentially surjective. -/
theorem forget_essSurj_trivial : (Equivariantization.forget (trivial G C)).EssSurj where
  mem_essImage X :=
    ⟨{ obj := X, iso := fun _ => Iso.refl X, iso_mul := fun _ _ => rfl }, ⟨Iso.refl _⟩⟩

end Trivial

section TrivialTypes

/-- The set `Bool` with every permutation acting by itself, as an equivariant object for the
trivial action of the group of permutations of `Bool` on sets. -/
def boolPerm : (trivial (Equiv.Perm Bool) Type).Equivariantization where
  obj := Bool
  iso g := g.toIso
  iso_mul _ _ := rfl

/-- The set `Bool` with every permutation acting by the identity. -/
def boolPlain : (trivial (Equiv.Perm Bool) Type).Equivariantization where
  obj := Bool
  iso _ := Iso.refl Bool
  iso_mul _ _ := rfl

/-- The two equivariant objects have the same underlying object. -/
theorem forget_obj_boolPerm_eq :
    (Equivariantization.forget _).obj boolPerm = (Equivariantization.forget _).obj boolPlain :=
  rfl

/-- The identity map of `Bool` is not a morphism between these two equivariant objects. -/
theorem not_exists_hom_boolPerm_boolPlain_hom_eq_id :
    ¬ ∃ f : boolPerm ⟶ boolPlain, f.hom = 𝟙 Bool := by
  rintro ⟨f, hf⟩
  have h := f.comm (Equiv.swap true false)
  rw [hf] at h
  exact Bool.noConfusion (congrArg (fun f : Bool ⟶ Bool => f true) h : true = false)

/-- The forgetful functor is not full in general: not every morphism of `C` between the
underlying objects of two equivariant objects is a morphism of equivariant objects. -/
theorem not_full_forget_trivial :
    ¬ (Equivariantization.forget (trivial (Equiv.Perm Bool) Type)).Full := fun _ =>
  not_exists_hom_boolPerm_boolPlain_hom_eq_id
    ((Equivariantization.forget (trivial (Equiv.Perm Bool) Type)).map_surjective
      (X := boolPerm) (Y := boolPlain) (𝟙 Bool))

/-- There is no morphism from `Bool` with the identity action to `Bool` with the permutation
action: its underlying map would take values in the points fixed by the transposition. -/
theorem isEmpty_hom_boolPlain_boolPerm : IsEmpty (boolPlain ⟶ boolPerm) := by
  refine ⟨fun f => ?_⟩
  have h := congrArg (fun f : Bool ⟶ Bool => f true) (f.comm (Equiv.swap true false))
  have h2 : Equiv.swap true false (f.hom true) = f.hom true := h
  have key : ∀ b : Bool, Equiv.swap true false b ≠ b := by decide
  exact key _ h2

/-- The two equivariant structures on `Bool` are not isomorphic: the forgetful functor does
not determine an equivariant object by its underlying object. -/
theorem isEmpty_iso_boolPlain_boolPerm : IsEmpty (boolPlain ≅ boolPerm) :=
  ⟨fun e => isEmpty_hom_boolPlain_boolPerm.false e.hom⟩

/-- A morphism of equivariant objects that is not an identity: the constant map with value
`true`, from `Bool` with the permutation action to `Bool` with the identity action. -/
def constTrue : boolPerm ⟶ boolPlain where
  hom := TypeCat.ofHom fun _ => true
  comm _ := rfl

/-- The underlying map of `constTrue` is not the identity of `Bool`. -/
theorem constTrue_hom_ne_id : constTrue.hom ≠ 𝟙 Bool := fun h =>
  Bool.noConfusion (congrArg (fun f : Bool ⟶ Bool => f false) h : true = false)

/-- The morphisms from `Bool` with the permutation action to `Bool` with the identity action
are the maps that are constant on the orbit, that is, the two constant maps. -/
theorem exists_hom_boolPerm_boolPlain_iff (φ : Bool → Bool) :
    (∃ f : boolPerm ⟶ boolPlain, ∀ b, f.hom b = φ b) ↔ φ true = φ false := by
  constructor
  · rintro ⟨f, hf⟩
    have h := congrArg (fun f : Bool ⟶ Bool => f true) (f.comm (Equiv.swap true false))
    have h2 : f.hom true = f.hom false := h
    exact (hf true).symm.trans (h2.trans (hf false))
  · intro h
    refine ⟨⟨TypeCat.ofHom φ, fun g => ?_⟩, fun _ => rfl⟩
    ext b
    change φ b = φ (g b)
    cases b <;> cases hb : g true <;> cases hb' : g false <;> simp_all

end TrivialTypes

section Doubling

/-- Doubling as an action of the group of order three on the group of order seven, since
`2 ^ 3 = 1` modulo `7`. -/
def doublingHom : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7)) where
  toFun g :=
    { toFun := fun x => Multiplicative.ofAdd (2 ^ g.toAdd.val * x.toAdd)
      invFun := fun x => Multiplicative.ofAdd (2 ^ (-g.toAdd).val * x.toAdd)
      left_inv := by revert g; decide
      right_inv := by revert g; decide
      map_mul' := by revert g; decide }
  map_one' := MulEquiv.ext (by decide)
  map_mul' := fun g h => MulEquiv.ext (by revert g h; decide)

/-- The action of the group of order three on the one-object category of the group of order
seven: each element acts by a power of the doubling automorphism. -/
def doubling :
    CategoryAction (Multiplicative (ZMod 3)) (SingleObj (Multiplicative (ZMod 7))) :=
  CategoryAction.singleObj doublingHom

/-- The one object of the category with the coboundary of `a` as structure:
`u_g = a - 2 ^ g a`, written additively. -/
noncomputable def coboundary (a : ZMod 7) : doubling.Equivariantization where
  obj := SingleObj.star _
  iso g :=
    { hom := Multiplicative.ofAdd (a - 2 ^ g.toAdd.val * a)
      inv := Multiplicative.ofAdd (2 ^ g.toAdd.val * a - a)
      hom_inv_id := show Multiplicative.ofAdd (2 ^ g.toAdd.val * a - a) *
        Multiplicative.ofAdd (a - 2 ^ g.toAdd.val * a) = 1 by simp
      inv_hom_id := show Multiplicative.ofAdd (a - 2 ^ g.toAdd.val * a) *
        Multiplicative.ofAdd (2 ^ g.toAdd.val * a - a) = 1 by simp }
  iso_mul g h := by
    change Multiplicative.ofAdd (a - 2 ^ (g * h).toAdd.val * a) * 1 =
      Multiplicative.ofAdd (a - 2 ^ g.toAdd.val * a) *
        doublingHom g (Multiplicative.ofAdd (a - 2 ^ h.toAdd.val * a))
    revert a g h; decide

/-- Under a non-trivial action the morphism condition `f ∘ u_g = v_g ∘ T_g(f)` pins down the
morphism: from the coboundary of `a` to that of `b` there is exactly `b - a`. -/
theorem hom_coboundary_iff (a b : ZMod 7) (f : Multiplicative (ZMod 7)) :
    (∃ φ : EquivariantObject.Hom (coboundary a) (coboundary b), φ.hom = f) ↔ f = Multiplicative.ofAdd (b - a) := by
  have key : ∀ a b : ZMod 7, ∀ f : Multiplicative (ZMod 7),
      (∀ g : Multiplicative (ZMod 3), Multiplicative.ofAdd (b - 2 ^ g.toAdd.val * b) *
        doublingHom g f = f * Multiplicative.ofAdd (a - 2 ^ g.toAdd.val * a)) ↔
      f = Multiplicative.ofAdd (b - a) := by decide
  constructor
  · rintro ⟨φ, rfl⟩
    exact (key a b _).1 φ.comm
  · intro hf
    exact ⟨⟨f, (key a b f).2 hf⟩, rfl⟩

end Doubling

section Swap

/-- For the action of a group on the codiscrete category of `Bool` in which every element
exchanges the two objects, the object `true` with the unique isomorphisms from `false`. -/
def codiscreteTrue (G : Type w) [Group G] : (codiscreteNot G).Equivariantization where
  obj := Codiscrete.mk true
  iso _ := Codiscrete.iso _ _
  iso_mul _ _ := Subsingleton.elim _ _

/-- Every element of the group, the unit element included, moves the object `true`. -/
theorem codiscreteNot_act_obj_true (G : Type w) [Group G] (g : G) :
    ((codiscreteNot G).act g).obj (Codiscrete.mk true) = Codiscrete.mk false :=
  rfl

/-- The forgetful functor sends this equivariant object to the object `true` itself, not to
its image under the action of an element of the group. -/
theorem forget_obj_codiscreteTrue (G : Type w) [Group G] :
    (Equivariantization.forget (codiscreteNot G)).obj (codiscreteTrue G) = Codiscrete.mk true :=
  rfl

end Swap

section Translation

/-- The action of a non-trivial group on its own discrete category by left translations has
no equivariant object. -/
theorem isEmpty_equivariantization_translation (G : Type w) [Group G] [Nontrivial G] :
    IsEmpty (CategoryGroupAction.ofMulAction G G).toCategoryAction.Equivariantization := by
  refine ⟨fun E => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h : g * E.obj.as = E.obj.as := Discrete.eq_of_hom (E.iso g).hom
  exact hg (mul_eq_right.mp h)

/-- The forgetful functor is not essentially surjective in general: for the translations of a
non-trivial group on its own discrete category no object is in its essential image. -/
theorem not_essSurj_forget_translation (G : Type w) [Group G] [Nontrivial G] :
    ¬ (Equivariantization.forget (CategoryGroupAction.ofMulAction G G).toCategoryAction).EssSurj :=
  fun _ => (isEmpty_equivariantization_translation G).false
    ((Equivariantization.forget (CategoryGroupAction.ofMulAction G G).toCategoryAction).objPreimage
      (Discrete.mk (1 : G)))

end Translation

end CategoryTheory.CategoryAction.EquivariantizationSanity
