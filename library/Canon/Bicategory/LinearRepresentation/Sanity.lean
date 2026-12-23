import Canon.Bicategory.LinearRepresentation
import Canon.Bicategory.ShiftedIdempotentCompletion
import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable
import Canon.KacMoody.ShiftedLinear
import Canon.Lemmas.Bicategory.ConstToCat
import Canon.Lemmas.Bicategory.HomFrom
import Canon.Lemmas.Bicategory.HomFromEquivalence
import Canon.Lemmas.Bicategory.ScalarAction
import Canon.Lemmas.Bicategory.ShiftBicatLinear
import Canon.Lemmas.Bicategory.SquashAction
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Tests for linear representations of linear bicategories

* A `k`-linear representation gives `k`-linear functors from the categories of 1-morphisms to
  the categories of functors; each functor `Φ f` is `k`-linear, horizontal composition with it
  is `k`-linear, and `r • 𝟙` acts as `r` times the identity.
* The functor of an identity 1-morphism takes each object to an isomorphic one, and the functor
  of a composite to the composite. An object `M` of `Φ a` gives the linear functors `f ↦ Φ f M`,
  the components of a morphism of 2-functors out of `Hom(a, -)`; this gives the Yoneda
  equivalence. A direct sum of 1-morphisms takes every object to the direct sum of its images.
* For every `k`-linear bicategory the representable 2-functor `Hom(a, -)` is a representation.
  This includes the 2-category of Khovanov and Lauda with shifted 1-morphisms and degree-zero
  2-morphisms, and with their formal finite direct sums. For the bicategory of the integers in
  which `m` and `n` compose to `m + n + 1` it is equal to no strict 2-functor.
* A `k`-linear 2-functor to the bicategory of `k`-linear categories is a representation with
  the same categories, functors and transformations.
* The scalar action of a commutative ring `R` on its modules is an `R`-linear representation;
  the constant 2-functor at a category with two different parallel morphisms is none, and
  neither is an action that is linear on 2-morphisms and sends a 1-morphism to a functor that
  commutes with the scalars without being additive.
-/

namespace CategoryTheory.Bicategory.LinearRepresentationSanity

universe w v u v' u' uk

open CategoryTheory Limits

variable {k : Type uk} [CommRing k] {A : Type u} [Bicategory.{w, v} A]
  [∀ a b : A, Preadditive (a ⟶ b)] [∀ a b : A, Linear k (a ⟶ b)] [BicategoryLinear k A]

/-- In a `k`-linear representation the map from the 2-morphisms `f ⟶ g` to the natural
transformations from `Φ f` to `Φ g` is a linear map. -/
theorem exists_linearMap (Φ : LinearRepresentation.{w, v, u, v', u'} k A) {a b : A}
    (f g : a ⟶ b) :
    ∃ L : (f ⟶ g) →ₗ[k] ((Φ.map f).toFunctor ⟶ (Φ.map g).toFunctor),
      ∀ x, L x = (Φ.map₂ x).toNatTrans :=
  ⟨{ toFun := fun x => (Φ.map₂ x).toNatTrans
     map_add' := Φ.map₂_add
     map_smul' := Φ.map₂_smul }, fun _ => rfl⟩

/-- A `k`-linear representation takes the 2-morphism `0` to the transformation `0`. -/
theorem map₂_zero (Φ : LinearRepresentation.{w, v, u, v', u'} k A) {a b : A} (f g : a ⟶ b) :
    (Φ.map₂ (0 : f ⟶ g)).toNatTrans = 0 := by
  obtain ⟨L, hL⟩ := exists_linearMap Φ f g
  rw [← hL, map_zero]

/-- In a `k`-linear representation a multiple of the identity of a 1-morphism `f` acts as that
multiple of the identity of `Φ f`. -/
theorem map₂_smul_id (Φ : LinearRepresentation.{w, v, u, v', u'} k A) {a b : A} (f : a ⟶ b)
    (r : k) : (Φ.map₂ (r • 𝟙 f)).toNatTrans = r • 𝟙 (Φ.map f).toFunctor := by
  rw [Φ.map₂_smul, Φ.map₂_id]
  rfl

/-- In a `k`-linear representation the functor `Φ f` of a 1-morphism takes zero morphisms to
zero morphisms. -/
theorem toFunctor_map_zero (Φ : LinearRepresentation.{w, v, u, v', u'} k A) {a b : A}
    (f : a ⟶ b) (M M' : Φ.obj a) : (Φ.map f).toFunctor.map (0 : M ⟶ M') = 0 :=
  Functor.map_zero _ _ _

/-- In a `k`-linear representation the functor `Φ f` takes the multiple `r • s` of a morphism
to `r` times the image of `s`. -/
theorem toFunctor_map_smul (Φ : LinearRepresentation.{w, v, u, v', u'} k A) {a b : A}
    (f : a ⟶ b) {M M' : Φ.obj a} (r : k) (s : M ⟶ M') :
    (Φ.map f).toFunctor.map (r • s) = r • (Φ.map f).toFunctor.map s :=
  Functor.map_smul _ _ _

/-- Horizontal composition with the functor `Φ g` of a `k`-linear representation is `k`-linear
in the transformation. -/
theorem whiskerRight_smul (Φ : LinearRepresentation.{w, v, u, v', u'} k A) {b c : A}
    (g : b ⟶ c) {D : Type*} [Category D] {F G : D ⥤ Φ.obj b} (r : k) (α : F ⟶ G) :
    Functor.whiskerRight (r • α) (Φ.map g).toFunctor =
      r • Functor.whiskerRight α (Φ.map g).toFunctor := by
  ext M
  simp

/-- The functor of the identity 1-morphism of `a` takes every object of `Φ a` to an isomorphic
one. -/
theorem nonempty_map_id_obj_iso (Φ : LinearRepresentation.{w, v, u, v', u'} k A) (a : A)
    (M : Φ.obj a) : Nonempty ((Φ.map (𝟙 a)).toFunctor.obj M ≅ M) :=
  ⟨(Cat.Hom.toNatIso (Φ.mapId a)).app M⟩

/-- The functor of a composite `f ≫ g` takes every object `M` to an object isomorphic to the
image under `Φ g` of the image of `M` under `Φ f`. -/
theorem nonempty_map_comp_obj_iso (Φ : LinearRepresentation.{w, v, u, v', u'} k A)
    {a b c : A} (f : a ⟶ b) (g : b ⟶ c) (M : Φ.obj a) :
    Nonempty ((Φ.map (f ≫ g)).toFunctor.obj M ≅
      (Φ.map g).toFunctor.obj ((Φ.map f).toFunctor.obj M)) :=
  ⟨(Cat.Hom.toNatIso (Φ.mapComp f g)).app M⟩

/-- For an object `M` of `Φ a`, the functor `f ↦ Φ f M` on the category of 1-morphisms from
`a` to `b` is additive. -/
theorem homFromEval_additive (Φ : LinearRepresentation.{w, v, u, v', u'} k A) {a : A}
    (M : Φ.obj a) (b : A) : (homFromEval Φ.toPseudofunctor M b).Additive :=
  ⟨fun {_ _ x y} => congrArg (fun α => α.app M) (Φ.map₂_add x y)⟩

/-- For an object `M` of `Φ a`, the functor `f ↦ Φ f M` takes a multiple of a 2-morphism to the
multiple of its image. -/
theorem homFromEval_map_smul (Φ : LinearRepresentation.{w, v, u, v', u'} k A) {a : A}
    (M : Φ.obj a) {b : A} {f g : a ⟶ b} (r : k) (x : f ⟶ g) :
    (homFromEval Φ.toPseudofunctor M b).map (r • x) =
      r • (homFromEval Φ.toPseudofunctor M b).map x :=
  congrArg (fun α => α.app M) (Φ.map₂_smul r x)

/-- A direct sum `s` of two 1-morphisms `f` and `g` takes every object `M` to the direct sum
of the images of `M` under `Φ f` and `Φ g`, with the images of the inclusions and projections. -/
theorem map₂_biproduct (Φ : LinearRepresentation.{w, v, u, v', u'} k A) {a b : A}
    {f g : a ⟶ b} (s : BinaryBicone f g) (hs : s.IsBilimit) (M : Φ.obj a) :
    (Φ.map₂ s.inl).toNatTrans.app M ≫ (Φ.map₂ s.fst).toNatTrans.app M = 𝟙 _ ∧
      (Φ.map₂ s.inl).toNatTrans.app M ≫ (Φ.map₂ s.snd).toNatTrans.app M = 0 ∧
      (Φ.map₂ s.inr).toNatTrans.app M ≫ (Φ.map₂ s.snd).toNatTrans.app M = 𝟙 _ ∧
      (Φ.map₂ s.inr).toNatTrans.app M ≫ (Φ.map₂ s.fst).toNatTrans.app M = 0 ∧
      (Φ.map₂ s.fst).toNatTrans.app M ≫ (Φ.map₂ s.inl).toNatTrans.app M +
        (Φ.map₂ s.snd).toNatTrans.app M ≫ (Φ.map₂ s.inr).toNatTrans.app M = 𝟙 _ := by
  have := homFromEval_additive Φ M b
  let E := homFromEval Φ.toPseudofunctor M b
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((E.map_comp _ _).symm.trans (congrArg E.map s.inl_fst)).trans (E.map_id _)
  · exact ((E.map_comp _ _).symm.trans (congrArg E.map s.inl_snd)).trans (E.map_zero _ _)
  · exact ((E.map_comp _ _).symm.trans (congrArg E.map s.inr_snd)).trans (E.map_id _)
  · exact ((E.map_comp _ _).symm.trans (congrArg E.map s.inr_fst)).trans (E.map_zero _ _)
  · exact (((congrArg₂ (· + ·) (E.map_comp s.fst s.inl) (E.map_comp s.snd s.inr)).symm.trans
      E.map_add.symm).trans (congrArg E.map (IsBilimit.binary_total hs))).trans (E.map_id _)

/-- An object `M` of `Φ a` gives a morphism of 2-functors from the representable 2-functor
`Hom(a, -)` to `Φ` with components `f ↦ Φ f M`, whose value at the identity 1-morphism is
isomorphic to `M`. -/
theorem exists_strongTrans_app_eq (Φ : LinearRepresentation.{w, v, u, w, v} k A) {a : A}
    (M : Φ.obj a) :
    ∃ σ : Pseudofunctor.StrongTrans (homFrom a) Φ.toPseudofunctor,
      (∀ b : A, σ.app b = (homFromEval Φ.toPseudofunctor M b).toCatHom) ∧
      Nonempty ((σ.app a).toFunctor.obj (𝟙 a : a ⟶ a) ≅ M) :=
  ⟨homFromTrans Φ.toPseudofunctor M, fun _ => rfl, nonempty_map_id_obj_iso Φ a M⟩

open scoped Pseudofunctor.StrongTrans in
/-- The Yoneda equivalence: the category `Φ a` is equivalent to that of the morphisms of
2-functors from `Hom(a, -)` to `Φ` and their modifications. -/
theorem exists_equivalence_strongTrans (Φ : LinearRepresentation.{w, v, u, w, v} k A) (a : A) :
    ∃ e : Φ.obj a ≌ (homFrom a ⟶ Φ.toPseudofunctor),
      ∀ M : Φ.obj a, e.functor.obj M = homFromTrans Φ.toPseudofunctor M :=
  ⟨homFromEquivalence Φ.toPseudofunctor a, fun _ => rfl⟩

/-- The representable 2-functor `Hom(a, -)` of an object of a `k`-linear bicategory is the
2-functor of a `k`-linear representation. -/
theorem exists_toPseudofunctor_eq_homFrom (k : Type uk) [CommRing k] {A : Type u}
    [Bicategory.{w, v} A] [hP : ∀ a b : A, Preadditive (a ⟶ b)]
    [hL : ∀ a b : A, Linear k (a ⟶ b)] [BicategoryLinear k A] (a : A) :
    ∃ Φ : LinearRepresentation.{w, v, u, w, v} k A, Φ.toPseudofunctor = homFrom a :=
  letI P : ∀ b : A, Preadditive ((homFrom a).obj b) := fun b => hP a b
  letI L : ∀ b : A, Linear k ((homFrom a).obj b) := fun b => hL a b
  ⟨{ homFrom a with
      preadditive := P
      linear := L
      map_additive := fun f =>
        ⟨fun {_ _} {η θ} => BicategoryLinear.add_whiskerRight (k := k) η θ f⟩
      map_linear := fun f => ⟨fun η r => BicategoryLinear.smul_whiskerRight r η f⟩
      map₂_add := fun x y =>
        NatTrans.ext (funext fun g => BicategoryLinear.whiskerLeft_add (k := k) g x y)
      map₂_smul := fun r x =>
        NatTrans.ext (funext fun g => BicategoryLinear.whiskerLeft_smul g r x) }, rfl⟩

/-- A 2-functor `F` to the bicategory of `k`-linear categories and `k`-linear functors that is
additive and homogeneous on 2-morphisms is a `k`-linear representation with the same
categories and the same functors. -/
theorem exists_obj_eq_of_pseudofunctor_linearCat
    (F : Pseudofunctor A (LinearCat.{uk, v', u'} k))
    (hadd : ∀ {a b : A} {f g : a ⟶ b} (x y : f ⟶ g) (M : (F.obj a).carrier),
      NatTrans.app (F.map₂ (x + y)) M =
        NatTrans.app (F.map₂ x) M + NatTrans.app (F.map₂ y) M)
    (hsmul : ∀ {a b : A} {f g : a ⟶ b} (r : k) (x : f ⟶ g) (M : (F.obj a).carrier),
      NatTrans.app (F.map₂ (r • x)) M = r • NatTrans.app (F.map₂ x) M) :
    ∃ Φ : LinearRepresentation.{w, v, u, v', u'} k A,
      ∀ a : A, Φ.obj a = Cat.of (F.obj a).carrier := by
  refine ⟨
    { obj := fun a => Cat.of (F.obj a).carrier
      map := fun f => (F.map f).functor.toCatHom
      map₂ := fun x => NatTrans.toCatHom₂ (F.map₂ x)
      map₂_id := fun f => congrArg NatTrans.toCatHom₂ (F.map₂_id f)
      map₂_comp := fun x y => congrArg NatTrans.toCatHom₂ (F.map₂_comp x y)
      mapId := fun a => Cat.Hom.isoMk
        { hom := (F.mapId a).hom, inv := (F.mapId a).inv,
          hom_inv_id := (F.mapId a).hom_inv_id, inv_hom_id := (F.mapId a).inv_hom_id }
      mapComp := fun f g => Cat.Hom.isoMk
        { hom := (F.mapComp f g).hom, inv := (F.mapComp f g).inv,
          hom_inv_id := (F.mapComp f g).hom_inv_id, inv_hom_id := (F.mapComp f g).inv_hom_id }
      map₂_whisker_left := fun f _ _ η =>
        congrArg NatTrans.toCatHom₂ (F.map₂_whisker_left f η)
      map₂_whisker_right := fun η h =>
        congrArg NatTrans.toCatHom₂ (F.map₂_whisker_right η h)
      map₂_associator := fun f g h => congrArg NatTrans.toCatHom₂ (F.map₂_associator f g h)
      map₂_left_unitor := fun f => congrArg NatTrans.toCatHom₂ (F.map₂_left_unitor f)
      map₂_right_unitor := fun f => congrArg NatTrans.toCatHom₂ (F.map₂_right_unitor f)
      preadditive := fun a => inferInstanceAs (Preadditive (F.obj a).carrier)
      linear := fun a => inferInstanceAs (Linear k (F.obj a).carrier)
      map_additive := fun f => inferInstanceAs ((F.map f).functor.Additive)
      map_linear := fun f => inferInstanceAs ((F.map f).functor.Linear k)
      map₂_add := fun x y => NatTrans.ext (funext fun M => hadd x y M)
      map₂_smul := fun r x => NatTrans.ext (funext fun M => hsmul r x M) },
    fun a => rfl⟩

/-- The scalar action of the one-object bicategory of a commutative ring `R` on the category of
`R`-modules, in which the 2-morphism `r` acts as the multiplication by `r`, is the 2-functor of
an `R`-linear representation. -/
theorem exists_toPseudofunctor_eq_scalarAction (R : Type u) [CommRing R] :
    ∃ Φ : LinearRepresentation R (RingBicat R),
      Φ.toPseudofunctor = (RingBicat.scalarAction R).toPseudofunctor :=
  ⟨{ (RingBicat.scalarAction R).toPseudofunctor with
      preadditive := fun _ => inferInstanceAs (Preadditive (ModuleCat.{u} R))
      linear := fun _ => inferInstanceAs (Linear R (ModuleCat.{u} R))
      map_additive := fun _ => inferInstanceAs (Functor.Additive (𝟭 (ModuleCat.{u} R)))
      map_linear := fun _ => inferInstanceAs (Functor.Linear R (𝟭 (ModuleCat.{u} R)))
      map₂_add := fun x y => RingBicat.twistedScalarAction_map₂_add _ x y
      map₂_smul := fun r x => RingBicat.scalarNatTrans_smul r (x : R) }, rfl⟩

/-- In an `R`-linear representation of the one-object bicategory of `R`, the scalar `r`, as a
2-morphism of the 1-morphism, acts as `r` times the identity transformation. -/
theorem map₂_cell {R : Type u} [CommRing R]
    (Φ : LinearRepresentation.{u, 0, 0, v', u'} R (RingBicat R)) (r : R) :
    (Φ.map₂ (RingBicat.cell r)).toNatTrans = r • 𝟙 (Φ.map (RingBicat.one R)).toFunctor := by
  have h1 := Φ.map₂_smul r (𝟙 (RingBicat.one R))
  rw [Φ.map₂_id] at h1
  rw [show RingBicat.cell r = r • 𝟙 (RingBicat.one R) from (mul_one r).symm, h1]
  rfl

/-- The constant 2-functor at a category `X` is the 2-functor of a linear representation only
when any two parallel morphisms of `X` are equal. -/
theorem eq_of_toPseudofunctor_eq_constToCat [Nonempty A] (X : Cat.{v', u'})
    (Φ : LinearRepresentation.{w, v, u, v', u'} k A)
    (h : Φ.toPseudofunctor = (constToCat A X).toPseudofunctor) {M M' : X} (s t : M ⟶ M') :
    s = t := by
  revert h
  obtain @⟨Ψ, P, -, -, -, hadd, -⟩ := Φ
  rintro (rfl : Ψ = (constToCat A X).toPseudofunctor)
  obtain ⟨a⟩ := ‹Nonempty A›
  let _ : Preadditive X := P a
  have h1 : 𝟙 M = 𝟙 M + 𝟙 M := congrArg (fun α => α.app M) (hadd (0 : 𝟙 a ⟶ 𝟙 _) 0)
  have h2 : 𝟙 M = 0 := add_eq_left.1 h1.symm
  rw [← Category.id_comp s, ← Category.id_comp t, h2, Limits.zero_comp, Limits.zero_comp]

/-- The constant 2-functor at the category of abelian groups is not the 2-functor of a linear
representation. -/
theorem not_exists_toPseudofunctor_eq_constToCat [Nonempty A] :
    ¬ ∃ Φ : LinearRepresentation k A,
      Φ.toPseudofunctor = (constToCat A (Cat.of (ModuleCat.{0} ℤ))).toPseudofunctor := by
  rintro ⟨Φ, h⟩
  have h1 := eq_of_toPseudofunctor_eq_constToCat (Cat.of (ModuleCat.{0} ℤ)) Φ h
    (ModuleCat.ofHom (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) (ModuleCat.ofHom (0 : ℤ →ₗ[ℤ] ℤ))
  have h2 : (1 : ℤ) = 0 := congrArg (fun α => α.hom (1 : ℤ)) h1
  exact one_ne_zero h2

section Additive

attribute [local instance] ArrowBicat.scalarLinear

/-- The 2-functor from the arrow bicategory of `ZMod 2` that sends the arrow to the functor
`(x, y) ↦ (x, x * y)` of the one-object category of `ZMod 2 × ZMod 2` is linear on 2-morphisms,
but it is the 2-functor of no linear representation, since that functor is not additive. -/
theorem not_exists_toPseudofunctor_eq_squashAction :
    letI := ArrowBicat.bicategoryLinear_scalarLinear (ZMod 2)
    ¬ ∃ Φ : LinearRepresentation.{0, 0, 0, 0, 0} (ZMod 2) (ArrowBicat (ZMod 2)),
      Φ.toPseudofunctor = ArrowBicat.squashAction.toPseudofunctor := by
  rintro ⟨Φ, h⟩
  revert h
  obtain @⟨Ψ, P, -, hA, -, -, -⟩ := Φ
  rintro (rfl : Ψ = ArrowBicat.squashAction.toPseudofunctor)
  let a := ArrowBicat.src (ZMod 2)
  let b := ArrowBicat.tgt (ZMod 2)
  exact ArrowBicat.squash_not_additive
    ((P a).homGroup (SingleObj.star ArrowBicat.Pair) (SingleObj.star ArrowBicat.Pair))
    ((P b).homGroup (SingleObj.star ArrowBicat.Pair) (SingleObj.star ArrowBicat.Pair))
    fun x y => (hA (ArrowBicat.arrow (ZMod 2))).map_add (f := x) (g := y)

end Additive

section NotStrict

/-- Whiskering in the bicategory of shifted copies of a ring does nothing, so it is linear. -/
instance : BicategoryLinear ℤ (ShiftBicat ℤ 1) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The representable 2-functor of the bicategory of the integers in which `m` and `n` compose
to `m + n + 1` is a linear representation and is no strict 2-functor: the identity 1-morphism
`0` acts as the functor `m ↦ m + 1`. -/
theorem exists_forall_strictPseudofunctor_ne :
    ∃ Φ : LinearRepresentation.{0, 0, 0, 0, 0} ℤ (ShiftBicat ℤ 1),
      Φ.toPseudofunctor = homFrom (ShiftBicat.star ℤ 1) ∧
      ∀ Ψ : StrictPseudofunctor (ShiftBicat ℤ 1) Cat.{0, 0},
        Ψ.toPseudofunctor ≠ Φ.toPseudofunctor := by
  obtain ⟨Φ, hΦ⟩ := exists_toPseudofunctor_eq_homFrom ℤ (ShiftBicat.star ℤ 1)
  refine ⟨Φ, hΦ, fun Ψ hΨ => ?_⟩
  rw [hΦ] at hΨ
  have h1 : ∀ F : Pseudofunctor (ShiftBicat ℤ 1) Cat.{0, 0}, Ψ.toPseudofunctor = F →
      F.map (𝟙 (ShiftBicat.star ℤ 1)) = 𝟙 (F.obj _) := by
    rintro F rfl
    exact Ψ.map_id _
  have h2 := congrArg (fun G => G.toFunctor.obj (𝟙 (ShiftBicat.star ℤ 1))) (h1 _ hΨ)
  have h3 : ((𝟙 (ShiftBicat.star ℤ 1) ≫ 𝟙 _ :
      ShiftBicat.star ℤ 1 ⟶ ShiftBicat.star ℤ 1)).n = (0 : ℤ) :=
    congrArg (fun g : ShiftBicat.star ℤ 1 ⟶ ShiftBicat.star ℤ 1 => g.n) h2
  exact absurd h3 (by decide)

end NotStrict

section KhovanovLauda

open KacMoody

variable {I : Type u} {X : Type w} [AddCommGroup X] {k : Type v} [CommRing k]
  (α : I → X) (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The shifted 1-morphisms of the 2-category of Khovanov and Lauda, with the 2-morphisms of
degree zero, have representable linear representations. -/
theorem exists_toPseudofunctor_eq_homFrom_kacMoody :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ a : Shifted (U k α h Q c),
      ∃ Φ : LinearRepresentation k (Shifted (U k α h Q c)), Φ.toPseudofunctor = homFrom a := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  intro a
  exact exists_toPseudofunctor_eq_homFrom k a

/-- The 2-category of Khovanov and Lauda with the formal finite direct sums of shifted
1-morphisms and the matrices of degree-zero 2-morphisms is `k`-linear and has representable
linear representations, in which a formal direct sum acts as the direct sum of its summands. -/
theorem exists_toPseudofunctor_eq_homFrom_kacMoody_formalSums :
    letI := U.grading k α h Q c C hα hQ0 hQ
    letI _L : ∀ a b : FormalSums (Shifted (U k α h Q c)), Linear k (a ⟶ b) :=
      Shifted.formalSumsHomLinear k (U k α h Q c) fun r _ hx => U.smul_mem_deg r hx
    ∃ _ : BicategoryLinear k (FormalSums (Shifted (U k α h Q c))),
      ∀ a : FormalSums (Shifted (U k α h Q c)),
        ∃ Φ : LinearRepresentation k (FormalSums (Shifted (U k α h Q c))),
          Φ.toPseudofunctor = homFrom a := by
  let := U.grading k α h Q c C hα hQ0 hQ
  let _L : ∀ a b : FormalSums (Shifted (U k α h Q c)), Linear k (a ⟶ b) :=
    Shifted.formalSumsHomLinear k (U k α h Q c) fun r _ hx => U.smul_mem_deg r hx
  have hB : BicategoryLinear k (FormalSums (Shifted (U k α h Q c))) := by
    refine ⟨LocallyPreadditive.whiskerLeft_add, ?_, LocallyPreadditive.add_whiskerRight, ?_⟩
    · intro a b d F G G' r ψ
      refine Mat_.hom_ext _ _ fun p q => ?_
      change hcomp₂B ((𝟙 F : Mat_.Hom F F) p.1 q.1) (r • ψ p.2 q.2) =
        r • hcomp₂B ((𝟙 F : Mat_.Hom F F) p.1 q.1) (ψ p.2 q.2)
      simp only [hcomp₂B, BicategoryLinear.whiskerLeft_smul, Linear.comp_smul]
    · intro a b d F F' r φ G
      refine Mat_.hom_ext _ _ fun p q => ?_
      change hcomp₂B (r • φ p.1 q.1) ((𝟙 G : Mat_.Hom G G) p.2 q.2) =
        r • hcomp₂B (φ p.1 q.1) ((𝟙 G : Mat_.Hom G G) p.2 q.2)
      simp only [hcomp₂B, BicategoryLinear.smul_whiskerRight, Linear.smul_comp]
  exact ⟨hB, fun a => exists_toPseudofunctor_eq_homFrom k a⟩

end KhovanovLauda

end CategoryTheory.Bicategory.LinearRepresentationSanity
