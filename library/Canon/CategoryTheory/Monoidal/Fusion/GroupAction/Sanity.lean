/-
Tests for the monoidal category of tensor autoequivalences of a linear monoidal category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.GroupAction
import Canon.Lemmas.TensorCat.Functor
import Canon.Models.InversionActionRepZ3
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Tests: the monoidal category of tensor autoequivalences

For a `k`-linear monoidal category `C` the type `TensorAutoequivalence k C` carries a category
structure, with `TensorAutoequivalence.Hom` as morphisms, and a monoidal structure.

* Objects: exactly the tensor functors `C ⥤ C` (linear, faithful, exact monoidal functors)
  that are equivalences (`isTensorFunctor`, `ofTensorFunctor`).
* Morphisms: the natural isomorphisms that are monoidal (`homEquiv`); every morphism is
  invertible, and `TensorAutoequivalence.isoMk` is a bijection from the monoidal natural
  isomorphisms to the isomorphisms, compatible with identities, composites and inverses
  (`isIso_hom`, `isoEquiv`, `iso_eq_isoMk`, `isoMk_id_iso`, `isoMk_comp_iso`,
  `nonempty_iso_iff`).
* Tensor product: composition of functors with the composite monoidal structure, unit the
  identity functor, associator and unitors with identity components
  (`tensorObj_toFunctor`, `tensorObj_μ`, `associator_hom_app`, …).
* Every object has an inverse up to isomorphism (`exists_inverse`).
* Vector spaces: the unit object of `TensorAutoequivalence k (ModuleCat k)` has no
  endomorphism but the identity, and multiplication by `2` on every rational vector space is
  not one (`hom_unit_eq_id`, `iso_unit_eq_isoMk_rat`,
  `not_exists_hom_unit_app_eq_two_smul_rat`).
* Representations of `ℤ/3` over `𝔽₇`: restriction along the inversion of `ℤ/3` is an object
  that is not isomorphic to the unit and whose tensor square is
  (`invRes_not_iso_unit`, `invTensorIso`, `invRes_tensor_invRes`).
* Representations of `ℤ/2` over `ℚ`: restriction along the trivial endomorphism of `ℤ/2` is a
  tensor functor that is the functor of no object (`not_exists_toFunctor_eq_res_one_rat`).
-/

namespace CategoryTheory.MonoidalCategory.TensorAutoequivalence.Sanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-! ### Objects -/

/-- The functor of a tensor autoequivalence is a tensor functor: linear, faithful and exact,
with its monoidal structure. -/
theorem isTensorFunctor (T : TensorAutoequivalence k C) :
    TensorCat.IsTensorFunctor k T.toFunctor :=
  TensorCat.IsTensorFunctor.of_isEquivalence T.toFunctor

/-- The functor of a tensor autoequivalence sends the unit object to an object isomorphic to
the unit object. -/
theorem nonempty_obj_unit_iso (T : TensorAutoequivalence k C) :
    Nonempty (T.toFunctor.obj (𝟙_ C) ≅ 𝟙_ C) :=
  ⟨(Functor.Monoidal.εIso T.toFunctor).symm⟩

/-- A tensor functor from `C` to itself that is an equivalence, as a tensor autoequivalence. -/
def ofTensorFunctor (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence]
    (h : TensorCat.IsTensorFunctor k F) : TensorAutoequivalence k C where
  toFunctor := F
  additive := h.additive
  linear := h.linear

/-- The tensor autoequivalence made from a tensor functor has that functor. -/
theorem ofTensorFunctor_toFunctor (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence]
    (h : TensorCat.IsTensorFunctor k F) : (ofTensorFunctor F h).toFunctor = F := rfl

/-- The tensor autoequivalence made from a tensor functor has its monoidal structure. -/
theorem ofTensorFunctor_monoidal (F : C ⥤ C) [inst : F.Monoidal] [F.IsEquivalence]
    (h : TensorCat.IsTensorFunctor k F) : (ofTensorFunctor F h).monoidal = inst := rfl

/-! ### Morphisms -/

/-- The morphisms between two tensor autoequivalences are the natural isomorphisms between
their functors that are monoidal. -/
def homEquiv (F G : TensorAutoequivalence k C) :
    (F ⟶ G) ≃ {e : F.toFunctor ≅ G.toFunctor // NatTrans.IsMonoidal e.hom} where
  toFun α := ⟨α.iso, α.isMonoidal⟩
  invFun e := ⟨e.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identity morphism is the identity natural isomorphism. -/
theorem id_iso (F : TensorAutoequivalence k C) : (𝟙 F : F ⟶ F).iso = Iso.refl F.toFunctor := rfl

/-- Morphisms compose as natural isomorphisms. -/
theorem comp_iso {F G H : TensorAutoequivalence k C} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).iso = α.iso ≪≫ β.iso := rfl

/-- The isomorphism made by `isoMk` from a monoidal natural isomorphism `e` is `e`. -/
theorem isoMk_hom_iso {F G : TensorAutoequivalence k C} (e : F.toFunctor ≅ G.toFunctor)
    [NatTrans.IsMonoidal e.hom] : (isoMk e).hom.iso = e := rfl

/-- The inverse of the isomorphism made by `isoMk` from `e` is the inverse of `e`. -/
theorem isoMk_inv_iso {F G : TensorAutoequivalence k C} (e : F.toFunctor ≅ G.toFunctor)
    [NatTrans.IsMonoidal e.hom] : (isoMk e).inv.iso = e.symm := rfl

/-- Every isomorphism of tensor autoequivalences is made by `isoMk` from its natural
isomorphism. -/
theorem iso_eq_isoMk {F G : TensorAutoequivalence k C} (φ : F ≅ G) :
    φ = isoMk φ.hom.iso := Iso.ext rfl

/-- Every morphism of tensor autoequivalences is the morphism of the isomorphism made by
`isoMk` from its natural isomorphism. -/
theorem hom_eq_isoMk_hom {F G : TensorAutoequivalence k C} (α : F ⟶ G) :
    α = (isoMk α.iso).hom := rfl

/-- Every morphism of tensor autoequivalences is an isomorphism. -/
theorem isIso_hom {F G : TensorAutoequivalence k C} (α : F ⟶ G) : IsIso α :=
  (isoMk α.iso).isIso_hom

/-- Two tensor autoequivalences are isomorphic exactly when some natural isomorphism between
their functors is monoidal. -/
theorem nonempty_iso_iff (F G : TensorAutoequivalence k C) :
    Nonempty (F ≅ G) ↔ ∃ e : F.toFunctor ≅ G.toFunctor, NatTrans.IsMonoidal e.hom :=
  ⟨fun ⟨φ⟩ => ⟨φ.hom.iso, φ.hom.isMonoidal⟩, fun ⟨e, he⟩ => ⟨@isoMk _ _ _ _ _ _ _ _ _ e he⟩⟩

/-- The isomorphisms between two tensor autoequivalences are the natural isomorphisms between
their functors that are monoidal: `isoMk` is inverse to taking the natural isomorphism of an
isomorphism. -/
def isoEquiv (F G : TensorAutoequivalence k C) :
    (F ≅ G) ≃ {e : F.toFunctor ≅ G.toFunctor // NatTrans.IsMonoidal e.hom} where
  toFun φ := ⟨φ.hom.iso, φ.hom.isMonoidal⟩
  invFun e := @isoMk _ _ _ _ _ _ _ _ _ e.1 e.2
  left_inv _ := Iso.ext rfl
  right_inv _ := rfl

/-- Two monoidal natural isomorphisms from which `isoMk` makes the same isomorphism are
equal. -/
theorem isoMk_injective {F G : TensorAutoequivalence k C} {e e' : F.toFunctor ≅ G.toFunctor}
    [NatTrans.IsMonoidal e.hom] [NatTrans.IsMonoidal e'.hom] (h : isoMk e = isoMk e') : e = e' :=
  congrArg (fun φ : F ≅ G => φ.hom.iso) h

/-- From the identity natural isomorphism `isoMk` makes the identity isomorphism. -/
theorem isoMk_id_iso (F : TensorAutoequivalence k C) :
    isoMk (𝟙 F : F ⟶ F).iso = Iso.refl F :=
  Iso.ext rfl

/-- From a composite of natural isomorphisms `isoMk` makes the composite isomorphism. -/
theorem isoMk_comp_iso {F G H : TensorAutoequivalence k C} (α : F ⟶ G) (β : G ⟶ H) :
    isoMk (α ≫ β).iso = isoMk α.iso ≪≫ isoMk β.iso :=
  Iso.ext rfl

/-- The inverse of the isomorphism that `isoMk` makes from `e` has the natural isomorphism
inverse to `e`. -/
theorem isoMk_symm_hom_iso {F G : TensorAutoequivalence k C} (e : F.toFunctor ≅ G.toFunctor)
    [NatTrans.IsMonoidal e.hom] : (isoMk e).symm.hom.iso = e.symm := rfl

/-! ### Tensor product -/

/-- The unit object is the identity functor. -/
theorem tensorUnit_toFunctor : (𝟙_ (TensorAutoequivalence k C)).toFunctor = 𝟭 C := rfl

/-- The tensor product `F ⊗ G` is the composite `F ∘ G`: first `G`, then `F`. -/
theorem tensorObj_toFunctor (F G : TensorAutoequivalence k C) :
    (F ⊗ G).toFunctor = G.toFunctor ⋙ F.toFunctor := rfl

/-- The tensor structure of `F ⊗ G` is that of `F` at the values of `G`, followed by `F`
applied to that of `G`. -/
theorem tensorObj_μ (F G : TensorAutoequivalence k C) (X Y : C) :
    Functor.LaxMonoidal.μ (F ⊗ G).toFunctor X Y =
      Functor.LaxMonoidal.μ F.toFunctor (G.toFunctor.obj X) (G.toFunctor.obj Y) ≫
        F.toFunctor.map (Functor.LaxMonoidal.μ G.toFunctor X Y) := rfl

/-- The unit structure of `F ⊗ G` is that of `F`, followed by `F` applied to that of `G`. -/
theorem tensorObj_ε (F G : TensorAutoequivalence k C) :
    Functor.LaxMonoidal.ε (F ⊗ G).toFunctor =
      Functor.LaxMonoidal.ε F.toFunctor ≫ F.toFunctor.map (Functor.LaxMonoidal.ε G.toFunctor) :=
  rfl

/-- The tensor structure of the unit object consists of identities. -/
theorem tensorUnit_μ (X Y : C) :
    Functor.LaxMonoidal.μ (𝟙_ (TensorAutoequivalence k C)).toFunctor X Y = 𝟙 (X ⊗ Y) := rfl

/-- The two ways of bracketing a triple tensor product have the same functor. -/
theorem assoc_toFunctor (F G H : TensorAutoequivalence k C) :
    ((F ⊗ G) ⊗ H).toFunctor = (F ⊗ (G ⊗ H)).toFunctor := rfl

/-- The components of the associator are identities. -/
theorem associator_hom_app (F G H : TensorAutoequivalence k C) (X : C) :
    (α_ F G H).hom.iso.hom.app X = 𝟙 _ := rfl

/-- The components of the left unitor are identities. -/
theorem leftUnitor_hom_app (F : TensorAutoequivalence k C) (X : C) :
    (λ_ F).hom.iso.hom.app X = 𝟙 _ := rfl

/-- The components of the right unitor are identities. -/
theorem rightUnitor_hom_app (F : TensorAutoequivalence k C) (X : C) :
    (ρ_ F).hom.iso.hom.app X = 𝟙 _ := rfl

/-- Tensoring a morphism `β` on the left with `F` applies `F` to the components of `β`. -/
theorem whiskerLeft_app (F : TensorAutoequivalence k C) {G G' : TensorAutoequivalence k C}
    (β : G ⟶ G') (X : C) :
    (F ◁ β).iso.hom.app X = F.toFunctor.map (β.iso.hom.app X) := rfl

/-- Tensoring a morphism `α` on the right with `G` takes the components of `α` at the values
of `G`. -/
theorem whiskerRight_app {F F' : TensorAutoequivalence k C} (α : F ⟶ F')
    (G : TensorAutoequivalence k C) (X : C) :
    (α ▷ G).iso.hom.app X = α.iso.hom.app (G.toFunctor.obj X) := rfl

/-- The tensor product of two morphisms is their horizontal composite. -/
theorem tensorHom_app {F F' G G' : TensorAutoequivalence k C} (α : F ⟶ F') (β : G ⟶ G')
    (X : C) :
    (α ⊗ₘ β).iso.hom.app X =
      α.iso.hom.app (G.toFunctor.obj X) ≫ F'.toFunctor.map (β.iso.hom.app X) := by
  rw [tensorHom_def]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every tensor autoequivalence has an inverse for the tensor product, up to isomorphism: a
quasi-inverse of its functor, with the monoidal structure that makes the unit and the counit
of the equivalence monoidal. -/
theorem exists_inverse (F : TensorAutoequivalence k C) :
    ∃ G : TensorAutoequivalence k C, Nonempty (F ⊗ G ≅ 𝟙_ _) ∧ Nonempty (G ⊗ F ≅ 𝟙_ _) := by
  let e := F.toFunctor.asEquivalence
  let _ : e.functor.Monoidal := F.monoidal
  let _ : e.inverse.Monoidal := e.inverseMonoidal
  have hm : e.IsMonoidal := inferInstance
  have : e.functor.Additive := F.additive
  have : e.functor.Linear k := F.linear
  let G : TensorAutoequivalence k C :=
    { toFunctor := e.inverse
      monoidal := inferInstance
      isEquivalence := inferInstance
      additive := inferInstance
      linear := inferInstance }
  have h1 : NatTrans.IsMonoidal e.counitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.counit)
  have h2 : NatTrans.IsMonoidal e.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.unit)
  have h3 : NatTrans.IsMonoidal e.unitIso.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.unitIso.inv)
  exact ⟨G, ⟨@isoMk _ _ _ _ _ _ _ (F ⊗ G) (𝟙_ _) e.counitIso h1⟩,
    ⟨@isoMk _ _ _ _ _ _ _ (G ⊗ F) (𝟙_ _) e.unitIso.symm h3⟩⟩

end General

section ModuleCat

/-! ### Vector spaces -/

/-- A monoidal natural transformation from the identity functor of the category of vector
spaces over `k` to itself is the identity: its component at `k` is the identity by the unit
law, and every vector is the image of `1` under a linear map from `k`. -/
theorem app_eq_id_of_isMonoidal (k : Type u) [Field k]
    (η : 𝟭 (ModuleCat.{u} k) ⟶ 𝟭 (ModuleCat.{u} k)) [NatTrans.IsMonoidal η]
    (M : ModuleCat.{u} k) : η.app M = 𝟙 M := by
  have h1 : η.app (𝟙_ (ModuleCat.{u} k)) = 𝟙 _ := by
    have := NatTrans.IsMonoidal.unit (τ := η)
    simpa using this
  ext m
  have hn := η.naturality (ModuleCat.ofHom (LinearMap.toSpanSingleton k M m))
  have := congrArg (fun f => f.hom (1 : k)) hn
  have h1' : (η.app (ModuleCat.of k k)) = 𝟙 _ := h1
  simp only [Functor.id_obj, Functor.id_map] at this
  rw [h1'] at this
  simpa using this

/-- The unit object of the category of tensor autoequivalences of vector spaces over `k` has
no endomorphism but the identity. -/
theorem hom_unit_eq_id (k : Type u) [Field k]
    (α : 𝟙_ (TensorAutoequivalence k (ModuleCat.{u} k)) ⟶
      𝟙_ (TensorAutoequivalence k (ModuleCat.{u} k))) :
    α = 𝟙 _ :=
  hom_ext fun M => app_eq_id_of_isMonoidal k α.iso.hom M

/-- The unit object of the category of tensor autoequivalences of rational vector spaces has
no endomorphism but the identity. -/
theorem hom_unit_eq_id_rat
    (α : 𝟙_ (TensorAutoequivalence ℚ (ModuleCat.{0} ℚ)) ⟶
      𝟙_ (TensorAutoequivalence ℚ (ModuleCat.{0} ℚ))) :
    α = 𝟙 (𝟙_ (TensorAutoequivalence ℚ (ModuleCat.{0} ℚ))) :=
  hom_unit_eq_id ℚ α

/-- Multiplication by `2`, a natural automorphism of the identity functor of rational vector
spaces that is not monoidal, is not an endomorphism of the unit object: no endomorphism has
the component `2` at `ℚ`. -/
theorem not_exists_hom_unit_app_eq_two_smul_rat :
    ¬ ∃ α : 𝟙_ (TensorAutoequivalence ℚ (ModuleCat.{0} ℚ)) ⟶
        𝟙_ (TensorAutoequivalence ℚ (ModuleCat.{0} ℚ)),
      α.iso.hom.app (ModuleCat.of ℚ ℚ) = (2 : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ) := by
  rintro ⟨α, hα⟩
  rw [hom_unit_eq_id_rat α] at hα
  have := congrArg (fun f => f.hom (1 : ℚ)) hα
  have h2 : (1 : ℚ) = 2 • (1 : ℚ) := this
  norm_num at h2

/-- Every automorphism of the unit object of the category of tensor autoequivalences of
rational vector spaces is the isomorphism that `isoMk` makes from the identity natural
isomorphism. -/
theorem iso_unit_eq_isoMk_rat
    (φ : 𝟙_ (TensorAutoequivalence ℚ (ModuleCat.{0} ℚ)) ≅
      𝟙_ (TensorAutoequivalence ℚ (ModuleCat.{0} ℚ))) :
    φ = isoMk (Hom.iso (𝟙 (𝟙_ (TensorAutoequivalence ℚ (ModuleCat.{0} ℚ))))) :=
  Iso.ext (hom_unit_eq_id_rat φ.hom)

end ModuleCat

section RepThree

/-! ### Representations of `ℤ/3` over `𝔽₇` -/

open InversionActionModel

/-- Restriction along the inversion of `ℤ/3`, a tensor autoequivalence of the representations
of `ℤ/3` over `𝔽₇`, is not isomorphic to the unit object: it moves the character `a ↦ 2 ^ a`
to a non-isomorphic one. -/
theorem invRes_not_iso_unit :
    IsEmpty (invRes ≅ 𝟙_ (TensorAutoequivalence F7 (FDRep F7 Z3))) :=
  ⟨fun φ => invRes_obj_character_not_iso.false (φ.hom.iso.app character)⟩

/-- The generator of `ℤ/2` acts on the representations of `ℤ/3` by restriction along the
inversion. -/
theorem invT_gen : invT (Multiplicative.ofAdd 1) = invRes := by
  unfold invT invRes
  rw [show invSigma (Multiplicative.ofAdd 1) = MulEquiv.inv Z3 from if_neg (by decide)]

/-- The tensor square of restriction along the inversion of `ℤ/3` is isomorphic to the unit
object. -/
theorem invRes_tensor_invRes :
    Nonempty (invRes ⊗ invRes ≅ 𝟙_ (TensorAutoequivalence F7 (FDRep F7 Z3))) := by
  rw [← invT_gen]
  have e1 : invT (Multiplicative.ofAdd 1) ⊗ invT (Multiplicative.ofAdd 1) ≅
      invT ((Multiplicative.ofAdd 1 : Z2) * Multiplicative.ofAdd 1) :=
    isoMk (invMuNat (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1))
  have h : (Multiplicative.ofAdd 1 : Z2) * Multiplicative.ofAdd 1 = 1 := by decide
  rw [h] at e1
  exact ⟨e1 ≪≫ (isoMk invEpsNat).symm⟩

/-- Example. For `g`, `h` in `ℤ/2` acting on the representations of `ℤ/3` through the
inversion, the isomorphism `T_g ⊗ T_h ≅ T_{gh}` that `isoMk` makes from the natural isomorphism
with identity components. -/
def invTensorIso (g h : Z2) : invT g ⊗ invT h ≅ invT (g * h) :=
  isoMk (invMuNat g h)

/-- The components of `invTensorIso` are identities on the underlying vector spaces. -/
theorem invTensorIso_hom_app_hom (g h : Z2) (M : FDRep F7 Z3) :
    ((invTensorIso g h).hom.iso.hom.app M).hom = 𝟙 M.V := rfl

/-- Example. The isomorphism from the unit object to `T_1` that `isoMk` makes from the natural
isomorphism with identity components. -/
def invUnitIso : 𝟙_ (TensorAutoequivalence F7 (FDRep F7 Z3)) ≅ invT 1 :=
  isoMk invEpsNat

end RepThree

section RepTwo

/-! ### Representations of `ℤ/2` over `ℚ` -/

/-- `a ↦ (-1) ^ a` is multiplicative on `ℤ/2`. -/
theorem neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℚ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  have h : ∀ a b : ZMod 2, (a + b).val % 2 = (a.val + b.val) % 2 := by decide
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- The sign character of `ℤ/2` over `ℚ`: the generator acts on `ℚ` by `-1`. -/
def signRep : Representation ℚ (Multiplicative (ZMod 2)) ℚ where
  toFun a := (-1 : ℚ) ^ (Multiplicative.toAdd a).val • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by
    ext
    simp only [toAdd_mul, neg_one_pow_val_add, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, smul_eq_mul]
    ring

/-- Restricting a representation of `ℤ/2` along the trivial endomorphism of `ℤ/2` gives a
representation on which every element acts by the identity. -/
theorem res_one_ρ (Y : FDRep ℚ (Multiplicative (ZMod 2))) (g : Multiplicative (ZMod 2)) :
    FDRep.ρ ((Action.res (FGModuleCat ℚ)
      (1 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2))).obj Y) g = LinearMap.id := by
  change FDRep.ρ Y ((1 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)) g) = LinearMap.id
  rw [MonoidHom.one_apply, map_one]
  rfl

/-- Restriction along the trivial endomorphism of `ℤ/2` is not an equivalence of the category
of rational representations of `ℤ/2`: the sign character is not in its essential image. -/
theorem res_one_not_isEquivalence :
    ¬ (Action.res (FGModuleCat ℚ) (1 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)) :
      FDRep ℚ (Multiplicative (ZMod 2)) ⥤ FDRep ℚ (Multiplicative (ZMod 2))).IsEquivalence := by
  intro h
  have i := (Action.res (FGModuleCat ℚ) (1 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)) :
      FDRep ℚ (Multiplicative (ZMod 2)) ⥤ FDRep ℚ (Multiplicative (ZMod 2))).objObjPreimageIso
        (FDRep.of signRep)
  have h := congrArg (fun f => f 1) (FDRep.Iso.conj_ρ i (Multiplicative.ofAdd 1))
  rw [res_one_ρ, LinearEquiv.conj_id] at h
  simp [signRep] at h
  change (-1 : ℚ) ^ 1 = 1 at h
  norm_num at h

/-- Restriction along the trivial endomorphism of `ℤ/2`, a linear, faithful and exact monoidal
functor from the rational representations of `ℤ/2` to themselves, is the functor of no tensor
autoequivalence. -/
theorem not_exists_toFunctor_eq_res_one_rat :
    ¬ ∃ F : TensorAutoequivalence ℚ (FDRep ℚ (Multiplicative (ZMod 2))),
      F.toFunctor = Action.res (FGModuleCat ℚ)
        (1 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)) := by
  rintro ⟨F, hF⟩
  exact res_one_not_isEquivalence (hF ▸ F.isEquivalence)

end RepTwo

end CategoryTheory.MonoidalCategory.TensorAutoequivalence.Sanity
