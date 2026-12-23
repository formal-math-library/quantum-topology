/-
The endomorphisms of an identity centered bimodule are the central objects that centralise the
central functor; for a braided tensor category they are its Müger centre.
-/
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.Lemmas.PrTensor.RegularFunctorLaws
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.RegularEndEquiv
import Canon.PrTensor.Centered
import Canon.TensorCat.Centralizer

/-!
# Endomorphisms of identity centered bimodules

Let `C` be a central algebra, a tensor category with a braided functor `F` to its Drinfeld centre.
A bimodule functor from `C` to itself is the tensor product with an object `z` of the Drinfeld
centre. It commutes with the centered structure of the identity centered bimodule exactly when `z`
has trivial double braiding with every value of `F`. So these objects, with the tensor product, are
the endomorphisms of the identity 2-morphism of `C` in the Morita theory of braided tensor
categories. For the identity 1-morphism of a braided tensor category `A` they are the transparent
objects of `A`.

## Main statements

* `Checks.Centered.isEquivalence_ofCentralizer`: the endomorphisms of the identity centered bimodule
  of `C` are the objects of the Drinfeld centre that centralise the central functor.
* `Checks.Centered.exists_iso_comp`: composition of endomorphisms is the tensor product.
* `Checks.Centered.nonempty_equivalence_mugerCenter`: for a braided tensor category they form its
  Müger centre.
-/

universe v u

open CategoryTheory Limits MonoidalCategory PrTensor PrTensorLemmas TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction

namespace Checks.Centered

section Bimodule

variable {k : Type u} [Field k]

/-- The tensor product with an object of the Drinfeld centre, as a bimodule functor from a tensor
category to itself. -/
noncomputable def tensorHom (C : TensCat k) (z : DrinfeldCenter C.carrier) :
    BimodCatB.regular C ⟶ BimodCatB.regular C :=
  have := C.isPrTensor.monoidalPreadditiveB
  have := C.isPrTensor.monoidalLinear
  have := C.isPrTensor.preservesColimits_tensorLeft
  { toBimoduleFunctor := RegularEnd.centerMul k z
    preservesColimits := C.isPrTensor.preservesColimits_tensorLeft _ }

/-- The inverse of a natural isomorphism that is a bimodule transformation is one too. -/
theorem isBimoduleTransformation_inv {C D M N : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
    [Category.{u} D] [MonoidalCategory D] [Category.{u} M] [Category.{u} N]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction C N] [MonoidalRightAction D N]
    {F G : M ⥤ N} [F.LeftLinear C] [F.RightLinear D] [G.LeftLinear C] [G.RightLinear D]
    (e : F ≅ G) (h : IsBimoduleTransformation C D e.hom) :
    IsBimoduleTransformation C D e.inv := by
  constructor
  · intro c m
    rw [← cancel_epi (e.hom.app _), ← reassoc_of% h.1 c m,
      ← MonoidalLeftAction.actionHomRight_comp, e.hom_inv_id_app, e.hom_inv_id_app_assoc]
    simp
  · intro m d
    rw [← cancel_epi (e.hom.app _), ← reassoc_of% h.2 m d,
      ← MonoidalRightAction.comp_actionHomLeft, e.hom_inv_id_app, e.hom_inv_id_app_assoc]
    simp

/-- The bimodule functor of a tensor product in the Drinfeld centre is the composite of those of the
two factors. -/
theorem nonempty_tensorHom_tensor (C : TensCat k) (z z' : DrinfeldCenter C.carrier) :
    Nonempty (tensorHom C (z' ⊗ z) ≅ tensorHom C z ≫ tensorHom C z') := by
  let w := (DrinfeldCenter.forget _).obj z
  let w' := (DrinfeldCenter.forget _).obj z'
  let e : (tensorHom C (z' ⊗ z)).toBimoduleFunctor.toFunctor ≅
      (tensorHom C z ≫ tensorHom C z').toBimoduleFunctor.toFunctor :=
    NatIso.ofComponents (fun m : C.carrier => α_ w' w m)
      fun g => associator_naturality_right w' w g
  have he : IsBimoduleTransformation C.carrier C.carrier e.hom := by
    constructor
    · intro c m
      change (RegularEnd.swapIso (z' ⊗ z) c m).hom ≫ c ◁ (α_ w' w m).hom =
        (α_ w' w (c ⊗ m)).hom ≫ w' ◁ (RegularEnd.swapIso z c m).hom ≫
          (RegularEnd.swapIso z' c (w ⊗ m)).hom
      simp only [RegularEnd.swapIso_hom, DrinfeldCenter.halfBraiding_tensorObj]
      change ((α_ (w' ⊗ w) c m).inv ≫ ((α_ w' w c).hom ≫
          w' ◁ (DrinfeldCenter.halfBraiding z c).hom ≫ (α_ w' c w).inv ≫
            (DrinfeldCenter.halfBraiding z' c).hom ▷ w ≫ (α_ c w' w).hom) ▷ m ≫
              (α_ c (w' ⊗ w) m).hom) ≫ c ◁ (α_ w' w m).hom = (α_ w' w (c ⊗ m)).hom ≫
        w' ◁ ((α_ w c m).inv ≫ (DrinfeldCenter.halfBraiding z c).hom ▷ m ≫ (α_ c w m).hom) ≫
          (α_ w' c (w ⊗ m)).inv ≫ (DrinfeldCenter.halfBraiding z' c).hom ▷ (w ⊗ m) ≫
            (α_ c w' (w ⊗ m)).hom
      monoidal
    · intro m d
      change (α_ (w' ⊗ w) m d).inv ≫ (α_ w' w m).hom ▷ d =
        (α_ w' w (m ⊗ d)).hom ≫ w' ◁ (α_ w m d).inv ≫ (α_ w' (w ⊗ m) d).inv
      monoidal
  exact ⟨{ hom := ⟨e.hom, he⟩
           inv := ⟨e.inv, isBimoduleTransformation_inv e he⟩
           hom_inv_id := BimoduleFunctor.hom_ext e.hom_inv_id
           inv_hom_id := BimoduleFunctor.hom_ext e.inv_hom_id }⟩

end Bimodule

section Central

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

/-- Commuting with the centered structures passes along isomorphisms of bimodule functors. -/
theorem centering_comm_of_iso {M N : CenteredBimod C D} {F G : M.toBimodCatB ⟶ N.toBimodCatB}
    (e : F ≅ G)
    (h : ∀ (p : A.carrier × B.bop.carrier) (m : M.carrier),
      F.toBimoduleFunctor.toFunctor.map (M.centering p m).hom ≫
          δᵣ F.toBimoduleFunctor.toFunctor m (D.functor.obj p).1 =
        δₗ F.toBimoduleFunctor.toFunctor (C.functor.obj p).1 m ≫
          (N.centering p (F.toBimoduleFunctor.toFunctor.obj m)).hom)
    (p : A.carrier × B.bop.carrier) (m : M.carrier) :
    G.toBimoduleFunctor.toFunctor.map (M.centering p m).hom ≫
        δᵣ G.toBimoduleFunctor.toFunctor m (D.functor.obj p).1 =
      δₗ G.toBimoduleFunctor.toFunctor (C.functor.obj p).1 m ≫
        (N.centering p (G.toBimoduleFunctor.toFunctor.obj m)).hom := by
  have he (x : M.carrier) : e.hom.1.app x ≫ e.inv.1.app x = 𝟙 _ :=
    congrArg (fun η : F ⟶ F => η.1.app x) e.hom_inv_id
  have he' (x : M.carrier) : e.inv.1.app x ≫ e.hom.1.app x = 𝟙 _ :=
    congrArg (fun η : G ⟶ G => η.1.app x) e.inv_hom_id
  have (x : M.carrier) : IsIso (e.hom.1.app x) := ⟨e.inv.1.app x, he x, he' x⟩
  have h₁ := e.hom.1.naturality (M.centering p m).hom
  have h₂ := e.hom.2.2 m (D.functor.obj p).1
  have h₃ := e.hom.2.1 (C.functor.obj p).1 m
  have h₄ : (C.functor.obj p).1 ⊴ₗ e.hom.1.app m ≫ (N.centering p _).hom =
      (N.centering p _).hom ≫ e.hom.1.app m ⊵ᵣ (D.functor.obj p).1 := by
    simpa using N.centering_naturality (𝟙 p) (e.hom.1.app m)
  rw [← cancel_epi (e.hom.1.app _), ← reassoc_of% h₁, ← h₂, reassoc_of% h p m, ← h₄,
    ← reassoc_of% h₃]

variable (C) in
/-- The objects of the Drinfeld centre of a central algebra whose double braiding with every value
of the central functor is the identity. -/
def functorCentralizer : ObjectProperty (DrinfeldCenter C.carrier) :=
  centralizer (ObjectProperty.ofObj (C := DrinfeldCenter C.carrier) C.functor.obj)

/-- The double braiding with the values of the central functor, on underlying objects. -/
theorem functorCentralizer_iff (z : DrinfeldCenter C.carrier) :
    functorCentralizer C z ↔ ∀ p : A.carrier × B.bop.carrier,
      (DrinfeldCenter.halfBraiding z (C.functor.obj p).1).hom ≫
        ((C.functor.obj p).2.β ((DrinfeldCenter.forget _).obj z)).hom = 𝟙 _ := by
  constructor
  · intro h p
    exact congrArg (DrinfeldCenter.forget _).map (h _ (ObjectProperty.ofObj_apply _ p))
  · rintro h _ ⟨p⟩
    exact DrinfeldCenter.hom_ext (h p)

/-- Tensoring with an object of the Drinfeld centre commutes with the centered structure of the
identity centered bimodule exactly when the object centralises the central functor. -/
theorem centering_comm_iff (z : DrinfeldCenter C.carrier) :
    (∀ (p : A.carrier × B.bop.carrier) (m : C.carrier),
      (tensorHom C.toTensCat z).toBimoduleFunctor.toFunctor.map ((C.functor.obj p).2.β m).hom ≫
          δᵣ (tensorHom C.toTensCat z).toBimoduleFunctor.toFunctor m (C.functor.obj p).1 =
        δₗ (tensorHom C.toTensCat z).toBimoduleFunctor.toFunctor (C.functor.obj p).1 m ≫
          ((C.functor.obj p).2.β
            ((tensorHom C.toTensCat z).toBimoduleFunctor.toFunctor.obj m)).hom) ↔
      functorCentralizer C z := by
  rw [functorCentralizer_iff]
  refine forall_congr' fun p => ?_
  let x := C.functor.obj p
  let w : C.carrier := (DrinfeldCenter.forget _).obj z
  change (∀ m : C.carrier, w ◁ (x.2.β m).hom ≫ (α_ w m x.1).inv =
    ((α_ w x.1 m).inv ≫ (DrinfeldCenter.halfBraiding z x.1).hom ▷ m ≫ (α_ x.1 w m).hom) ≫
      (x.2.β (w ⊗ m)).hom) ↔ (DrinfeldCenter.halfBraiding z x.1).hom ≫ (x.2.β w).hom = 𝟙 _
  have key (m : C.carrier) : ((α_ w x.1 m).inv ≫ (DrinfeldCenter.halfBraiding z x.1).hom ▷ m ≫
        (α_ x.1 w m).hom) ≫ (x.2.β (w ⊗ m)).hom =
      (α_ w x.1 m).inv ≫ ((DrinfeldCenter.halfBraiding z x.1).hom ≫ (x.2.β w).hom) ▷ m ≫
        (α_ w x.1 m).hom ≫ w ◁ (x.2.β m).hom ≫ (α_ w m x.1).inv := by
    rw [x.2.monoidal]
    simp
  simp_rw [key]
  constructor
  · intro h
    refine (whiskerRight_iff _ _).1 ?_
    rw [← cancel_mono ((α_ w x.1 (𝟙_ C.carrier)).hom ≫ w ◁ (x.2.β (𝟙_ C.carrier)).hom ≫
      (α_ w (𝟙_ C.carrier) x.1).inv), ← cancel_epi (α_ w x.1 (𝟙_ C.carrier)).inv, ← h]
    simp
  · intro h m
    rw [h]
    have h₁ : 𝟙 ((DrinfeldCenter.forget C.carrier).obj z ⊗ x.1) ▷ m = 𝟙 ((w ⊗ x.1) ⊗ m) :=
      id_whiskerRight _ _
    rw [h₁, Category.id_comp, Iso.inv_hom_id_assoc]

open CenteredBimod (regular)

variable (C) in
/-- The tensor product with an object of the Drinfeld centre that centralises the central functor,
as an endomorphism of the identity centered bimodule. -/
noncomputable def ofCentralizer :
    (functorCentralizer C).FullSubcategory ⥤ (regular C ⟶ regular C) :=
  have := C.toTensCat.isPrTensor.monoidalPreadditiveB
  have := C.toTensCat.isPrTensor.monoidalLinear
  have := C.toTensCat.isPrTensor.preservesColimits_tensorLeft
  { obj := fun z => ⟨tensorHom C.toTensCat z.obj, (centering_comm_iff z.obj).2 z.property⟩
    map := fun f => (RegularEnd.ofCenter (C := C.carrier) k).map f.hom
    map_id := fun z => (RegularEnd.ofCenter (C := C.carrier) k).map_id z.obj
    map_comp := fun f g => (RegularEnd.ofCenter (C := C.carrier) k).map_comp f.hom g.hom }

/-- **The endomorphisms of the identity centered bimodule of a central algebra are the objects of
its Drinfeld centre that centralise its central functor.** -/
theorem isEquivalence_ofCentralizer : (ofCentralizer C).IsEquivalence := by
  have := C.toTensCat.isPrTensor.monoidalPreadditiveB
  have := C.toTensCat.isPrTensor.monoidalLinear
  have := C.toTensCat.isPrTensor.preservesColimits_tensorLeft
  exact
    { faithful := ⟨fun {z z'} f g h => ObjectProperty.hom_ext _
        ((RegularEnd.ofCenter (C := C.carrier) k).map_injective h)⟩
      full := ⟨fun {z z'} η => by
        obtain ⟨f, hf⟩ := (RegularEnd.ofCenter (C := C.carrier) k).map_surjective η
        exact ⟨ObjectProperty.homMk f, hf⟩⟩
      essSurj := ⟨fun G => by
        let F : BimoduleFunctor k C.carrier C.carrier C.carrier C.carrier :=
          G.toHom.toBimoduleFunctor
        let e : G.toHom ≅ tensorHom C.toTensCat (RegularEnd.toCenter F) :=
          { hom := (RegularEnd.toCenterIso F).hom
            inv := (RegularEnd.toCenterIso F).inv
            hom_inv_id := (RegularEnd.toCenterIso F).hom_inv_id
            inv_hom_id := (RegularEnd.toCenterIso F).inv_hom_id }
        exact ⟨⟨RegularEnd.toCenter F, (centering_comm_iff _).1
          (centering_comm_of_iso (M := regular C) (N := regular C) e G.centering_comm)⟩,
          ⟨{ hom := e.inv
             inv := e.hom
             hom_inv_id := e.inv_hom_id
             inv_hom_id := e.hom_inv_id }⟩⟩⟩ }

/-- **Composition of endomorphisms of the identity centered bimodule is the tensor product of the
Drinfeld centre.** -/
theorem exists_iso_comp (z z' : (functorCentralizer C).FullSubcategory) :
    ∃ h : functorCentralizer C (z'.obj ⊗ z.obj), Nonempty
      ((ofCentralizer C).obj ⟨_, h⟩ ≅ (ofCentralizer C).obj z ≫ (ofCentralizer C).obj z') := by
  obtain ⟨e⟩ := nonempty_tensorHom_tensor C.toTensCat z.obj z'.obj
  refine ⟨(centering_comm_iff _).1 (centering_comm_of_iso (M := regular C) (N := regular C) e.symm
    ((ofCentralizer C).obj z ≫ (ofCentralizer C).obj z').centering_comm), ⟨?_⟩⟩
  exact { hom := e.hom, inv := e.inv, hom_inv_id := e.hom_inv_id, inv_hom_id := e.inv_hom_id }

end Central

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding with a tensor product, one factor braided by the inverse braiding. -/
theorem double_braiding_iff {w x y : C} (p : w ⊗ x ⟶ x ⊗ w) (q : w ⊗ y ⟶ y ⊗ w) :
    ((α_ w x y).inv ≫ p ▷ y ≫ (α_ x w y).hom ≫ x ◁ q ≫ (α_ x y w).inv) ≫
        (α_ x y w).hom ≫ x ◁ (β_ w y).inv ≫ (α_ x w y).inv ≫ (β_ x w).hom ▷ y ≫
          (α_ w x y).hom = 𝟙 (w ⊗ x ⊗ y) ↔
      p ▷ y ≫ (α_ x w y).hom ≫ x ◁ (q ≫ (β_ w y).inv) ≫ (α_ x w y).inv ≫ (β_ x w).hom ▷ y =
        𝟙 ((w ⊗ x) ⊗ y) := by
  rw [← cancel_epi (α_ w x y).hom, ← cancel_mono (α_ w x y).inv]
  simp

/-- A morphism that becomes the identity when the unit object is carried around it is the
identity. -/
theorem eq_id_of_braiding_unit {w y : C} (f : w ⊗ y ⟶ w ⊗ y)
    (h : (β_ w (𝟙_ C)).hom ▷ y ≫ (α_ (𝟙_ C) w y).hom ≫ 𝟙_ C ◁ f ≫ (α_ (𝟙_ C) w y).inv ≫
      (β_ (𝟙_ C) w).hom ▷ y = 𝟙 _) : f = 𝟙 _ := by
  have h₁ : f = (ρ_ w).inv ▷ y ≫ ((β_ w (𝟙_ C)).hom ▷ y ≫ (α_ (𝟙_ C) w y).hom ≫ 𝟙_ C ◁ f ≫
      (α_ (𝟙_ C) w y).inv ≫ (β_ (𝟙_ C) w).hom ▷ y) ≫ (ρ_ w).hom ▷ y := by
    simp [braiding_tensorUnit_left, braiding_tensorUnit_right]
  rw [h₁, h]
  simp

/-- An object of the Drinfeld centre of a braided category centralises the values of the regular
central functor exactly when its half-braiding is the braiding and its underlying object is
transparent. -/
theorem centralizer_regularFunctor_iff (z : DrinfeldCenter C) :
    centralizer (ObjectProperty.ofObj (C := DrinfeldCenter C) (regularFunctor C).obj) z ↔
      (∀ b : C, (DrinfeldCenter.halfBraiding z b).hom =
        (β_ ((DrinfeldCenter.forget C).obj z) b).hom) ∧
      mugerCenter C ((DrinfeldCenter.forget C).obj z) := by
  let w := (DrinfeldCenter.forget C).obj z
  let hb (x : C) : w ⊗ x ≅ x ⊗ w := DrinfeldCenter.halfBraiding z x
  have h₁ (x y : C) : Centralize z (show DrinfeldCenter C from (regularFunctor C).obj (x, y)) ↔
      (hb x).hom ▷ y ≫ (α_ x w y).hom ≫ x ◁ ((hb y).hom ≫ (β_ w y).inv) ≫ (α_ x w y).inv ≫
          (β_ x w).hom ▷ y = 𝟙 ((w ⊗ x) ⊗ y) := by
    have h₂ : Centralize z (show DrinfeldCenter C from (regularFunctor C).obj (x, y)) ↔
        (DrinfeldCenter.halfBraiding z (x ⊗ y)).hom ≫
          (((regularFunctor C).obj (x, y)).2.β w).hom = 𝟙 _ :=
      ⟨fun h => congrArg (DrinfeldCenter.forget C).map h, fun h => DrinfeldCenter.hom_ext h⟩
    rw [h₂, DrinfeldCenter.halfBraiding_tensor]
    exact double_braiding_iff (hb x).hom (hb y).hom
  have h₃ : (hb (𝟙_ C)).hom = (β_ w (𝟙_ C)).hom :=
    (RegularEnd.halfBraiding_at_unit z).trans (by simp [w])
  constructor
  · intro h
    have h₂ (x y : C) := (h₁ x y).1 (h _ (ObjectProperty.ofObj_apply _ (x, y)))
    have h₄ (x : C) : (hb x).hom ≫ (β_ x w).hom = 𝟙 _ := by
      have := h₂ x (𝟙_ C)
      rw [h₃] at this
      refine (whiskerRight_iff _ _).1 ?_
      simpa using this
    have h₅ (y : C) : (hb y).hom = (β_ w y).hom := by
      have := h₂ (𝟙_ C) y
      rw [h₃] at this
      exact (Iso.comp_inv_eq_id _).1 (eq_id_of_braiding_unit _ this)
    exact ⟨h₅, fun y _ => (congrArg (· ≫ (β_ y w).hom) (h₅ y)).symm.trans (h₄ y)⟩
  · rintro ⟨h, hw⟩ _ ⟨x, y⟩
    refine (h₁ x y).2 ?_
    have h₄ (y : C) : (hb y).hom = (β_ w y).hom := h y
    have h₅ : (β_ w x).hom ≫ (β_ x w).hom = 𝟙 _ := hw x trivial
    rw [h₄, h₄, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight, h₅, id_whiskerRight]

end Braided

section Identity

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The transparent objects of a braided category, each with its braiding, are the objects of the
Drinfeld centre that centralise the regular central functor. -/
theorem nonempty_equivalence_centralizer_regularFunctor :
    Nonempty ((centralizer (ObjectProperty.ofObj (C := DrinfeldCenter C)
      (regularFunctor C).obj)).FullSubcategory ≌ (mugerCenter C).FullSubcategory) := by
  let G : (centralizer (ObjectProperty.ofObj (C := DrinfeldCenter C)
      (regularFunctor C).obj)).FullSubcategory ⥤ (mugerCenter C).FullSubcategory :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ DrinfeldCenter.forget C) fun z =>
      ((centralizer_regularFunctor_iff z.obj).1 z.property).2
  have : G.IsEquivalence :=
    { faithful := ⟨fun {z z'} f g h => ObjectProperty.hom_ext _ (DrinfeldCenter.hom_ext
        (congrArg (fun t => t.hom) h))⟩
      full := ⟨fun {z z'} f => ⟨ObjectProperty.homMk (DrinfeldCenter.homMk f.hom fun b => by
        rw [((centralizer_regularFunctor_iff z.obj).1 z.property).1,
          ((centralizer_regularFunctor_iff z'.obj).1 z'.property).1]
        exact (BraidedCategory.braiding_naturality_left f.hom b)), rfl⟩⟩
      essSurj := ⟨fun w => ⟨⟨(Center.ofBraided C).obj w.obj,
        (centralizer_regularFunctor_iff _).2 ⟨fun _ => rfl, w.property⟩⟩, ⟨Iso.refl _⟩⟩⟩ }
  exact ⟨G.asEquivalence⟩

end Identity

/-- **The endomorphisms of the identity 2-morphism of the identity 1-morphism of a braided tensor
category form its Müger centre.** -/
theorem nonempty_equivalence_mugerCenter {k : Type u} [Field k] (A : BrTensCat k) :
    Nonempty ((CenteredBimod.regular (regularCentralAlg A) ⟶
      CenteredBimod.regular (regularCentralAlg A)) ≌ (mugerCenter A.carrier).FullSubcategory) := by
  have := isEquivalence_ofCentralizer (C := regularCentralAlg A)
  obtain ⟨E⟩ := nonempty_equivalence_centralizer_regularFunctor A.carrier
  exact ⟨(ofCentralizer (regularCentralAlg A)).asEquivalence.symm.trans E⟩

end Checks.Centered
