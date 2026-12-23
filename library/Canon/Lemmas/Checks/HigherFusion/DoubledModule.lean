/-
The regular module with two copies of its 2-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.HigherFusion.FusionTwo.EndMonoidal
import Canon.HigherFusion.FusionTwo.LinearEnd
import Canon.HigherFusion.FusionTwo.LinearModule
import Canon.Lemmas.FurtherTheory.FusionTwo.ReversedTensor

/-!
# The doubled regular module

A monoidal 2-category `C` acts on the 2-category with the objects and 1-morphisms of `C` and with
pairs of 2-morphisms of `C` as 2-morphisms.  This module is linear when `C` is, and indecomposable
when all nonzero objects of `C` are joined by nonzero 1-morphisms, but it is not finite semisimple:
the pairs `(1, 0)` are idempotents that do not split.  They do not split in its dual either.

## Main definitions and results

* `Checks.Doubled.module`: the doubled regular module.
* `Checks.Doubled.isIndecomposable`: a case in which it is indecomposable.
* `Checks.Doubled.not_isIdempotentComplete`: not all idempotents split in its dual.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace Checks

/-- The objects of a 2-category `C`, as objects of the 2-category with pairs of 2-morphisms of `C`
as 2-morphisms. -/
def Doubled (C : Type u) : Type u := C

namespace Doubled

variable {C : Type u} [Bicategory.{w, v} C]

/-- The 1-morphisms are those of `C`. -/
def Arrow (X Y : C) : Type v := X ⟶ Y

/-- A 2-morphism is a pair of 2-morphisms of `C`. -/
abbrev Cell {X Y : C} (f g : X ⟶ Y) : Type w := (f ⟶ g) × (f ⟶ g)

instance arrowCategory (X Y : C) : Category.{w} (Arrow X Y) where
  Hom f g := Cell (X := X) (Y := Y) f g
  id f := (@CategoryStruct.id (X ⟶ Y) _ f, @CategoryStruct.id (X ⟶ Y) _ f)
  comp η θ := (η.1 ≫ θ.1, η.2 ≫ θ.2)
  id_comp _ := Prod.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Prod.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- An invertible 2-morphism of `C`, taken twice. -/
def twice {X Y : C} {f g : X ⟶ Y} (e : f ≅ g) : @Iso (Arrow X Y) _ f g where
  hom := (e.hom, e.hom)
  inv := (e.inv, e.inv)
  hom_inv_id := Prod.ext e.hom_inv_id e.hom_inv_id
  inv_hom_id := Prod.ext e.inv_hom_id e.inv_hom_id

instance bicategory : Bicategory.{w, v} (Doubled C) where
  Hom X Y := Arrow (C := C) X Y
  homCategory X Y := arrowCategory (C := C) X Y
  id X := @CategoryStruct.id C _ X
  comp {X Y Z} f g := @CategoryStruct.comp C _ X Y Z f g
  whiskerLeft {X Y Z} f g h η :=
    ((@Bicategory.whiskerLeft C _ X Y Z f g h (Prod.fst η),
      @Bicategory.whiskerLeft C _ X Y Z f g h (Prod.snd η)) : _ × _)
  whiskerRight {X Y Z} f g η h :=
    ((@Bicategory.whiskerRight C _ X Y Z f g (Prod.fst η) h,
      @Bicategory.whiskerRight C _ X Y Z f g (Prod.snd η) h) : _ × _)
  associator {X Y Z T} f g h := twice (@Bicategory.associator C _ X Y Z T f g h)
  leftUnitor {X Y} f := twice (@Bicategory.leftUnitor C _ X Y f)
  rightUnitor {X Y} f := twice (@Bicategory.rightUnitor C _ X Y f)
  whiskerLeft_id _ _ := Prod.ext (Bicategory.whiskerLeft_id _ _) (Bicategory.whiskerLeft_id _ _)
  whiskerLeft_comp _ _ _ _ _ _ :=
    Prod.ext (Bicategory.whiskerLeft_comp _ _ _) (Bicategory.whiskerLeft_comp _ _ _)
  id_whiskerLeft _ := Prod.ext (Bicategory.id_whiskerLeft _) (Bicategory.id_whiskerLeft _)
  comp_whiskerLeft _ _ _ _ _ :=
    Prod.ext (Bicategory.comp_whiskerLeft _ _ _) (Bicategory.comp_whiskerLeft _ _ _)
  id_whiskerRight _ _ := Prod.ext (Bicategory.id_whiskerRight _ _) (Bicategory.id_whiskerRight _ _)
  comp_whiskerRight _ _ _ :=
    Prod.ext (Bicategory.comp_whiskerRight _ _ _) (Bicategory.comp_whiskerRight _ _ _)
  whiskerRight_id _ := Prod.ext (Bicategory.whiskerRight_id _) (Bicategory.whiskerRight_id _)
  whiskerRight_comp _ _ _ :=
    Prod.ext (Bicategory.whiskerRight_comp _ _ _) (Bicategory.whiskerRight_comp _ _ _)
  whisker_assoc _ _ _ _ _ :=
    Prod.ext (Bicategory.whisker_assoc _ _ _) (Bicategory.whisker_assoc _ _ _)
  whisker_exchange _ _ :=
    Prod.ext (Bicategory.whisker_exchange _ _) (Bicategory.whisker_exchange _ _)
  pentagon _ _ _ _ := Prod.ext (Bicategory.pentagon _ _ _ _) (Bicategory.pentagon _ _ _ _)
  triangle _ _ := Prod.ext (Bicategory.triangle _ _) (Bicategory.triangle _ _)

/-- An equivalence of `C` is one of the doubled 2-category. -/
theorem isEquivalence_of {X Y : C} {f : X ⟶ Y} (h : Bicategory.IsEquivalence f) :
    @Bicategory.IsEquivalence (Doubled C) _ X Y f :=
  let ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  ⟨g, ⟨twice η⟩, ⟨twice ε⟩⟩

section Module

variable (MC : MonoidalBicategory C)

/-- The tensor product, on pairs of 2-morphisms in the second variable. -/
def act : C × Doubled C ⥤ᵖ Doubled C where
  obj p := MC.tensor.obj p
  map {p q} f := MC.tensor.map (X := p) (Y := q) f
  map₂ {p q f g} η :=
    ((MC.tensor.map₂ (a := p) (b := q) (f := f) (g := g) (η.1, Prod.fst η.2),
      MC.tensor.map₂ (a := p) (b := q) (f := f) (g := g) (η.1, Prod.snd η.2)) : _ × _)
  mapId p := twice (MC.tensor.mapId p)
  mapComp {p q r} f g := twice (MC.tensor.mapComp (a := p) (b := q) (c := r) f g)
  map₂_id _ := Prod.ext (MC.tensor.map₂_id _) (MC.tensor.map₂_id _)
  map₂_comp {p q f g h} η θ := Prod.ext
    (MC.tensor.map₂_comp (a := p) (b := q) (f := f) (g := g) (h := h) (η.1, Prod.fst η.2)
      (θ.1, Prod.fst θ.2))
    (MC.tensor.map₂_comp (a := p) (b := q) (f := f) (g := g) (h := h) (η.1, Prod.snd η.2)
      (θ.1, Prod.snd θ.2))
  map₂_whisker_left {p q r} f g h η := Prod.ext
    (MC.tensor.map₂_whisker_left (a := p) (b := q) (c := r) f (g := g) (h := h)
      (η.1, Prod.fst η.2))
    (MC.tensor.map₂_whisker_left (a := p) (b := q) (c := r) f (g := g) (h := h)
      (η.1, Prod.snd η.2))
  map₂_whisker_right {p q r f g} η h := Prod.ext
    (MC.tensor.map₂_whisker_right (a := p) (b := q) (c := r) (f := f) (g := g)
      (η.1, Prod.fst η.2) h)
    (MC.tensor.map₂_whisker_right (a := p) (b := q) (c := r) (f := f) (g := g)
      (η.1, Prod.snd η.2) h)
  map₂_associator _ _ _ :=
    Prod.ext (MC.tensor.map₂_associator _ _ _) (MC.tensor.map₂_associator _ _ _)
  map₂_left_unitor _ := Prod.ext (MC.tensor.map₂_left_unitor _) (MC.tensor.map₂_left_unitor _)
  map₂_right_unitor _ := Prod.ext (MC.tensor.map₂_right_unitor _) (MC.tensor.map₂_right_unitor _)

/-- The pseudofunctor `((c, d), m) ↦ (c ⊗ d) ⊗ m`. -/
abbrev leftAct : (C × C) × Doubled C ⥤ᵖ Doubled C :=
  (MC.tensor.prod (Pseudofunctor.id (Doubled C))).comp (act MC)

/-- The pseudofunctor `((c, d), m) ↦ c ⊗ (d ⊗ m)`. -/
abbrev rightAct : (C × C) × Doubled C ⥤ᵖ Doubled C :=
  (Prod.reassoc C C (Doubled C)).toPseudofunctor.comp
    (((Pseudofunctor.id C).prod (act MC)).comp (act MC))

/-- The associator of `C` as a 1-morphism of the doubled 2-category. -/
def assocApp (p : (C × C) × Doubled C) : (leftAct MC).obj p ⟶ (rightAct MC).obj p :=
  MC.associator.hom.app p

/-- The naturality 2-morphisms of the associator, taken twice. -/
def assocNat {p q : (C × C) × Doubled C} (f : p ⟶ q) :
    (leftAct MC).map f ≫ assocApp MC q ≅ assocApp MC p ≫ (rightAct MC).map f :=
  let e := twice (MC.associator.hom.naturality (a := p) (b := q) f)
  e

/-- The associator as a transformation of the action. -/
def assocTrans : leftAct MC ⟶ rightAct MC where
  app := assocApp MC
  naturality := assocNat MC
  naturality_naturality {p q f g} η := Prod.ext
    (MC.associator.hom.naturality_naturality (a := p) (b := q) (f := f) (g := g)
      (η.1, Prod.fst η.2))
    (MC.associator.hom.naturality_naturality (a := p) (b := q) (f := f) (g := g)
      (η.1, Prod.snd η.2))
  naturality_id p := Prod.ext (MC.associator.hom.naturality_id p)
    (MC.associator.hom.naturality_id p)
  naturality_comp {p q r} f g := Prod.ext
    (MC.associator.hom.naturality_comp (a := p) (b := q) (c := r) f g)
    (MC.associator.hom.naturality_comp (a := p) (b := q) (c := r) f g)

/-- The left unitor as a transformation of the action. -/
def unitTrans : (Prod.sectR MC.tensorUnit.unit (Doubled C)).toPseudofunctor.comp (act MC) ⟶
    Pseudofunctor.id (Doubled C) where
  app X := MC.tensorUnit.leftUnitor.hom.app X
  naturality {X Y} f := twice (MC.tensorUnit.leftUnitor.hom.naturality (a := X) (b := Y) f)
  naturality_naturality {X Y f g} η := Prod.ext
    (MC.tensorUnit.leftUnitor.hom.naturality_naturality (a := X) (b := Y) (f := f) (g := g)
      (Prod.fst η))
    (MC.tensorUnit.leftUnitor.hom.naturality_naturality (a := X) (b := Y) (f := f) (g := g)
      (Prod.snd η))
  naturality_id X := Prod.ext (MC.tensorUnit.leftUnitor.hom.naturality_id X)
    (MC.tensorUnit.leftUnitor.hom.naturality_id X)
  naturality_comp {X Y Z} f g := Prod.ext
    (MC.tensorUnit.leftUnitor.hom.naturality_comp (a := X) (b := Y) (c := Z) f g)
    (MC.tensorUnit.leftUnitor.hom.naturality_comp (a := X) (b := Y) (c := Z) f g)

/-- A transformation into the doubled 2-category whose components are equivalences of `C` is an
adjoint equivalence. -/
def equivalenceOf {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Doubled C} (θ : F ⟶ G)
    (h : ∀ b, Bicategory.IsEquivalence (θ.app b)) : Bicategory.Equivalence F G :=
  have h := Pseudofunctor.StrongTrans.isEquivalence_of_app θ h
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := θ) h.choose_spec.1.some h.choose_spec.2.some

/-- The associator is an equivalence at all objects. -/
theorem isEquivalence_associator (p : (C × C) × C) :
    Bicategory.IsEquivalence (MC.associator.hom.app p) :=
  FurtherTheory.isEquivalence_app ⟨_, ⟨MC.associator.unit⟩, ⟨MC.associator.counit⟩⟩ p

/-- The left unitor is an equivalence at all objects. -/
theorem isEquivalence_leftUnitor (X : C) :
    Bicategory.IsEquivalence (MC.tensorUnit.leftUnitor.hom.app X) :=
  FurtherTheory.isEquivalence_app
    ⟨_, ⟨MC.tensorUnit.leftUnitor.unit⟩, ⟨MC.tensorUnit.leftUnitor.counit⟩⟩ X

/-- The doubled regular module: `C` acts by its tensor product on its own objects and 1-morphisms
with pairs of 2-morphisms. -/
def module : ModuleTwoCategory MC (Doubled C) where
  act := act MC
  assoc := equivalenceOf (assocTrans MC) fun p =>
    isEquivalence_of (C := C) (isEquivalence_associator MC p)
  unit := equivalenceOf (unitTrans MC) fun X =>
    isEquivalence_of (C := C) (isEquivalence_leftUnitor MC X)
  pentagonator a b c m := twice (MC.pentagonator.app a b c m)
  pentagonator_naturality {_ _ _ _ _ _ m m'} f g h x :=
    Prod.ext (MC.pentagonator.naturality (D := m) (D' := m') f g h x)
      (MC.pentagonator.naturality (D := m) (D' := m') f g h x)
  lambda c m := twice (MC.twoUnitors.lambda c m)
  lambda_naturality {_ _ m m'} f x :=
    Prod.ext (MC.twoUnitors.lambda_naturality (B := m) (B' := m') f x)
      (MC.twoUnitors.lambda_naturality (B := m) (B' := m') f x)
  mu c m := twice (MC.twoUnitors.mu c m)
  mu_naturality {_ _ m m'} f x := Prod.ext (MC.twoUnitors.mu_naturality (B := m) (B' := m') f x)
    (MC.twoUnitors.mu_naturality (B := m) (B' := m') f x)
  associahedron a b c d m := Prod.ext (MC.associahedron a b c d m) (MC.associahedron a b c d m)
  unitPrism₂ a c m := Prod.ext (MC.unitPrism₂ a c m) (MC.unitPrism₂ a c m)
  unitPrism₃ a b m := Prod.ext (MC.unitPrism₃ a b m) (MC.unitPrism₃ a b m)

end Module

section Linear

variable [∀ a b : C, Preadditive (a ⟶ b)] {k : Type w₀} [Field k]

/-- The group of pairs of 2-morphisms. -/
abbrev cellGroup {X Y : C} (f g : X ⟶ Y) : AddCommGroup (Cell f g) := inferInstance

/-- Pairs of 2-morphisms are added componentwise. -/
instance arrowPreadditive (X Y : C) : Preadditive (Arrow X Y) where
  homGroup f g := cellGroup (X := X) (Y := Y) f g
  add_comp _ _ _ _ _ _ := Prod.ext (Preadditive.add_comp _ _ _ _ _ _)
    (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Prod.ext (Preadditive.comp_add _ _ _ _ _ _)
    (Preadditive.comp_add _ _ _ _ _ _)

instance (X Y : Doubled C) : Preadditive (X ⟶ Y) := arrowPreadditive (C := C) X Y

/-- A 1-morphism is zero in the doubled 2-category if and only if it is zero in `C`. -/
theorem isZero_iff {X Y : C} (f : X ⟶ Y) :
    Limits.IsZero (C := Arrow X Y) f ↔ Limits.IsZero f :=
  ⟨fun h => (Limits.IsZero.iff_id_eq_zero f).2
      (congrArg Prod.fst ((Limits.IsZero.iff_id_eq_zero (C := Arrow X Y) f).1 h)),
    fun h => (Limits.IsZero.iff_id_eq_zero (C := Arrow X Y) f).2
      (Prod.ext ((Limits.IsZero.iff_id_eq_zero f).1 h) ((Limits.IsZero.iff_id_eq_zero f).1 h))⟩

/-- The doubled regular module is indecomposable if `C` has nonzero objects and all of them are
joined by nonzero 1-morphisms. -/
theorem isIndecomposable (MC : MonoidalBicategory C) (hC : ∃ m : C, ¬ Limits.IsZero (𝟙 m))
    (h : ∀ x y : C, ¬ Limits.IsZero (𝟙 x) → ¬ Limits.IsZero (𝟙 y) →
      ∃ f : x ⟶ y, ¬ Limits.IsZero f) : (module MC).IsIndecomposable := by
  refine ⟨hC.imp fun m hm => mt (isZero_iff (C := C) (𝟙 m)).1 hm, fun P Q hPQ => ?_⟩
  by_contra! hne
  obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hne
  obtain ⟨f, hf⟩ := h x y (mt (isZero_iff (C := C) (𝟙 _)).2 hx')
    (mt (isZero_iff (C := C) (𝟙 _)).2 hy')
  exact hf ((isZero_iff (C := C) f).1 (hPQ.isZero_of_left f hx hy))

variable [∀ a b : C, Linear k (a ⟶ b)]

/-- The vector space of pairs of 2-morphisms. -/
abbrev cellModule {X Y : C} (f g : X ⟶ Y) : Module k (Cell f g) := inferInstance

/-- Scalars act on pairs of 2-morphisms componentwise. -/
instance arrowLinear (X Y : C) : Linear k (Arrow X Y) where
  homModule f g := cellModule (X := X) (Y := Y) f g
  smul_comp _ _ _ _ _ _ := Prod.ext (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := Prod.ext (Linear.comp_smul _ _ _ _ _ _) (Linear.comp_smul _ _ _ _ _ _)

instance (X Y : Doubled C) : Linear k (X ⟶ Y) := arrowLinear (C := C) X Y

/-- Spaces of pairs of 2-morphisms are finite-dimensional. -/
theorem finite_cell [h : LocallyLinear k C] {X Y : C} (f g : X ⟶ Y) :
    Module.Finite k (Cell f g) := by
  have : Module.Finite k (f ⟶ g) := (h.homFinite X Y).finiteDimensional_hom f g
  infer_instance

/-- The doubled 2-category of a linear one is linear. -/
theorem locallyLinear [h : LocallyLinear k C] : LocallyLinear k (Doubled C) where
  homFinite X Y := ⟨fun f g => finite_cell (C := C) (X := X) (Y := Y) f g⟩
  whiskerLeft_add {X Y Z} f g h' η θ := Prod.ext
    (@LocallyLinear.whiskerLeft_add k _ C _ _ _ h X Y Z f g h' η.1 θ.1)
    (@LocallyLinear.whiskerLeft_add k _ C _ _ _ h X Y Z f g h' η.2 θ.2)
  whiskerLeft_smul {X Y Z} f g h' r η := Prod.ext
    (@LocallyLinear.whiskerLeft_smul k _ C _ _ _ h X Y Z f g h' r η.1)
    (@LocallyLinear.whiskerLeft_smul k _ C _ _ _ h X Y Z f g h' r η.2)
  add_whiskerRight {X Y Z} f g η θ h' := Prod.ext
    (@LocallyLinear.add_whiskerRight k _ C _ _ _ h X Y Z f g η.1 θ.1 h')
    (@LocallyLinear.add_whiskerRight k _ C _ _ _ h X Y Z f g η.2 θ.2 h')
  smul_whiskerRight {X Y Z} f g r η h' := Prod.ext
    (@LocallyLinear.smul_whiskerRight k _ C _ _ _ h X Y Z f g r η.1 h')
    (@LocallyLinear.smul_whiskerRight k _ C _ _ _ h X Y Z f g r η.2 h')

variable {MC : MonoidalBicategory C} (hl : MC.IsLinear k)

include hl in
/-- The doubled regular module of a linear monoidal 2-category is linear. -/
theorem isLinear : (module MC).IsLinear k where
  map₂_add_smul_right {_ _ m m' _ _ g g'} η θ θ' r := Prod.ext
    (hl.map₂_add_smul_right (a' := m) (b' := m') (f' := g) (g' := g') η (Prod.fst θ)
      (Prod.fst θ') r)
    (hl.map₂_add_smul_right (a' := m) (b' := m') (f' := g) (g' := g') η (Prod.snd θ)
      (Prod.snd θ') r)
  map₂_add_smul_left {_ _ m m' _ _ g g'} η η' θ r := Prod.ext
    (hl.map₂_add_smul_left (a' := m) (b' := m') (f' := g) (g' := g') η η' (Prod.fst θ) r)
    (hl.map₂_add_smul_left (a' := m) (b' := m') (f' := g) (g' := g') η η' (Prod.snd θ) r)

/-- The module modification `(1, 0)`: the identity in the first copy and zero in the second. -/
def cut {F G : ModuleTwoFunctor (module MC) (module MC)} (θ : F ⟶ G) : θ ⟶ θ :=
  have := hl.toLocallyLinear
  have := locallyLinear (k := k) (C := C)
  have := isLinear hl
  let o : θ ⟶ θ := 𝟙 θ
  let z : θ ⟶ θ := ModuleTwoFunctor.zeroModification k
  ⟨⟨⟨fun m => (Prod.fst (o.1.as.app m), Prod.snd (z.1.as.app m)), fun f => Prod.ext
      (congrArg Prod.fst (o.1.as.naturality f) :) (congrArg Prod.snd (z.1.as.naturality f) :)⟩⟩,
    fun c m => Prod.ext (congrArg Prod.fst (o.2 c m) :) (congrArg Prod.snd (z.2 c m) :)⟩

/-- The module modification `(1, 0)` is idempotent. -/
theorem cut_comp_cut {F G : ModuleTwoFunctor (module MC) (module MC)} (θ : F ⟶ G) :
    cut hl θ ≫ cut hl θ = cut hl θ :=
  ModuleTwoFunctor.modification_ext fun m =>
    let X : C := F.obj m
    let Y : C := G.obj m
    Prod.ext (Category.id_comp (obj := X ⟶ Y) _) (Limits.zero_comp (C := X ⟶ Y))

include hl in
/-- Not all idempotent 2-morphisms split in the dual of the doubled regular module: a splitting of
`(1, 0)` on an identity would pass through a 1-morphism that is zero by its second copy. -/
theorem not_isIdempotentComplete (hC : ∃ m : C, ¬ Limits.IsZero (𝟙 m)) :
    ¬ ∀ F G : LinearModuleEnd k (module MC), IsIdempotentComplete (F ⟶ G) := by
  intro h
  obtain ⟨m, hm⟩ := hC
  let E := LinearModuleEnd.unit k (module MC)
  obtain ⟨θ, i, p, hip, hpi⟩ := (h E E).idempotents_split (𝟙 E)
    (InducedBicategory.mkHom₂ (cut hl _)) (InducedBicategory.hom₂_ext (cut_comp_cut hl _))
  let t : m ⟶ m := θ.hom.trans.app m
  let i' : Cell t (𝟙 m) := i.hom.1.as.app m
  let p' : Cell (𝟙 m) t := p.hom.1.as.app m
  have h₁ : i'.2 ≫ p'.2 = 𝟙 t := congrArg (fun Γ => Prod.snd (Γ.hom.1.as.app m)) hip
  have h₂ : p'.1 ≫ i'.1 = 𝟙 (𝟙 m) := congrArg (fun Γ => Prod.fst (Γ.hom.1.as.app m)) hpi
  have h₃ : p'.2 ≫ i'.2 = 0 := congrArg (fun Γ => Prod.snd (Γ.hom.1.as.app m)) hpi
  have ht : 𝟙 t = 0 := by
    rw [← Category.id_comp (𝟙 t), ← h₁, Category.assoc, reassoc_of% h₃, Limits.zero_comp,
      Limits.comp_zero]
  exact hm ((Limits.IsZero.iff_id_eq_zero _).2 (by
    rw [← h₂, ← Category.id_comp i'.1, ht, Limits.zero_comp, Limits.comp_zero]))

end Linear

end Doubled

end Checks
