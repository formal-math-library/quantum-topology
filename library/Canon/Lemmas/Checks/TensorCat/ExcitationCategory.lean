/-
The boundary excitations with their fusion form a monoidal category.
-/
import Canon.Lemmas.Checks.BulkFusion
import Canon.Lemmas.TensorCat.BoundaryStrip.FusionEquivalence
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The monoidal category of boundary excitations

The excitations on the boundary of a Levin–Wen model form a linear monoidal category with fusion as
tensor product and the vacuum as unit object. `TensorCat.BoundaryExcitation.FusionEquivalence`
describes the monoidal equivalences onto this category by pairings of states, without a choice of
products.

## Main definitions

* `Checks.ExcitationCategory.FusionProduct`: a monoidal structure whose tensor product is fusion.

## Main results

* `Checks.ExcitationCategory.exists_fusionProduct`: there is one for a semisimple boundary.
* `Checks.ExcitationCategory.FusionProduct.exists_equiv_eq_iff`: an equivalence onto the excitations
  belongs to a `FusionEquivalence` exactly when it is linear and monoidal.
-/

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat
open TensorCat.BoundaryExcitation Checks.BulkFusion

namespace Checks.ExcitationCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

section Linear

/-- The linear maps of the states that commute with the changes of labels and with the strips. -/
def homSubmodule (E F : BoundaryExcitation k C M) :
    Submodule k (∀ a b, E.obj a b →ₗ[k] F.obj a b) where
  carrier := {φ | (∀ (a a' b : M) (f : a' ⟶ a) (x : E.obj a b),
      φ a' b (E.mapLeft b f x) = F.mapLeft b f (φ a b x)) ∧
    (∀ (a b b' : M) (f : b ⟶ b') (x : E.obj a b),
      φ a b' (E.mapRight a f x) = F.mapRight a f (φ a b x)) ∧
    ∀ (z : C) (a b : M) (x : E.obj a b), φ _ _ (E.strip z a b x) = F.strip z a b (φ a b x)}
  add_mem' h h' := by
    refine ⟨fun a a' b f x => ?_, fun a b b' f x => ?_, fun z a b x => ?_⟩
    · simp [h.1, h'.1]
    · simp [h.2.1, h'.2.1]
    · simp [h.2.2, h'.2.2]
  zero_mem' := by simp
  smul_mem' r _ h := by
    refine ⟨fun a a' b f x => ?_, fun a b b' f x => ?_, fun z a b x => ?_⟩
    · simp [h.1]
    · simp [h.2.1]
    · simp [h.2.2]

/-- These are the morphisms of excitations. -/
def homEquiv (E F : BoundaryExcitation k C M) : (E ⟶ F) ≃ homSubmodule E F where
  toFun f := ⟨f.app, fun _ _ b g x => f.mapLeft_app b g x, fun a _ _ g x => f.mapRight_app a g x,
    f.strip_app⟩
  invFun φ := ⟨φ.1, fun b g x => φ.2.1 _ _ b g x, fun a _ _ g x => φ.2.2.1 a _ _ g x, φ.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Morphisms of excitations are added on the states. -/
@[implicit_reducible]
def preadditive : Preadditive (BoundaryExcitation k C M) where
  homGroup E F := (homEquiv E F).addCommGroup
  add_comp _ _ _ f f' g := Hom.ext (funext₂ fun a b => LinearMap.ext fun x =>
    map_add (g.app a b) (f.app a b x) (f'.app a b x))
  comp_add _ _ _ _ _ _ := rfl

attribute [local instance] preadditive

/-- They are multiplied by scalars on the states. -/
@[implicit_reducible]
def linear : Linear k (BoundaryExcitation k C M) where
  homModule E F := (homEquiv E F).module k
  smul_comp _ _ _ r f g := Hom.ext (funext₂ fun a b => LinearMap.ext fun x =>
    map_smul (g.app a b) r (f.app a b x))
  comp_smul _ _ _ _ _ _ := rfl

end Linear

attribute [local instance] preadditive linear

section Identity

variable {T : BoundaryExcitation k C M ⥤ BoundaryExcitation k C M} (i : T ≅ 𝟭 _)
  {E F : BoundaryExcitation k C M} (f : E ⟶ F) (a b : M)

/-- An isomorphism with the identity functor is natural on the states. -/
theorem app_hom_app (x : (T.obj E).obj a b) :
    f.app a b ((i.hom.app E).app a b x) = (i.hom.app F).app a b ((T.map f).app a b x) :=
  congrArg (fun t => Hom.app t a b x) (i.hom.naturality f).symm

/-- So is its inverse. -/
theorem map_app_inv_app (x : E.obj a b) :
    (T.map f).app a b ((i.inv.app E).app a b x) = (i.inv.app F).app a b (f.app a b x) :=
  congrArg (fun t => Hom.app t a b x) (i.inv.naturality f).symm

end Identity

section Fusion

/-- A fusion of two excitations is one of isomorphic excitations. -/
def fusionCongr {E E' E'' F F' F'' : BoundaryExcitation k C M} (P : Fusion E E' E'') (i : E ≅ F)
    (i' : E' ≅ F') (i'' : E'' ≅ F'') : Fusion F F' F'' where
  pairing a b c := ((P.pairing a b c).compl₁₂ (i.inv.app b c) (i'.inv.app a b)).compr₂
    (i''.hom.app a c)
  pairing_mapLeft b c f x y := by simp [i'.inv.mapLeft_app, P.pairing_mapLeft, i''.hom.mapLeft_app]
  pairing_mapRight a b {_ _} f x y := by
    simp [i.inv.mapRight_app, P.pairing_mapRight, i''.hom.mapRight_app]
  balanced a {_ _} c f x y := by simp [i'.inv.mapRight_app, P.balanced, i.inv.mapLeft_app]
  pairing_strip z a b c x y := by
    simp [i.inv.strip_app, i'.inv.strip_app, P.pairing_strip, i''.hom.strip_app]
  universal a c N ν hν := by
    obtain ⟨h, hh, hu⟩ := P.universal a c N
      (fun b => (ν b).compl₁₂ (i.hom.app b c) (i'.hom.app a b)) fun b b' f x y => by
        simp [i'.hom.mapRight_app, i.hom.mapLeft_app, hν]
    refine ⟨h ∘ₗ i''.inv.app a c, fun b x y => ?_, fun g hg => LinearMap.ext fun t => ?_⟩
    · simp [inv_app_hom_app, hom_app_inv_app, hh]
    · have := hu (g ∘ₗ i''.hom.app a c) fun b x y => by
        simpa [inv_app_hom_app] using hg b (i.hom.app b c x) (i'.hom.app a b y)
      rw [← this, LinearMap.comp_apply, LinearMap.comp_apply, hom_app_inv_app]

variable [Fact (∀ (x : C) (a b : M), IsLinearMap k fun e : a ⟶ b => x ⊴ₗ e)] [IsLocallyFinite k M]
  [MonoidalCategory (BoundaryExcitation k C M)]

variable (k C M) in
/-- The tensor product of the excitations is **fusion**: joined states are universal, morphisms act
on them in each factor, triple products are regrouped, and the unit object is the vacuum, whose
states are joined as changes of labels. -/
structure FusionProduct where
  /-- Two neighbouring states joined. -/
  fusion (E F : BoundaryExcitation k C M) : Fusion E F (E ⊗ F)
  /-- The unit object is the vacuum. -/
  unitIso : 𝟙_ (BoundaryExcitation k C M) ≅ vacuum k C M
  tensorHom_pairing {E E' F F' : BoundaryExcitation k C M} (f : E ⟶ E') (g : F ⟶ F') (a b c : M)
    (x : E.obj b c) (y : F.obj a b) : (f ⊗ₘ g).app a c ((fusion E F).pairing a b c x y) =
      (fusion E' F').pairing a b c (f.app b c x) (g.app a b y)
  associator_pairing (E F G : BoundaryExcitation k C M) (a b c d : M) (x : E.obj c d)
    (y : F.obj b c) (z : G.obj a b) : (α_ E F G).hom.app a d
        ((fusion (E ⊗ F) G).pairing a b d ((fusion E F).pairing b c d x y) z) =
      (fusion E (F ⊗ G)).pairing a c d x ((fusion F G).pairing a b c y z)
  leftUnitor_pairing (F : BoundaryExcitation k C M) (a b c : M)
    (x : (𝟙_ (BoundaryExcitation k C M)).obj b c) (y : F.obj a b) :
    (λ_ F).hom.app a c ((fusion (𝟙_ _) F).pairing a b c x y) =
      F.mapRight a (unitIso.hom.app b c x) y
  rightUnitor_pairing (E : BoundaryExcitation k C M) (a b c : M) (x : E.obj b c)
    (y : (𝟙_ (BoundaryExcitation k C M)).obj a b) :
    (ρ_ E).hom.app a c ((fusion E (𝟙_ _)).pairing a b c x y) =
      E.mapLeft c (unitIso.hom.app a b y) x

namespace FusionProduct

/-- The fusion of the excitations, read off a description of them by themselves whose functor is
isomorphic to the identity. -/
def ofIso (Φ : FusionEquivalence (k := k) (C := C) (M := M) (BoundaryExcitation k C M))
    (i : Φ.equiv.functor ≅ 𝟭 _) : FusionProduct k C M where
  fusion E F := fusionCongr (Φ.fusion E F) (i.app E) (i.app F) (i.app (E ⊗ F))
  unitIso := (i.app (𝟙_ _)).symm ≪≫ Φ.unitIso
  tensorHom_pairing {E E' F F'} f g a b c x y := by
    refine (app_hom_app i _ _ _ _).trans (congrArg ((i.hom.app _).app a c) ?_)
    refine (Φ.fusion_natural f g a b c _ _).trans ?_
    exact congrArg₂ (fun s t => (Φ.fusion E' F').pairing a b c s t) (map_app_inv_app i f _ _ _)
      (map_app_inv_app i g _ _ _)
  associator_pairing E F G a b c d x y z := by
    refine (app_hom_app i _ _ _ _).trans (congrArg ((i.hom.app _).app a d) ?_)
    refine (congrArg (fun t => (Φ.equiv.functor.map (α_ E F G).hom).app a d
      ((Φ.fusion (E ⊗ F) G).pairing a b d t _)) (inv_app_hom_app (i.app (E ⊗ F)) b d _)).trans ?_
    refine (Φ.fusion_assoc E F G a b c d _ _ _).trans ?_
    exact congrArg (fun t => (Φ.fusion E (F ⊗ G)).pairing a c d _ t)
      (inv_app_hom_app (i.app (F ⊗ G)) a c _).symm
  leftUnitor_pairing F a b c x y := by
    refine (app_hom_app i _ _ _ _).trans ?_
    refine (congrArg ((i.hom.app F).app a c) (Φ.unit_fusion F a b c _ _)).trans ?_
    refine ((i.hom.app F).mapRight_app a _ _).trans ?_
    exact congrArg (fun t => F.mapRight a _ t) (hom_app_inv_app (i.app F) a b y)
  rightUnitor_pairing E a b c x y := by
    refine (app_hom_app i _ _ _ _).trans ?_
    refine (congrArg ((i.hom.app E).app a c) (Φ.fusion_unit E a b c _ _)).trans ?_
    refine ((i.hom.app E).mapLeft_app c _ _).trans ?_
    exact congrArg (fun t => E.mapLeft c _ t) (hom_app_inv_app (i.app E) b c x)

variable (S : FusionProduct k C M)

/-- The identity functor, as an equivalence onto the excitations with their fusion. -/
def refl : FusionEquivalence (k := k) (C := C) (M := M) (BoundaryExcitation k C M) where
  equiv := CategoryTheory.Equivalence.refl
  fusion := S.fusion
  unitIso := S.unitIso
  map_add_smul _ _ _ _ _ _ := rfl
  fusion_natural := S.tensorHom_pairing
  fusion_assoc := S.associator_pairing
  unit_fusion := S.leftUnitor_pairing
  fusion_unit := S.rightUnitor_pairing

include S in
/-- **Equivalences onto the excitations with fusion are linear monoidal equivalences**: an
equivalence of categories onto the excitations belongs to a `FusionEquivalence` exactly when its
functor is linear and monoidal. -/
theorem exists_equiv_eq_iff {D : Type*} [Category D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] (e : D ≌ BoundaryExcitation k C M) :
    (∃ Φ : FusionEquivalence D, Φ.equiv = e) ↔
      (e.functor.Additive ∧ e.functor.Linear k) ∧ Nonempty e.functor.Monoidal := by
  constructor
  · rintro ⟨Φ, rfl⟩
    have h {X Y : D} (f g : X ⟶ Y) (r : k) : Φ.equiv.functor.map (r • f + g) =
        r • Φ.equiv.functor.map f + Φ.equiv.functor.map g :=
      comparison_add_smul Φ S.refl f g r
    exact ⟨⟨⟨fun {X Y f g} => by simpa using h f g 1⟩, ⟨fun {X Y} f r => by simpa using h f 0 r⟩⟩,
      ⟨(comparisonCore Φ S.refl).toMonoidal⟩⟩
  · rintro ⟨⟨_, _⟩, ⟨_⟩⟩
    exact ⟨{ pullBack S.refl e.functor with equiv := e }, rfl⟩

end FusionProduct

end Fusion

variable (k C M) in
/-- **The excitations on a semisimple boundary form a monoidal category** with fusion as tensor
product. -/
theorem exists_fusionProduct [Preadditive C] [Linear k C] [ActionLinear k C M] [IsAlgClosed k]
    [RightRigidCategory C] [IsFiniteAbelian k M] [IsSemisimple M] :
    ∃ _ : MonoidalCategory (BoundaryExcitation k C M), Nonempty (FusionProduct k C M) := by
  obtain ⟨Ψ⟩ := BoundaryStrip.nonempty_fusionEquivalence (k := k) (C := C) (M := M)
  let _ : MonoidalCategory (BoundaryExcitation k C M) := Monoidal.transport Ψ.equiv
  let _ : Ψ.equiv.inverse.Monoidal :=
    inferInstanceAs (Monoidal.equivalenceTransported Ψ.equiv).inverse.Monoidal
  have h {X Y} (f g : X ⟶ Y) (r : k) : Ψ.equiv.functor.map (r • f + g) =
      r • Ψ.equiv.functor.map f + Ψ.equiv.functor.map g :=
    Hom.ext (funext₂ fun a b => LinearMap.ext fun x => Ψ.map_add_smul f g r a b x)
  have : Ψ.equiv.functor.Additive := ⟨fun {X Y f g} => by simpa using h f g 1⟩
  have : Ψ.equiv.functor.Linear k := ⟨fun {X Y} f r => by simpa using h f 0 r⟩
  have : Ψ.equiv.inverse.Linear k := inferInstance
  exact ⟨_, ⟨.ofIso (pullBack Ψ Ψ.equiv.inverse) Ψ.equiv.counitIso⟩⟩

end Checks.ExcitationCategory
