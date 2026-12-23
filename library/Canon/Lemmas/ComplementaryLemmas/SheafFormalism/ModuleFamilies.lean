import Canon.AlgebraicGeometry.Perverse.EquivariantSheaf
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Pi.Monoidal

/-!
# Families of modules as a sheaf formalism

Sheaves of `k`-modules on discrete spaces: `D(X)` is the category of families of `k`-modules indexed
by `X`, the inverse image is reindexing, and the direct image with compact supports is the direct sum
over the fibres. The inverse images are coherent.
-/

universe u

open CategoryTheory MonoidalCategory DirectSum

noncomputable section

namespace ComplementaryLemmas.ModuleFamilies

variable (k : Type u) [CommRing k]

/-- The `k`-modules in `Type u` and the linear maps, as a category with morphisms in `Type (u+1)`. -/
abbrev LargeModule : Type (u + 1) :=
  Monoidal.Transported (ULiftHom.equiv : ModuleCat.{u} k ≌ ULiftHom.{u + 1} (ModuleCat.{u} k))

variable {k}

/-- The underlying module. -/
def LargeModule.carrier (M : LargeModule k) : ModuleCat.{u} k := ULiftHom.objDown M

variable (k) in
/-- A module as an object of `LargeModule k`. -/
abbrev LargeModule.of (V : Type u) [AddCommGroup V] [Module k V] : LargeModule k :=
  ULiftHom.objUp (ModuleCat.of k V)

/-- A linear map as a morphism of `LargeModule k`. -/
def LargeModule.ofHom {M N : LargeModule k} (f : M.carrier →ₗ[k] N.carrier) : M ⟶ N :=
  ⟨ModuleCat.ofHom (X := M.carrier) (Y := N.carrier) f⟩

/-- The linear map of a morphism of `LargeModule k`. -/
def LargeModule.hom {M N : LargeModule k} (f : M ⟶ N) : M.carrier →ₗ[k] N.carrier :=
  f.down.hom

lemma LargeModule.hom_ext {M N : LargeModule k} {f g : M ⟶ N} 
    (h : LargeModule.hom f = LargeModule.hom g) : f = g :=
  ULift.ext _ _ (ModuleCat.hom_ext h)

/-- The inverse image of families of modules: reindexing. -/
def pull {X Y : Type u} (f : X ⟶ Y) : (Y → LargeModule k) ⥤ (X → LargeModule k) :=
  Functor.pi' fun x => Pi.eval (fun _ : Y => LargeModule k) (f x)

instance {X Y : Type u} (f : X ⟶ Y) : (pull (k := k) f).Monoidal :=
  inferInstanceAs (Functor.pi' fun x => Pi.eval (fun _ : Y => LargeModule k) (f x)).Monoidal

/-- The direct image with compact supports of families of modules: the direct sum over the
fibres. -/
def pushShriek {X Y : Type u} (f : X ⟶ Y) : (X → LargeModule k) ⥤ (Y → LargeModule k) where
  obj M y := LargeModule.of k (⨁ x : {x // f x = y}, (M x).carrier)
  map φ _ := LargeModule.ofHom (DirectSum.lmap fun x => LargeModule.hom (φ x.1))
  map_id _ := funext fun _ => LargeModule.hom_ext DirectSum.lmap_id
  map_comp _ _ := funext fun _ => LargeModule.hom_ext (DirectSum.lmap_comp _ _)

/-- The direct sum over a one-point index set. -/
def directSumUnique {ι : Type u} [Unique ι] (N : ι → Type u) [∀ i, AddCommMonoid (N i)]
    [∀ i, Module k (N i)] : (⨁ i, N i) ≃ₗ[k] N default :=
  letI : DecidableEq ι := Classical.decEq _
  LinearEquiv.ofLinearMap (DirectSum.component k ι N default) (DirectSum.lof k ι N default)
    (DirectSum.component_comp_lof_same k _)
    (LinearMap.ext fun v => DFinsupp.ext fun i => by
      obtain rfl := Unique.eq_default i
      exact DirectSum.lof_apply k _ _)

/-- The direct sum over the one-point fibre of the identity. -/
def pushShriekIdEquiv {X : Type u} (M : X → LargeModule k) (y : X) :
    (⨁ x : {x // (𝟙 X : X ⟶ X) x = y}, (M x).carrier) ≃ₗ[k] (M y).carrier :=
  letI : Unique {x // (𝟙 X : X ⟶ X) x = y} := ⟨⟨⟨y, rfl⟩⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩
  directSumUnique fun x : {x // (𝟙 X : X ⟶ X) x = y} => (M x).carrier

/-- The shift is the identity: only one degree is modelled. -/
def shift (X : Type u) : ShiftMkCore (X → LargeModule k) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := (Functor.leftUnitor _).symm
  assoc_hom_app _ _ _ _ := by simp
  zero_add_hom_app _ _ := by simp
  add_zero_hom_app _ _ := by simp

variable (k) in
/-- Sheaves of `k`-modules on discrete spaces. -/
def formalism : ShriekSheafFormalism.{u + 1} (Type u) where
  D X := X → LargeModule k
  hasShift X := hasShiftMk _ _ (shift X)
  pull f := pull f
  pushShriek f := pushShriek f
  pullId _ := Iso.refl _
  pullComp _ _ := Iso.refl _
  pushShriekId _ := NatIso.ofComponents (fun M => Pi.isoMk fun y =>
    { hom := LargeModule.ofHom (pushShriekIdEquiv M y).toLinearMap
      inv := LargeModule.ofHom (pushShriekIdEquiv M y).symm.toLinearMap
      hom_inv_id := LargeModule.hom_ext (pushShriekIdEquiv M y).symm_comp
      inv_hom_id := LargeModule.hom_ext (pushShriekIdEquiv M y).comp_symm }) fun _ => rfl

instance : ShriekSheafFormalism.IsCoherent (formalism k) where
  coherentPullback :=
    { pullComp_assoc := fun _ _ _ _ => rfl
      pullComp_id_left := fun _ _ => rfl
      pullComp_id_right := fun _ _ => rfl }

end ComplementaryLemmas.ModuleFamilies
