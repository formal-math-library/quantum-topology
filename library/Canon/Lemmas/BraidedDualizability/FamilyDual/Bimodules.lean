/-
Bimodule categories of families of vector spaces given by maps of index types.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.Families
import Canon.PrTensor.Bimodule

/-!
# Bimodules of families along maps of index types

For maps `a : S → A` and `b : S → B` the families indexed by `S` are a bimodule category over
those indexed by `A` and by `B`, acting through restriction along `a` and `b`.

* `FamilyDual.famBimod a b`: this bimodule category.
* `FamilyDual.famBimodRight a`, `FamilyDual.famBimodLeft b`: the variants in which the vector
  spaces act on the right, respectively on the left, degreewise.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor
open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B S : Type u}

attribute [local instance] famPreadditive famLinear

/-- Families act on the left through restriction along `a`. -/
@[instance_reducible]
def leftActionAlong (a : S → A) : MonoidalLeftAction (Fam k A) (Fam k S) where
  actionObj c m s := c (a s) ⊗ m s
  actionHomLeft f m s := f (a s) ▷ m s
  actionHomRight c _ _ g s := c (a s) ◁ g s
  actionHom f g s := f (a s) ⊗ₘ g s
  actionAssocIso c c' m := isoMk fun s => α_ (c (a s)) (c' (a s)) (m s)
  actionUnitIso m := isoMk fun s => λ_ (m s)
  actionHom_def f g := funext fun s => tensorHom_def (f (a s)) (g s)

/-- Families act on the right through restriction along `b`. -/
@[instance_reducible]
def rightActionAlong (b : S → B) : MonoidalRightAction (Fam k B) (Fam k S) where
  actionObj m c s := m s ⊗ c (b s)
  actionHomLeft g c s := g s ▷ c (b s)
  actionHomRight m _ _ f s := m s ◁ f (b s)
  actionHom g f s := g s ⊗ₘ f (b s)
  actionAssocIso m c c' := isoMk fun s => (α_ (m s) (c (b s)) (c' (b s))).symm
  actionUnitIso m := isoMk fun s => ρ_ (m s)
  actionHom_def g f := funext fun s => tensorHom_def (g s) (f (b s))

/-- Vector spaces act on the left in every degree. -/
@[instance_reducible]
def leftActionConst (k : Type u) [Field k] (S : Type u) :
    MonoidalLeftAction (ModuleCat.{u} k) (Fam k S) where
  actionObj c m s := c ⊗ m s
  actionHomLeft f m s := f ▷ m s
  actionHomRight c _ _ g s := c ◁ g s
  actionHom f g s := f ⊗ₘ g s
  actionAssocIso c c' m := isoMk fun s => α_ c c' (m s)
  actionUnitIso m := isoMk fun s => λ_ (m s)
  actionHom_def f g := funext fun s => tensorHom_def f (g s)

/-- Vector spaces act on the right in every degree. -/
@[instance_reducible]
def rightActionConst (k : Type u) [Field k] (S : Type u) :
    MonoidalRightAction (ModuleCat.{u} k) (Fam k S) where
  actionObj m c s := m s ⊗ c
  actionHomLeft g c s := g s ▷ c
  actionHomRight m _ _ f s := m s ◁ f
  actionHom g f s := g s ⊗ₘ f
  actionAssocIso m c c' := isoMk fun s => (α_ (m s) c c').symm
  actionUnitIso m := isoMk fun s => ρ_ (m s)
  actionHom_def g f := funext fun s => tensorHom_def (g s) f

/-- The left action along `a` is cocontinuous linear in each variable. -/
theorem leftActionAlong_bilinear (a : S → A) :
    letI := leftActionAlong (k := k) a
    IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction (Fam k A) (Fam k S)) :=
  ⟨fun c => isCocontinuousLinear_of_eval fun s =>
      (isCocontinuousLinear_comp_tensorLeft (isCocontinuousLinear_eval s) (c (a s))).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _)),
    fun m => isCocontinuousLinear_of_eval fun s =>
      (isCocontinuousLinear_comp_tensorRight (isCocontinuousLinear_eval (a s)) (m s)).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _))⟩

/-- The right action along `b` is cocontinuous linear in each variable. -/
theorem rightActionAlong_bilinear (b : S → B) :
    letI := rightActionAlong (k := k) b
    IsCocontinuousBilinear k (MonoidalRightAction.curriedAction (Fam k B) (Fam k S)) :=
  ⟨fun c => isCocontinuousLinear_of_eval fun s =>
      (isCocontinuousLinear_comp_tensorRight (isCocontinuousLinear_eval s) (c (b s))).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _)),
    fun m => isCocontinuousLinear_of_eval fun s =>
      (isCocontinuousLinear_comp_tensorLeft (isCocontinuousLinear_eval (b s)) (m s)).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _))⟩

/-- The left action of vector spaces is cocontinuous linear in each variable. -/
theorem leftActionConst_bilinear :
    letI := leftActionConst k S
    IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction (ModuleCat.{u} k) (Fam k S)) :=
  ⟨fun c => isCocontinuousLinear_of_eval fun s =>
      (isCocontinuousLinear_comp_tensorLeft (isCocontinuousLinear_eval s) c).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _)),
    fun m => isCocontinuousLinear_of_eval fun s =>
      (isCocontinuousLinear_comp_tensorRight (isCocontinuousLinear_id k) (m s)).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _))⟩

/-- The right action of vector spaces is cocontinuous linear in each variable. -/
theorem rightActionConst_bilinear :
    letI := rightActionConst k S
    IsCocontinuousBilinear k (MonoidalRightAction.curriedAction (ModuleCat.{u} k) (Fam k S)) :=
  ⟨fun c => isCocontinuousLinear_of_eval fun s =>
      (isCocontinuousLinear_comp_tensorRight (isCocontinuousLinear_eval s) c).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _)),
    fun m => isCocontinuousLinear_of_eval fun s =>
      (isCocontinuousLinear_comp_tensorLeft (isCocontinuousLinear_id k) (m s)).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _))⟩

/-- The middle associator of the actions is the associator in every degree. -/
@[instance_reducible]
def bimoduleAlong (a : S → A) (b : S → B) :
    letI := leftActionAlong (k := k) a
    letI := rightActionAlong (k := k) b
    TensorCat.BimoduleCategory (Fam k A) (Fam k B) (Fam k S) :=
  letI := leftActionAlong (k := k) a
  letI := rightActionAlong (k := k) b
  { middleAssocIso := fun c m d => isoMk fun s => α_ (c (a s)) (m s) (d (b s))
    middleAssocIso_hom_naturality := fun f g h => funext fun s =>
      associator_naturality (f (a s)) (g s) (h (b s))
    pentagon_left := fun c c' m d => funext fun s =>
      TensorCat.BimoduleCategory.pentagon_left (D := ModuleCat.{u} k)
        (c (a s)) (c' (a s)) (m s) (d (b s))
    pentagon_right := fun c m d d' => funext fun s =>
      TensorCat.BimoduleCategory.pentagon_right (C := ModuleCat.{u} k)
        (c (a s)) (m s) (d (b s)) (d' (b s))
    triangle_left := fun m d => funext fun s =>
      TensorCat.BimoduleCategory.triangle_left (C := ModuleCat.{u} k) (m s) (d (b s))
    triangle_right := fun c m => funext fun s =>
      TensorCat.BimoduleCategory.triangle_right (D := ModuleCat.{u} k) (c (a s)) (m s) }

/-- The families indexed by `S` as a bimodule category along `a` and `b`. -/
noncomputable def famBimod (a : S → A) (b : S → B) :
    BimodCatB (famTens k A) (famTens k B) where
  carrier := Fam k S
  leftAction := leftActionAlong a
  rightAction := rightActionAlong b
  bimodule := bimoduleAlong a b
  isLocallyPresentable := isLocallyPresentable_fam
  leftAction_bilinear := leftActionAlong_bilinear a
  rightAction_bilinear := rightActionAlong_bilinear b

/-- The middle associator of the actions is the associator in every degree. -/
@[instance_reducible]
def bimoduleAlongConst (a : S → A) :
    letI := leftActionAlong (k := k) a
    letI := rightActionConst k S
    TensorCat.BimoduleCategory (Fam k A) (ModuleCat.{u} k) (Fam k S) :=
  letI := leftActionAlong (k := k) a
  letI := rightActionConst k S
  { middleAssocIso := fun c m d => isoMk fun s => α_ (c (a s)) (m s) d
    middleAssocIso_hom_naturality := fun f g h => funext fun s =>
      associator_naturality (f (a s)) (g s) h
    pentagon_left := fun c c' m d => funext fun s =>
      TensorCat.BimoduleCategory.pentagon_left (D := ModuleCat.{u} k)
        (c (a s)) (c' (a s)) (m s) d
    pentagon_right := fun c m d d' => funext fun s =>
      TensorCat.BimoduleCategory.pentagon_right (C := ModuleCat.{u} k) (c (a s)) (m s) d d'
    triangle_left := fun m d => funext fun s =>
      TensorCat.BimoduleCategory.triangle_left (C := ModuleCat.{u} k) (m s) d
    triangle_right := fun c m => funext fun s =>
      TensorCat.BimoduleCategory.triangle_right (D := ModuleCat.{u} k) (c (a s)) (m s) }

/-- The families indexed by `S` as a bimodule category along `a` and over vector spaces. -/
noncomputable def famBimodRight (a : S → A) :
    BimodCatB (famTens k A) (BrTensCat.vect k).toTensCat where
  carrier := Fam k S
  leftAction := leftActionAlong a
  rightAction := rightActionConst k S
  bimodule := bimoduleAlongConst a
  isLocallyPresentable := isLocallyPresentable_fam
  leftAction_bilinear := leftActionAlong_bilinear a
  rightAction_bilinear := rightActionConst_bilinear

/-- The middle associator of the actions is the associator in every degree. -/
@[instance_reducible]
def bimoduleConstAlong (b : S → B) :
    letI := leftActionConst k S
    letI := rightActionAlong (k := k) b
    TensorCat.BimoduleCategory (ModuleCat.{u} k) (Fam k B) (Fam k S) :=
  letI := leftActionConst k S
  letI := rightActionAlong (k := k) b
  { middleAssocIso := fun c m d => isoMk fun s => α_ c (m s) (d (b s))
    middleAssocIso_hom_naturality := fun f g h => funext fun s =>
      associator_naturality f (g s) (h (b s))
    pentagon_left := fun c c' m d => funext fun s =>
      TensorCat.BimoduleCategory.pentagon_left (D := ModuleCat.{u} k) c c' (m s) (d (b s))
    pentagon_right := fun c m d d' => funext fun s =>
      TensorCat.BimoduleCategory.pentagon_right (C := ModuleCat.{u} k) c (m s) (d (b s))
        (d' (b s))
    triangle_left := fun m d => funext fun s =>
      TensorCat.BimoduleCategory.triangle_left (C := ModuleCat.{u} k) (m s) (d (b s))
    triangle_right := fun c m => funext fun s =>
      TensorCat.BimoduleCategory.triangle_right (D := ModuleCat.{u} k) c (m s) }

/-- The families indexed by `S` as a bimodule category over vector spaces and along `b`. -/
noncomputable def famBimodLeft (b : S → B) :
    BimodCatB (BrTensCat.vect k).toTensCat (famTens k B) where
  carrier := Fam k S
  leftAction := leftActionConst k S
  rightAction := rightActionAlong b
  bimodule := bimoduleConstAlong b
  isLocallyPresentable := isLocallyPresentable_fam
  leftAction_bilinear := leftActionConst_bilinear
  rightAction_bilinear := rightActionAlong_bilinear b

end BraidedDualizability.FamilyDual
