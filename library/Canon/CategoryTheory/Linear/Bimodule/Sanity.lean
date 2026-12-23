/-
Tests for bimodules over a linear category.
-/
import Canon.CategoryTheory.Linear.Bimodule
import Canon.Lemmas.CategoryTheory.Linear.BimoduleFunctor
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for bimodules over a linear category

A category is a bimodule over itself.  Over a one-object category the ground ring, acted on
through two monoid homomorphisms from the algebra, is a bimodule when both are linear, and not
when one of them is only homogeneous or only additive, on either side.  In Mathlib's terms, a
bimodule is a functor that is linear in each variable.
-/

noncomputable section

namespace CategoryTheory.BimoduleSanity

/-- The category with one object and the algebra `A` as endomorphisms. -/
structure Endo (A : Type) : Type where

variable (k : Type) [CommRing k] (A : Type) [Ring A] [Algebra k A]

instance : Category (Endo A) where
  Hom _ _ := A
  id _ := (1 : A)
  comp f g := (g * f : A)
  id_comp f := mul_one f
  comp_id f := one_mul f
  assoc f g h := (mul_assoc h g f).symm

instance (X Y : Endo A) : AddCommGroup (X ⟶ Y) := inferInstanceAs (AddCommGroup A)

instance : Preadditive (Endo A) where
  homGroup _ _ := inferInstance
  add_comp _ _ _ f g h := mul_add h f g
  comp_add _ _ _ f g h := add_mul g h f

instance (X Y : Endo A) : Module k (X ⟶ Y) := inferInstanceAs (Module k A)

instance : Linear k (Endo A) where
  homModule _ _ := inferInstance
  smul_comp _ _ _ r f g := mul_smul_comm r g f
  comp_smul _ _ _ f r g := smul_mul_assoc r g f



variable {k A}

/-- The module `k` over `Endo A`, acted on through `l` on the left and through `r` on the right. -/
def scalar (l r : A →* k) : Endo A ⥤ (Endo A)ᵒᵖ ⥤ ModuleCat.{0} k where
  obj _ :=
    { obj := fun _ => ModuleCat.of k k
      map := fun a => ModuleCat.ofHom (LinearMap.lsmul k k (r a.unop))
      map_id := fun _ => ModuleCat.hom_ext (LinearMap.ext fun (v : k) =>
        show r 1 * v = v by rw [map_one, one_mul])
      map_comp := fun {X Y Z} a b => ModuleCat.hom_ext (LinearMap.ext fun (v : k) =>
        show r ((show A from a.unop) * (show A from b.unop)) * v = _ * (_ * v) by
          rw [map_mul]; ring) }
  map a :=
    { app := fun _ => ModuleCat.ofHom (LinearMap.lsmul k k (l a))
      naturality := fun _ _ b => ModuleCat.hom_ext (LinearMap.ext fun (v : k) =>
        mul_left_comm _ _ v) }
  map_id _ := NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun (v : k) =>
    show l 1 * v = v by rw [map_one, one_mul]))
  map_comp a b := NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun (v : k) =>
    show l ((show A from b) * (show A from a)) * v = _ * (_ * v) by rw [map_mul]; ring))

/-- An algebra is a bimodule over itself. -/
theorem isBimodule_self : Linear.IsBimodule k (linearYoneda k (Endo A)) := inferInstance

/-- With linear actions the ground ring is a bimodule. -/
theorem isBimodule_scalar (l r : A →ₐ[k] k) :
    Linear.IsBimodule k (scalar (l : A →* k) (r : A →* k)) where
  map_add f g := ModuleCat.hom_ext (LinearMap.ext fun (v : k) =>
    show l ((show A from f) + (show A from g)) * v = l f * v + l g * v by rw [map_add, add_mul])
  map_smul c f := ModuleCat.hom_ext (LinearMap.ext fun (v : k) =>
    show l (c • (show A from f)) * v = c * (l f * v) by rw [map_smul, smul_eq_mul, mul_assoc])
  map_op_add f g := ModuleCat.hom_ext (LinearMap.ext fun (v : k) =>
    show r ((show A from f) + (show A from g)) * v = r f * v + r g * v by rw [map_add, add_mul])
  map_op_smul c f := ModuleCat.hom_ext (LinearMap.ext fun (v : k) =>
    show r (c • (show A from f)) * v = c * (r f * v) by rw [map_smul, smul_eq_mul, mul_assoc])

/-- The product of the two coordinates, homogeneous over the field with two elements. -/
def coordProd : ZMod 2 × ZMod 2 →* ZMod 2 where
  toFun a := a.1 * a.2
  map_one' := one_mul 1
  map_mul' a b := mul_mul_mul_comm _ _ _ _

/-- Complex conjugation, additive and not homogeneous. -/
def conjHom : ℂ →* ℂ := (starRingEnd ℂ).toMonoidHom

/-- The two projections of `ℚ × ℚ` give such a bimodule. -/
theorem isBimodule_projections :
    Linear.IsBimodule ℚ (scalar (k := ℚ) ((AlgHom.fst ℚ ℚ ℚ : ℚ × ℚ →ₐ[ℚ] ℚ) : ℚ × ℚ →* ℚ)
      ((AlgHom.snd ℚ ℚ ℚ : ℚ × ℚ →ₐ[ℚ] ℚ) : ℚ × ℚ →* ℚ)) :=
  isBimodule_scalar _ _

/-- A left action that is not additive does not give a bimodule. -/
theorem not_isBimodule_left_product :
    ¬ Linear.IsBimodule (ZMod 2) (scalar coordProd (MonoidHom.fst (ZMod 2) (ZMod 2))) := fun h => by
  have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (h.map_add (X := ⟨⟩) (Y := ⟨⟩) (Y' := ⟨⟩) ((1, 0) : ZMod 2 × ZMod 2)
      ((0, 1) : ZMod 2 × ZMod 2))) (1 : ZMod 2)
  revert this
  show ¬ ((1 + 0 : ZMod 2) * (0 + 1)) * 1 = (1 * 0) * 1 + (0 * 1) * 1
  decide

/-- A right action that is not additive does not give a bimodule. -/
theorem not_isBimodule_right_product :
    ¬ Linear.IsBimodule (ZMod 2) (scalar (MonoidHom.fst (ZMod 2) (ZMod 2)) coordProd) := fun h => by
  have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (h.map_op_add (X := ⟨⟩) (X' := ⟨⟩) (Y := ⟨⟩) ((1, 0) : ZMod 2 × ZMod 2)
      ((0, 1) : ZMod 2 × ZMod 2))) (1 : ZMod 2)
  revert this
  show ¬ ((1 + 0 : ZMod 2) * (0 + 1)) * 1 = (1 * 0) * 1 + (0 * 1) * 1
  decide

/-- A left action that is not homogeneous does not give a bimodule. -/
theorem not_isBimodule_left_conj :
    ¬ Linear.IsBimodule ℂ (scalar conjHom (MonoidHom.id ℂ)) := fun h => by
  have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (h.map_smul (X := ⟨⟩) (Y := ⟨⟩) (Y' := ⟨⟩) Complex.I (1 : ℂ))) (1 : ℂ)
  revert this
  show ¬ (starRingEnd ℂ (Complex.I * 1)) * 1 = Complex.I * ((starRingEnd ℂ 1) * 1)
  simp [Complex.ext_iff]
  norm_num

/-- A right action that is not homogeneous does not give a bimodule. -/
theorem not_isBimodule_right_conj :
    ¬ Linear.IsBimodule ℂ (scalar (MonoidHom.id ℂ) conjHom) := fun h => by
  have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (h.map_op_smul (X := ⟨⟩) (X' := ⟨⟩) (Y := ⟨⟩) Complex.I (1 : ℂ))) (1 : ℂ)
  revert this
  show ¬ (starRingEnd ℂ (Complex.I * 1)) * 1 = Complex.I * ((starRingEnd ℂ 1) * 1)
  simp [Complex.ext_iff]
  norm_num

/-- A bimodule is exactly a functor that is additive and linear in the first variable with the
second fixed, and additive and homogeneous in the second with the first fixed, in the sense of
`Functor.Additive` and `Functor.Linear`. -/
theorem isBimodule_iff_functor_linear {R : Type} [CommRing R] {D : Type} [Category.{0} D]
    [Preadditive D] [Linear R D] (M : D ⥤ Dᵒᵖ ⥤ ModuleCat.{0} R) :
    Linear.IsBimodule R M ↔
      (∀ x : Dᵒᵖ, (M.flip.obj x).Additive ∧ (M.flip.obj x).Linear R) ∧
        ∀ y : D, (M.obj y).Additive ∧ ∀ (a b : D) (f : a ⟶ b) (r : R),
          (M.obj y).map (r • f).op = r • (M.obj y).map f.op :=
  Linear.isBimodule_iff_linear R M

end CategoryTheory.BimoduleSanity

end
