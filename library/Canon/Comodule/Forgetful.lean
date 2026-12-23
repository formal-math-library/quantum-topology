/-
The monoidal forgetful functor on finite-dimensional comodules and their symmetry.
-/
import Canon.Comodule.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The forgetful functor and the symmetry of finite-dimensional comodules

For a bialgebra `A` over a field the finite-dimensional comodules have a monoidal forgetful
functor to vector spaces. When the multiplication of `A` is commutative, so that they are the
representations of an affine monoid scheme, they are symmetric monoidal by the plain exchange of
tensor factors.

## Main definitions

* `FDComod.forgetModule`: the forgetful functor, linear and monoidal by identities.
* `FDComod.flip`: the exchange of two tensor factors as a map of comodules.
* `FDComod.symmetricCategory`: the symmetric monoidal structure given by `flip`.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u v

noncomputable section

namespace FDComod

section Forget

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The **forgetful functor** to vector spaces: the underlying space of a finite-dimensional
comodule and the underlying linear map of a map of comodules.

See more: standard notion (Deligne–Milne, Tannakian categories, 2.11) -/
@[simps obj]
def forgetModule : FDComod k A ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k M
  map f := ModuleCat.ofHom (Hom.toLinearMap f)

@[simp]
theorem forgetModule_map_hom {M N : FDComod k A} (f : M ⟶ N) :
    (forgetModule.map f).hom = Hom.toLinearMap f :=
  rfl

instance additive_forgetModule : (forgetModule (k := k) (A := A)).Additive where
instance linear_forgetModule : (forgetModule (k := k) (A := A)).Linear k where

end Forget

section Monoidal

open TensorProduct

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [Bialgebra k A]

/-- The forgetful functor is monoidal, by identities. -/
instance monoidalForgetModule : (forgetModule (k := k) (A := A)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _, μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left _ _ := rfl, μIso_hom_natural_right _ _ := rfl
      associativity := fun _ _ _ => ModuleCat.hom_ext (ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ => ModuleCat.hom_ext (ext' fun _ _ => rfl)
      right_unitality := fun _ => ModuleCat.hom_ext (ext' fun _ _ => rfl) }

end Monoidal

section Flip

variable {k : Type u} {A : Type v} [Field k] [CommSemiring A] [Bialgebra k A]

/-- The exchange of tensor factors commutes with the coactions when `A` is commutative. -/
theorem flip_coact (M N : FDComod k A) :
    (tensorObj N M).coact ∘ₗ (TensorProduct.comm k M N).toLinearMap =
      (TensorProduct.comm k M N).toLinearMap.rTensor A ∘ₗ (tensorObj M N).coact := by
  refine TensorProduct.ext' fun m n => ?_
  change mulTensor k N M A (N.coact n ⊗ₜ[k] M.coact m) =
    (TensorProduct.comm k M N).toLinearMap.rTensor A
      (mulTensor k M N A (M.coact m ⊗ₜ[k] N.coact n))
  generalize M.coact m = s
  generalize N.coact n = t
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x a =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y b => simp [mul_comm]
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hy, hy']
  | add x x' hx hx' => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hx']

/-- The exchange of the factors of a tensor product of comodules over a commutative bialgebra. -/
def flip (M N : FDComod k A) : M ⊗ N ⟶ N ⊗ M :=
  ofHom (M := tensorObj M N) (N := tensorObj N M) (TensorProduct.comm k M N).toLinearMap
    (flip_coact M N)

@[simp]
theorem toLinearMap_flip (M N : FDComod k A) :
    Hom.toLinearMap (flip M N) = (TensorProduct.comm k M N).toLinearMap :=
  rfl

/-- Exchanging twice does nothing. -/
theorem flip_flip (M N : FDComod k A) : flip M N ≫ flip N M = 𝟙 _ :=
  hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The exchange is natural in both factors. -/
theorem flip_natural {M M' N N' : FDComod k A} (f : M ⟶ M') (g : N ⟶ N') :
    (f ⊗ₘ g) ≫ flip M' N' = flip M N ≫ (g ⊗ₘ f) :=
  hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- Exchanging with a tensor product is exchanging with its two factors in turn. -/
theorem flip_hexagon_forward (M N P : FDComod k A) :
    (α_ M N P).hom ≫ flip M (N ⊗ P) ≫ (α_ N P M).hom =
      flip M N ▷ P ≫ (α_ N M P).hom ≫ N ◁ flip M P :=
  hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)

/-- Exchanging past a tensor product is exchanging past its two factors in turn. -/
theorem flip_hexagon_reverse (M N P : FDComod k A) :
    (α_ M N P).inv ≫ flip (M ⊗ N) P ≫ (α_ P M N).inv =
      M ◁ flip N P ≫ (α_ M P N).inv ≫ flip M P ▷ N :=
  hom_ext (TensorProduct.ext' fun x yz => by
    induction yz using TensorProduct.induction_on with
    | zero => simp
    | tmul y z => rfl
    | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb])

/-- The exchange of tensor factors makes the finite-dimensional comodules over a bialgebra with
commutative multiplication a symmetric monoidal category. -/
instance symmetricCategory : SymmetricCategory (FDComod k A) where
  braiding M N := ⟨flip M N, _, flip_flip M N, flip_flip N M⟩
  braiding_naturality_right _ _ _ _ := flip_natural (𝟙 _) _
  braiding_naturality_left f _ := flip_natural f (𝟙 _)
  hexagon_forward := flip_hexagon_forward
  hexagon_reverse := flip_hexagon_reverse
  symmetry := flip_flip

end Flip

end FDComod
