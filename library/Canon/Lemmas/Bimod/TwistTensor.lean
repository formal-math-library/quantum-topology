/-
A twist of bimodules defined by a half-braiding is compatible with the tensor product.
-/
import Canon.Lemmas.Bimod.Basic
import Canon.Lemmas.Bimod.TensorPi
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The twist of bimodules by a half-braiding and the tensor product

Let `A` be an algebra of a monoidal category, `z` an object with a half-braiding `c` and
`ι : z ⟶ A` a morphism. On an `A`-`A`-bimodule `M` the object `z` acts on the left and on the
right through `ι`; a twist of `M` is an endomorphism `t` of the bimodule `M` with
`t (z · m) = m · z`, where `z` is carried across `m` by the half-braiding:

`ι ▷ M ≫ actLeft ≫ t = c_M ≫ M ◁ ι ≫ actRight`.

When the left action of `z` is an epimorphism this equation determines `t`, and the twist of a
tensor product `M ⊗_A N` is the tensor product of the twists: on `z · m ⊗ n` both sides are
`m ⊗ n · z`, because `m · z ⊗ n = m ⊗ z · n` in the tensor product over `A` and the
half-braiding of `z` at `M ⊗ N` is the composite of those at `M` and at `N`.

## Main results

* `Bimod.twist_tensorBimod`: the statement for Mathlib's bimodules.
* `TensorCat.BimodCatB.twist_tensor`: the statement for a family of twists on the monoidal
  category `BimodCatB A`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Let `z` be an object with a half-braiding `c` and `ι : z ⟶ A` a morphism to an algebra.
If `tM`, `tN` and `t` are twists of the bimodules `M`, `N` and `M ⊗_A N`, and the left action
of `z` on `M ⊗_A N` is an epimorphism, then `t` is the tensor product of `tM` and `tN`. -/
theorem twist_tensorBimod {z : C} (c : HalfBraiding z) {A : Mon C} (ι : z ⟶ A.X)
    (M N : Bimod A A) (tM : M ⟶ M) (tN : N ⟶ N) (t : M.tensorBimod N ⟶ M.tensorBimod N)
    (hepi : Epi (ι ▷ (M.tensorBimod N).X ≫ (M.tensorBimod N).actLeft))
    (hM : ι ▷ M.X ≫ M.actLeft ≫ tM.hom = (c.β M.X).hom ≫ M.X ◁ ι ≫ M.actRight)
    (hN : ι ▷ N.X ≫ N.actLeft ≫ tN.hom = (c.β N.X).hom ≫ N.X ◁ ι ≫ N.actRight)
    (ht : ι ▷ (M.tensorBimod N).X ≫ (M.tensorBimod N).actLeft ≫ t.hom =
      (c.β (M.tensorBimod N).X).hom ≫ (M.tensorBimod N).X ◁ ι ≫ (M.tensorBimod N).actRight) :
    t = whiskerRight tM N ≫ whiskerLeft M tN := by
  refine Bimod.hom_ext _ _ ?_
  rw [← cancel_epi (ι ▷ (M.tensorBimod N).X ≫ (M.tensorBimod N).actLeft), Category.assoc, ht,
    ← cancel_epi (z ◁ tensorπ M N)]
  -- the twist of the tensor product on `z ⊗ (M ⊗ N)`
  have hl : z ◁ tensorπ M N ≫ (c.β (M.tensorBimod N).X).hom ≫
      (M.tensorBimod N).X ◁ ι ≫ (M.tensorBimod N).actRight =
      (c.β (M.X ⊗ N.X)).hom ≫ (M.X ⊗ N.X) ◁ ι ≫ (α_ _ _ _).hom ≫ M.X ◁ N.actRight ≫
        tensorπ M N := by
    rw [c.naturality_assoc, ← whisker_exchange_assoc, tensorπ_whiskerRight_actRight]
  -- the tensor product of the twists on `z ⊗ (M ⊗ N)`
  have hr : z ◁ tensorπ M N ≫ (ι ▷ (M.tensorBimod N).X ≫ (M.tensorBimod N).actLeft) ≫
      (whiskerRight tM N ≫ whiskerLeft M tN).hom =
      (α_ _ _ _).inv ≫ ((c.β M.X).hom ≫ M.X ◁ ι ≫ M.actRight) ▷ N.X ≫ M.X ◁ tN.hom ≫
        tensorπ M N := by
    rw [Category.assoc, whisker_exchange_assoc, whiskerLeft_tensorπ_actLeft_assoc]
    rw [show (whiskerRight tM N ≫ whiskerLeft M tN).hom =
      (whiskerRight tM N).hom ≫ (whiskerLeft M tN).hom from rfl]
    rw [tensorπ_whiskerRight_hom_assoc, tensorπ_whiskerLeft_hom, ← hM]
    simp only [comp_whiskerRight, Category.assoc]
    monoidal
  rw [hl, hr]
  -- the right action of `z` on `M` is its left action on `N`, in the tensor product over `A`
  have h1 : (M.X ◁ ι ≫ M.actRight) ▷ N.X ≫ M.X ◁ tN.hom ≫ tensorπ M N =
      (α_ _ _ _).hom ≫ M.X ◁ ((c.β N.X).hom ≫ N.X ◁ ι ≫ N.actRight) ≫ tensorπ M N := by
    rw [← hN, comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc, tensorπ_condition,
      tN.left_act_hom]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal
  rw [comp_whiskerRight, Category.assoc, h1, c.monoidal]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

end Bimod

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Let `z` be an object with a half-braiding `c` and `ι : z ⟶ A` a morphism to an algebra
such that the left action of `z` on every `A`-`A`-bimodule is an epimorphism. A family `T` of
twists of the bimodules, `T (z · m) = m · z`, is compatible with the tensor product over `A`:
`T (M ⊗ N) = T M ▷ N ≫ M ◁ T N`. -/
theorem BimodCatB.twist_tensor {z : C} (c : HalfBraiding z) (A : Mon C) (ι : z ⟶ A.X)
    (hepi : ∀ M : BimodCatB A, Epi (ι ▷ M.X ≫ M.actLeft))
    (T : ∀ M : BimodCatB A, M ⟶ M)
    (hT : ∀ M : BimodCatB A,
      ι ▷ M.X ≫ M.actLeft ≫ (T M).hom = (c.β M.X).hom ≫ M.X ◁ ι ≫ M.actRight)
    (M N : BimodCatB A) : T (M ⊗ N) = T M ▷ N ≫ M ◁ T N :=
  Bimod.twist_tensorBimod c ι M N (T M) (T N) (T (M ⊗ N)) (hepi (M ⊗ N)) (hT M) (hT N)
    (hT (M ⊗ N))

end TensorCat
