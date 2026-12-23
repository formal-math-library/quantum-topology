import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.Algebra.Module.Opposite

universe v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {A : Mon C} [IsCommMonObj A.X]

/-- A module over a commutative algebra object `A` of a symmetric monoidal category is a left
`A`-module (an object of Mathlib's `Mod C A.X`); it is at the same time a right `A`-module, with
right action `M ⊗ A ≅ A ⊗ M → M` (the symmetry followed by the left action), and the two
actions commute, so it is an `A`-bimodule. This is that bimodule. Commutativity of `A` is what
makes the right action associative.
See more: lurie-ha, §3.3, unnumbered.
Catalogue: qt-def-module-over-a-commutative-algebra. -/
def toBimod (M : Mod C A.X) : Bimod A A where
  X := M.X
  actLeft := ModObj.smul (M := A.X) (X := M.X)
  one_actLeft := by simp only [ModObj.one_smul_self]
  left_assoc := by simp only [ModObj.mul_smul_self]
  actRight := (β_ M.X A.X).hom ≫ ModObj.smul (M := A.X) (X := M.X)
  actRight_one := by
    have h : η ▷ M.X ≫ ModObj.smul (M := A.X) (X := M.X) = (λ_ M.X).hom := by
      simp only [ModObj.one_smul_self]
    rw [braiding_naturality_right_assoc, h, braiding_leftUnitor]
  right_assoc := by
    have h : μ ▷ M.X ≫ ModObj.smul (M := A.X) (X := M.X) =
        (α_ A.X A.X M.X).hom ≫ A.X ◁ ModObj.smul (M := A.X) (X := M.X) ≫
          ModObj.smul (M := A.X) (X := M.X) := by simp only [ModObj.mul_smul_self]
    rw [braiding_naturality_right_assoc, braiding_tensor_right_hom, comp_whiskerRight]
    simp only [Category.assoc]
    rw [braiding_naturality_left_assoc, braiding_tensor_left_hom]
    simp only [Category.assoc, ← h]
    rw [← comp_whiskerRight_assoc, IsCommMonObj.mul_comm]
  middle_assoc := by
    have h : μ ▷ M.X ≫ ModObj.smul (M := A.X) (X := M.X) =
        (α_ A.X A.X M.X).hom ≫ A.X ◁ ModObj.smul (M := A.X) (X := M.X) ≫
          ModObj.smul (M := A.X) (X := M.X) := by simp only [ModObj.mul_smul_self]
    rw [braiding_naturality_left_assoc, braiding_tensor_left_hom]
    simp only [Category.assoc, ← h]
    rw [← comp_whiskerRight_assoc, IsCommMonObj.mul_comm, h, Iso.inv_hom_id_assoc,
      whiskerLeft_comp, Category.assoc]

variable [Limits.HasCoequalizers C]
variable [∀ X : C, Limits.PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, Limits.PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The relative tensor product `M ⊗_A N` of two modules over a commutative algebra object `A`:
the coequalizer of the two maps `M ⊗ A ⊗ N ⇉ M ⊗ N`, one acting on `M` (through the symmetry,
`M ⊗ A ≅ A ⊗ M → M`) and one acting on `N`, with the `A`-module structure induced from the
action on `M`. It is `Bimod.tensorBimod` of the two bimodules `toBimod`, read as a left module.
See more: lurie-ha, §3.3, unnumbered.
Catalogue: qt-con-relative-tensor-product. -/
noncomputable def relTensor (M N : Mod C A.X) : Mod C A.X where
  X := (M.toBimod.tensorBimod N.toBimod).X
  mod :=
    { smul := (M.toBimod.tensorBimod N.toBimod).actLeft
      one_smul := (M.toBimod.tensorBimod N.toBimod).one_actLeft
      mul_smul := (M.toBimod.tensorBimod N.toBimod).left_assoc }

end CategoryTheory.Mod

section BilinearPairing

variable (R S T : Type*) [Semiring R] [Semiring S] [Semiring T]
variable {M : Type*} [AddCommMonoid M] [Module R M] [Module Sᵐᵒᵖ M]
variable {N : Type*} [AddCommMonoid N] [Module S N] [Module Tᵐᵒᵖ N]
variable {X : Type*} [AddCommMonoid X] [Module R X] [Module Tᵐᵒᵖ X]

/-- For (semi)rings `R`, `S`, `T` (the source's `A`, `B`, `C`), an `R`-`S`-bimodule `M`, an
`S`-`T`-bimodule `N` and an `R`-`T`-bimodule `X` (right actions are actions of the opposite ring,
`m b = op b • m`), a bilinear pairing `f : M × N → X` is a map additive in each variable with
`f (a m, n) = a f (m, n)`, `f (m b, n) = f (m, b n)` and `f (m, n c) = f (m, n) c`. Compatibility
of the left and right actions on `M`, `N`, `X` is not needed to state it.
See more: lurie-ha, §4.4, unnumbered.
Catalogue: qt-def-bilinear-pairing-2. -/
structure IsBilinearPairing (f : M → N → X) : Prop where
  /-- `f (m + m', n) = f (m, n) + f (m', n)`. -/
  add_left : ∀ (m m' : M) (n : N), f (m + m') n = f m n + f m' n
  /-- `f (m, n + n') = f (m, n) + f (m, n')`. -/
  add_right : ∀ (m : M) (n n' : N), f m (n + n') = f m n + f m n'
  /-- `f (a m, n) = a f (m, n)`. -/
  smul_left : ∀ (a : R) (m : M) (n : N), f (a • m) n = a • f m n
  /-- `f (m b, n) = f (m, b n)`: the pairing is balanced over the middle ring. -/
  balanced : ∀ (b : S) (m : M) (n : N), f (MulOpposite.op b • m) n = f m (b • n)
  /-- `f (m, n c) = f (m, n) c`. -/
  smul_right : ∀ (c : T) (m : M) (n : N),
    f m (MulOpposite.op c • n) = MulOpposite.op c • f m n

end BilinearPairing
