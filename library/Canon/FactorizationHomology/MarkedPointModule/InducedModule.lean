/-
Endomorphisms of induced modules in a module category.
-/
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Lemmas.FactorizationHomology.LeftActionOfRight
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Yoneda

/-!
# Endomorphisms of induced modules

Let a braided category `A` act on `M` from the right, and so also from the left.  An algebra `R` of
`A` that maps to the internal endomorphisms of an object `N` of `M` acts on `N`, and a map of
algebras `R ⟶ B` then makes `N` into a module `B ⊗_R N` over `B`.

* `FactorizationHomology.moduleOverEnd N`: the object `N` with the action of its internal
  endomorphisms.
* `FactorizationHomology.IsInducedEnd k 𝔸 φ ρ`: the algebra `𝔸` is that of the endomorphisms of the
  `B`-module `B ⊗_R N`.
-/

universe v u u'

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj Opposite

noncomputable section

namespace FactorizationHomology

attribute [local instance] Bridge.leftActionOfRight

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]

/-- The object `N` as a module over its internal endomorphisms, which act by evaluation.  For the
action of `A` from the left they have the opposite product. -/
def moduleOverEnd (N : M) [(actionLeft A N).IsLeftAdjoint] :
    Mod M (Mon.braidedOpposite (internalEnd (A := A) N)).X where
  X := N
  mod :=
    { smul := internalHomEv N N
      one_smul := by
        have h := ((Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv _ N).symm_apply_apply
          (ρᵣ N).hom
        rw [Adjunction.homEquiv_counit] at h
        exact h
      mul_smul := by
        have h := ((Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv _ N).symm_apply_apply
          ((αᵣ N _ _).hom ≫ internalHomEv N N ⊵ᵣ _ ≫ internalHomEv (A := A) N N)
        rw [Adjunction.homEquiv_counit] at h
        exact ((congrArg (· ≫ internalHomEv N N) (actionHomRight_comp N _ _)).trans
          (Category.assoc _ _ _)).trans ((congrArg (N ⊴ᵣ (β_ (internalEnd (A := A) N).X
            (internalEnd N).X).hom ≫ ·) h).trans (Category.assoc _ _ _).symm) }

/-- The `k`-algebra `𝔸` is the algebra of endomorphisms of the `B`-module `B ⊗_R N`, in which `f g`
is `f` followed by `g`.  Here `φ : R ⟶ B` is a map of algebras, and `R` acts on the object `N` of
the module category through the map `ρ` to the internal endomorphisms of `N`.  The relative tensor
product `B ⊗_R N` is the module induced from `N`: the `B`-linear maps from it to a `B`-module `Q`
are the `R`-linear maps from `N` to `Q`.  It is also the coequalizer of `b ⊗ r ⊗ n ↦ b ⊗ r n` and
`b ⊗ r ⊗ n ↦ b φ(r) ⊗ n`, the usual relative tensor product:
`FactorizationHomology.isInducedEnd_iff_of_isColimit`.

See more: standard textbooks
Convention: `B ⊗_R N` is given by its universal property, which determines it up to isomorphism; `B` acts from the left, `A` acting from the left by `a ⊙ₗ m = m ⊙ᵣ a` and the braiding. -/
def IsInducedEnd (k : Type*) [CommSemiring k] [Preadditive M] [Linear k M]
    (𝔸 : Type*) [Semiring 𝔸] [Algebra k 𝔸] {R B : Mon A} (φ : R ⟶ B) {N : M}
    [(actionLeft A N).IsLeftAdjoint] (ρ : R ⟶ Mon.braidedOpposite (internalEnd N)) : Prop :=
  ∃ (P : Mod M B.X) (_ : (Mod.comap φ.hom ⋙
      coyoneda.obj (op ((Mod.comap ρ.hom).obj (moduleOverEnd N)))).CorepresentableBy P)
    (e : 𝔸 ≃* (End P)ᵐᵒᵖ), IsLinearMap k fun a => (e a).unop.hom

end FactorizationHomology

end
