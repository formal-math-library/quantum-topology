/-
The relative tensor product of module categories over the category of the annulus.
-/
import Canon.Lemmas.FactorizationHomology.LeftActionOfRight
import Canon.PrTensor.Bimodule
import Canon.TensorCat.BraidedModule

/-!
# The relative tensor product over the category of the annulus

A surface with a marked point is glued from the punctured surface and the marked disc along an
annulus.  So its category is the relative tensor product of the two categories over the category
`∫_Ann A` of the annulus.  A module category over `∫_Ann A` is one over `A` with a loop, the
automorphism that carries a disc once round the annulus, and a functor of two variables is balanced
over `∫_Ann A` if it is balanced over `A` and its balancing respects the loops.

* `Supplements.IsAnnulusModule ν`: with the loop `ν`, a left module category over `A` is one over
  the category of the annulus.
* `Supplements.IsAnnulusTensorProduct k Γ E T`: the functor `T` of two variables is the universal
  one that is balanced over the category of the annulus.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalRightAction PrTensor
open FactorizationHomology.Bridge (leftActionOfRight)

noncomputable section

namespace Supplements

open scoped MonoidalLeftAction in
/-- The left module category `M` over the braided category `A`, with braiding `σ`, is a module
category over the category `∫_Ann A` of the annulus, in which `ν a m` carries the disc `a` once
round the annulus: the automorphisms `ν a m` of `a ⊙ₗ m` are natural and obey the two laws by which
the functor `A → End(M)`, `a ↦ (m ↦ a ⊙ₗ m)`, extends to a tensor functor `∫_Ann A → End(M)`. They
obey them exactly if they are the components of an automorphism of this tensor functor with the same
two laws (`Supplements.isAnnulusModule_iff_exists_isAnnulusAutomorphism`), and exactly if the
tensor category `∫_Ann A` acts on `M` with these discs and this loop
(`Supplements.isAnnulusModule_iff_exists_restrictsToLeft`). If `A` has a twist and acts on itself
by the tensor product, they hold for the double braiding of `a` and `m` together with the square of
the twist of `a`, and not for the double braiding alone.

See more: bzbj-quantum-character-varieties p.19
See more: bzbj-quantum-character-varieties p.20
Convention: `M` is a left module category, so the laws are (3.4) and (3.5) as printed, for the tensor functor `A → End(M)`, as `AnnulusTensor.isAnnulusModule_iff_exists_isAnnulusAutomorphism` shows; for right module categories they read (3.1) and (3.2), and the mirror images of those differ by two turns of the disc. The constraints of the action are put in where the source leaves them out. -/
structure IsAnnulusModule {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
    {M : Type*} [Category* M] [MonoidalLeftAction A M]
    (ν : ∀ (a : A) (m : M), a ⊙ₗ m ≅ a ⊙ₗ m) : Prop where
  /-- The automorphisms are natural in the disc and in the object of `M`. -/
  naturality {a b : A} {m n : M} (f : a ⟶ b) (g : m ⟶ n) :
    (f ⊙ₗₘ g) ≫ (ν b n).hom = (ν a m).hom ≫ (f ⊙ₗₘ g)
  /-- The law (3.4), `id_a ⊗ ν_b = σ_{a,b}⁻¹ ∘ (ν_b ⊗ id_a) ∘ σ_{b,a}⁻¹`. -/
  id_tensor (a b : A) (m : M) : a ⊴ₗ (ν b m).hom =
    (αₗ a b m).inv ≫ (β_ b a).inv ⊵ₗ m ≫ (αₗ b a m).hom ≫ (ν b (a ⊙ₗ m)).hom ≫
      (αₗ b a m).inv ≫ (β_ a b).inv ⊵ₗ m ≫ (αₗ a b m).hom
  /-- The law (3.5), `ν_{a ⊗ b} = (ν_a ⊗ ν_b) ∘ σ_{b,a} ∘ σ_{a,b}`. -/
  tensor (a b : A) (m : M) : (ν (a ⊗ b) m).hom =
    (β_ a b).hom ⊵ₗ m ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom ≫ a ⊴ₗ (ν b m).hom ≫
      (ν a (b ⊙ₗ m)).hom ≫ (αₗ a b m).inv

attribute [local instance] leftActionOfRight

variable (k : Type u) [Field k] {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [BraidedCategory A]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalRightAction A N]
  {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]

/-- The functor `T`, `(m, n) ↦ m ⊠ n`, exhibits `Q` as the tensor product of `M` and `N` over the
tensor category `∫_Ann A` of the annulus: by `Supplements.exists_isAnnulusTensorProduct_iff` it is
the relative Deligne–Kelly product over this trace of `A`, which acts on `M` by the inverse of `Γ`
and on `N` by `E`, as both carry discs once round the annulus. In terms of `A` alone, `T` is
universal among functors of two variables, cocontinuous in each, with a balancing
`T (m ⊙ᵣ a, n) ≅ T (m, n ⊙ᵣ a)` that takes `Γ` to the inverse of `E`: for locally presentable `L`,
the cocontinuous functors `Q ⥤ L` are those to `L`.

See more: bzbj-quantum-character-varieties p.30 ; bzbj-quantum-character-varieties p.31 ; bzbj-quantum-character-varieties p.19
Convention: a module category over `∫_Ann A` is one over `A` with a loop (Prop. 3.10), so balanced over `∫_Ann A` means balanced over `A` compatibly with the loops. Of the source's two settings (p. 21), this is that of presentable categories and cocontinuous functors, not the equivalent one of small categories with finite colimits and right exact functors, where Def. 3.7 stands; ind-completion turns the product there into this one. `Γ` is counterclockwise, `E` clockwise by (3.1), hence `E⁻¹`; functors out of `M ⊠ N` are given on pairs; `M` is a left module category by the braiding, `N` a right one; the balancing moves discs from `M` to `N`, which comes to the same as moving them from `N` to `M` (`AnnulusTensor.exists_isOverAnnulus_iff`). -/
def IsAnnulusTensorProduct (Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a)
    (E : TensorCat.BraidedModuleCategory A N) (T : M ⥤ N ⥤ Q) : Prop :=
  IsAnnulusModule (fun (a : A) (m : M) => (Γ m a).symm) ∧
  IsLocallyPresentable.{u} Q ∧ ∃ (B : TensorCat.BalancedFunctor k A M N Q)
    (hB : IsCocontinuousBilinear k B.functor), B.functor = T ∧
      ∀ (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
        [IsLocallyPresentable.{u} L],
        (postcompBalanced k L B hB).Full ∧ (postcompBalanced k L B hB).Faithful ∧
          ∀ F, (postcompBalanced k L B hB).essImage F ↔ ∀ (m : M) (a : A) (n : N),
            (F.obj.functor.map (Γ m a).hom).app n ≫ (F.obj.balancing m a n).hom =
              (F.obj.balancing m a n).hom ≫ (F.obj.functor.obj m).map (E.aut n a).inv

end Supplements

end
