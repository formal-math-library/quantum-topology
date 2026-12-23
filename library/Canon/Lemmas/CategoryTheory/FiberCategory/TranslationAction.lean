import Canon.Lemmas.CategoryTheory.FiberCategory.ComapAction
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationAction

/-!
# Right translations on the modules over the regular algebra

Let `T` be a central functor from the finite-dimensional representations of a finite group `G`
to a monoidal category `D`, and let `A` be the image of the regular algebra. Right translation by
`g` is an automorphism of the algebra `A` in the Drinfeld centre. For a monoidal structure on the
`A`-modules presented as the relative tensor product over `A`, the projections onto the relative
tensor products are split epimorphisms and form a lax monoidal structure on the forgetful
functor, and the comparisons between the restrictions of scalars along translations are
associative.

## Main definitions

* `CentralCommAlgebra.TargetData.laxForget`: the lax monoidal structure of the forgetful functor.
* `CentralFunctor.translationIso`: the automorphism of `A` by which `g` acts.
-/

noncomputable section

universe v₁ u₁ u

open CategoryTheory MonoidalCategory CategoryTheory.Limits CategoryTheory.Idempotents

namespace CategoryTheory.CentralCommAlgebra.TargetData

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {𝔸 : CentralCommAlgebra D}
  {m : MonoidalCategory (Mod D 𝔸.obj.1)}

/-- The projections onto the relative tensor products and the unit make the forgetful functor
from the modules to `D` lax monoidal. -/
@[instance_reducible]
def laxForget (t : 𝔸.TargetData m) : (Mod.forget (D := D) 𝔸.obj.1).LaxMonoidal where
  ε := t.eps
  μ := t.mu
  μ_natural_left := t.μ_natural_left
  μ_natural_right := t.μ_natural_right
  associativity := t.associativity
  left_unitality := t.left_unitality
  right_unitality := t.right_unitality

end CategoryTheory.CentralCommAlgebra.TargetData

namespace CategoryTheory.CentralFunctor

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (T : CentralFunctor (Rep.FinDim k G) D)

/-- The automorphism of the algebra `A` along which `g` acts on `A`-modules: the image of the
right translation by `g⁻¹`, with inverse the image of the right translation by `g`. -/
def translationIso (g : G) : (𝔸 T).obj.1 ≅ (𝔸 T).obj.1 where
  hom := T.algebraTranslation g⁻¹
  inv := T.algebraTranslation g
  hom_inv_id := (T.algebraTranslation_comp g⁻¹ g).trans
    ((congrArg T.algebraTranslation (mul_inv_cancel g)).trans T.algebraTranslation_one)
  inv_hom_id := (T.algebraTranslation_comp g g⁻¹).trans
    ((congrArg T.algebraTranslation (inv_mul_cancel g)).trans T.algebraTranslation_one)

instance isMonHom_translationIso_hom (g : G) : IsMonHom (T.translationIso g).hom :=
  T.algebraTranslation_isMonHom g⁻¹

/-- The translations commute with the half-braiding of `A`: they are morphisms of the centre. -/
theorem translationIso_central (g : G) (X : D) :
    (T.translationIso g).hom ▷ X ≫ ((𝔸 T).obj.2.β X).hom =
      ((𝔸 T).obj.2.β X).hom ≫ X ◁ (T.translationIso g).hom :=
  (T.toFunctor.map (Rep.FinDim.rightTranslation k G g⁻¹)).comm X

/-- The translations by `g` and by `h` compose to the translation by `g * h`. -/
theorem translationIso_comp (g h : G) :
    (T.translationIso g).hom ≫ (T.translationIso h).hom = (T.translationIso (g * h)).hom :=
  (T.algebraTranslation_comp g⁻¹ h⁻¹).trans
    (congrArg T.algebraTranslation (mul_inv_rev g h).symm)

/-- The three comparison isomorphisms between restrictions along translations are compatible:
the two ways from acting by `k`, then `h`, then `g` to acting by the triple product agree. -/
theorem comapCompIso_translationIso_assoc (g h k : G) (X : Mod D (𝔸 T).obj.1) :
    (CentralCommAlgebra.comapCompIso (T.translationIso g).hom (T.translationIso h).hom
        (T.translationIso (g * h)).hom (T.translationIso_comp g h)).hom.app
        ((Mod.comap (D := D) (T.translationIso k).hom).obj X) ≫
      (CentralCommAlgebra.comapCompIso (T.translationIso (g * h)).hom (T.translationIso k).hom
        (T.translationIso (g * h * k)).hom (T.translationIso_comp (g * h) k)).hom.app X =
    (Mod.comap (D := D) (T.translationIso g).hom).map
        ((CentralCommAlgebra.comapCompIso (T.translationIso h).hom (T.translationIso k).hom
          (T.translationIso (h * k)).hom (T.translationIso_comp h k)).hom.app X) ≫
      (CentralCommAlgebra.comapCompIso (T.translationIso g).hom (T.translationIso (h * k)).hom
        (T.translationIso (g * (h * k))).hom (T.translationIso_comp g (h * k))).hom.app X ≫
        eqToHom (congrArg (fun m => (Mod.comap (D := D) (T.translationIso m).hom).obj X)
          (mul_assoc g h k).symm) :=
  Mod.hom_ext _ _
    (congrArg (fun x => 𝟙 X.X ≫ x) ((Category.comp_id (𝟙 X.X)).symm.trans
      (congrArg (fun x => 𝟙 X.X ≫ x) (CentralCommAlgebra.eqToHom_comap_hom
        (fun m : G => (T.translationIso m).hom) (mul_assoc g h k).symm X).symm)))

variable [IsIdempotentComplete D] {m : MonoidalCategory (Mod D (𝔸 T).obj.1)}
  (t : (𝔸 T).TargetData m)

/-- The projections onto the relative tensor products are split epimorphisms: the regular
algebra is separable. -/
theorem isSplitEpi_mu (M N : Mod D (𝔸 T).obj.1) : IsSplitEpi (t.mu M N) := by
  obtain ⟨s, hs⟩ := Separable.sep_D T
  exact t.isSplitEpi_μ M N (T.hasSplitCoequalizer_pair_of_sep s hs M N)

end CategoryTheory.CentralFunctor
