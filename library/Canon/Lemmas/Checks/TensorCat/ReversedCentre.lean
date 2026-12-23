/-
The Drinfeld centre of a monoidal category with its product in the opposite order.
-/
import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.TensorCat.DrinfeldCenter.MonoidalOpposite

/-!
# The centre of the reversed category is the reversed centre

For a monoidal category `A` let `A^rev` be `A` with the product in the opposite order, braided by
`(c_{a,b})⁻¹` if `A` is braided by `c`.  Kong and Zheng remark that a half-braiding in `A` is the
inverse of one in `A^rev`, and identify `Z(A^rev)` with `Z(A)^rev`.

* `Checks.reversedCentre A`: this identification, from `Z(A)ᴹᵒᵖ` to `Z(Aᴹᵒᵖ)`.  It is monoidal with
  identities as tensorators, it is braided for the braiding `(c_{a,b})⁻¹` of `Z(A)ᴹᵒᵖ`
  (`Checks.reversedCentreBraided`), and it is an isomorphism of categories
  (`Checks.bijective_reversedCentre_obj`, `Checks.isEquivalence_reversedCentre`).
* `Checks.toMonoidalOpposite_eq` and `Checks.μ_toMonoidalOpposite_eq`: the functor
  `toMonoidalOpposite A` with its monoidal structure is this identification after the identity
  functor from `Z(A)`, with the inverse braiding, to `Z(A)ᴹᵒᵖ`.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxMonoidal
open TensorCat TensorCat.DrinfeldCenter

universe v u

namespace Checks

variable (A : Type u) [Category.{v} A] [MonoidalCategory A]

/-- The identification of the reversed centre of `A` with the centre of the reversed category: it
keeps objects and morphisms and inverts half-braidings. -/
def reversedCentre : (DrinfeldCenter A)ᴹᵒᵖ ⥤ DrinfeldCenter Aᴹᵒᵖ :=
  unmopFunctor (DrinfeldCenter A) ⋙ toMonoidalOpposite A

/-- The identification is monoidal, with the identity of `Y ⊗ X` as tensorator. -/
instance reversedCentreMonoidal : (reversedCentre A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := revToMopUnitIso
      μIso := fun X Y => toMopTensorIso X.unmop Y.unmop
      μIso_hom_natural_left := fun {X Y} f Z => hom_ext <| by
        apply MonoidalOpposite.hom_ext
        change (forget A).obj Z.unmop ◁ (forget A).map f.unmop ≫ 𝟙 _ =
          𝟙 _ ≫ (forget A).obj Z.unmop ◁ (forget A).map f.unmop
        rw [Category.comp_id, Category.id_comp]
      μIso_hom_natural_right := fun {X Y} Z f => hom_ext <| by
        apply MonoidalOpposite.hom_ext
        change (forget A).map f.unmop ▷ (forget A).obj Z.unmop ≫ 𝟙 _ =
          𝟙 _ ≫ (forget A).map f.unmop ▷ (forget A).obj Z.unmop
        rw [Category.comp_id, Category.id_comp]
      associativity := fun X Y Z => hom_ext <| by
        apply MonoidalOpposite.hom_ext
        change (forget A).obj Z.unmop ◁ 𝟙 _ ≫ 𝟙 _ ≫
            (forget A).map (α_ Z.unmop Y.unmop X.unmop).inv =
          (α_ ((forget A).obj Z.unmop) ((forget A).obj Y.unmop) ((forget A).obj X.unmop)).inv ≫
            𝟙 _ ▷ (forget A).obj X.unmop ≫ 𝟙 _
        rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, forget_map_associator_inv]
        exact (Category.id_comp _).trans ((Category.id_comp _).trans
          ((congrArg _ (Category.id_comp _)).trans (Category.comp_id _)).symm)
      left_unitality := fun X => hom_ext <| by
        apply MonoidalOpposite.hom_ext
        change (ρ_ ((forget A).obj X.unmop)).hom = (forget A).obj X.unmop ◁ 𝟙 (𝟙_ A) ≫
          𝟙 _ ≫ (ρ_ ((forget A).obj X.unmop)).hom
        rw [MonoidalCategory.whiskerLeft_id]
        exact ((Category.id_comp _).trans (Category.id_comp _)).symm
      right_unitality := fun X => hom_ext <| by
        apply MonoidalOpposite.hom_ext
        change (λ_ ((forget A).obj X.unmop)).hom = 𝟙 (𝟙_ A) ▷ (forget A).obj X.unmop ≫
          𝟙 _ ≫ (λ_ ((forget A).obj X.unmop)).hom
        rw [id_whiskerRight]
        exact ((Category.id_comp _).trans (Category.id_comp _)).symm }

/-- The tensorators of the identification are identities. -/
theorem forget_map_μ_reversedCentre (X Y : DrinfeldCenter A) :
    ((forget Aᴹᵒᵖ).map (μ (reversedCentre A) (mop X) (mop Y))).unmop =
      𝟙 ((forget A).obj Y ⊗ (forget A).obj X) :=
  rfl

/-- The identification is braided, from the reversed centre with the braiding `(c_{X,Y})⁻¹` of `X`
and `Y` to the centre of the reversed category. -/
@[instance_reducible]
def reversedCentreBraided :
    letI := reverseBraiding (DrinfeldCenter A)ᴹᵒᵖ
    (reversedCentre A).Braided :=
  letI := reverseBraiding (DrinfeldCenter A)ᴹᵒᵖ
  { reversedCentreMonoidal A with
    braided := fun X Y => hom_ext <| by
      apply MonoidalOpposite.hom_ext
      change 𝟙 _ ≫ (forget A).map (β_ X.unmop Y.unmop).inv =
        (halfBraiding X.unmop ((forget A).obj Y.unmop)).inv ≫ 𝟙 _
      rw [Category.comp_id, Category.id_comp]
      exact forget_map_braiding_inv _ _ }

/-- The identification is bijective on objects. -/
theorem bijective_reversedCentre_obj : Function.Bijective (reversedCentre A).obj :=
  Function.bijective_iff_has_inverse.2
    ⟨fun Y => mop ((ofMop A).obj Y), fun _ => rfl, fun _ => rfl⟩

/-- The identification is an equivalence. -/
theorem isEquivalence_reversedCentre : (reversedCentre A).IsEquivalence :=
  have : (unmopFunctor (DrinfeldCenter A)).IsEquivalence :=
    (mopEquiv (DrinfeldCenter A)).isEquivalence_inverse
  have : (toMonoidalOpposite A).IsEquivalence := (mopEquivalence A).isEquivalence_functor
  inferInstanceAs (unmopFunctor (DrinfeldCenter A) ⋙ toMonoidalOpposite A).IsEquivalence

/-- The functor `toMonoidalOpposite` is the identity functor to the monoidal opposite followed by
the identification. -/
theorem toMonoidalOpposite_eq :
    toMonoidalOpposite A = mopFunctor (DrinfeldCenter A) ⋙ reversedCentre A :=
  rfl

/-- The monoidal structure of `toMonoidalOpposite` is that of the identity functor from the centre,
with the inverse braiding, to its monoidal opposite, followed by the identification. -/
theorem μ_toMonoidalOpposite_eq (X Y : DrinfeldCenter A) :
    μ (toMonoidalOpposite A) X Y =
      μ (reversedCentre A) (mop X) (mop Y) ≫ (reversedCentre A).map (β_ X Y).inv.mop :=
  rfl

end Checks
