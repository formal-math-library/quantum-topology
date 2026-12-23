/-
The action of vector spaces on graded vector spaces, as the residual action on a relative tensor
product.
-/
import Canon.Lemmas.ComplementaryLemmas.GradedCoinvariants

/-!
# The residual action on graded vector spaces

The category of vector spaces is a bimodule category: vector spaces act from the left by the
tensor product and the representations of a group `A` act from the right through their underlying
spaces. So vector spaces still act on the relative tensor product of vector spaces with vector
spaces over the representations of `A`. On the families of vector spaces indexed by `A` this is
the tensor product in each degree.

* `ComplementaryLemmas.GradedCoinvariants.degreewiseAction`: the action on families.
* `ComplementaryLemmas.GradedCoinvariants.residualIso`: the isomorphisms `W ⊙ (V ⊠ S) ≅ (W ⊗ V) ⊠ S` with
  their naturality, their compatibility with the associators and the unitors, and their
  compatibility with the balancing.
-/

universe u

namespace ComplementaryLemmas.GradedCoinvariants

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction

attribute [local instance] rightAction leftAction

noncomputable section

variable (k : Type u) [Field k] (A : Type)

/-- Vector spaces act on families of vector spaces by the tensor product in each degree. -/
@[instance_reducible]
def degreewiseAction : MonoidalLeftAction (ModuleCat.{u} k) (Discrete A ⥤ ModuleCat.{u} k) where
  actionObj W X := X ⋙ tensorLeft W
  actionHomLeft f X := Functor.whiskerLeft X ((tensoringLeft (ModuleCat.{u} k)).map f)
  actionHomRight W _ _ g := Functor.whiskerRight g (tensorLeft W)
  actionHom {W W' X X'} f g := Functor.whiskerLeft X ((tensoringLeft (ModuleCat.{u} k)).map f) ≫
    Functor.whiskerRight g (tensorLeft W')
  actionAssocIso W W' X := NatIso.ofComponents fun a => α_ W W' (X.obj a)
  actionUnitIso X := NatIso.ofComponents fun a => λ_ (X.obj a)
  actionHom_comp {W W' W'' X X' X''} f f' g g' := by
    ext a : 2
    change (f ≫ f') ▷ X.obj a ≫ W'' ◁ (g.app a ≫ g'.app a) =
      (f ▷ X.obj a ≫ W' ◁ g.app a) ≫ f' ▷ X'.obj a ≫ W'' ◁ g'.app a
    simp only [← MonoidalCategory.tensorHom_def, tensorHom_comp_tensorHom]
  actionAssocIso_hom_naturality {W₁ W₂ W₃ W₄ X X'} f g h := by
    ext a : 2
    change ((f ⊗ₘ g) ▷ X.obj a ≫ (W₂ ⊗ W₄) ◁ h.app a) ≫ (α_ W₂ W₄ (X'.obj a)).hom =
      (α_ W₁ W₃ (X.obj a)).hom ≫ f ▷ (W₃ ⊗ X.obj a) ≫ W₂ ◁ (g ▷ X.obj a ≫ W₄ ◁ h.app a)
    simp only [← MonoidalCategory.tensorHom_def, associator_naturality]

attribute [local instance] degreewiseAction

/-- The tensor product of a vector space with a family, in each degree, is cocontinuous and linear
in each variable. -/
theorem isCocontinuousBilinear_degreewiseAction :
    PrTensor.IsCocontinuousBilinear k
      (curriedAction (ModuleCat.{u} k) (Discrete A ⥤ ModuleCat.{u} k)) := by
  have h := isCocontinuousBilinear_tensor k
  refine ⟨fun W => ⟨⟨fun {X Y f g} => ?_⟩, ⟨fun {X Y} f r => ?_⟩, ?_⟩,
    fun X => ⟨⟨fun {V W f g} => ?_⟩, ⟨fun {V W} f r => ?_⟩,
      preservesColimits_of_evaluation _ fun a => (h.2 (X.obj a)).2.2⟩⟩
  · ext a : 2
    exact MonoidalPreadditive.whiskerLeft_add (f.app a) (g.app a)
  · ext a : 2
    exact MonoidalLinear.whiskerLeft_smul W r (f.app a)
  · have : PreservesColimitsOfSize.{u, u} (tensorLeft W) := (h.1 W).2.2
    exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
      ((Functor.whiskeringRight (Discrete A) _ _).obj (tensorLeft W)))
  · ext a : 2
    exact MonoidalPreadditive.add_whiskerRight f g
  · ext a : 2
    exact MonoidalLinear.smul_whiskerRight r f (X.obj a)

variable [Group A]

variable {k A} in
/-- The isomorphism `W ⊙ (V ⊠ S) ≅ (W ⊗ V) ⊠ S` of constant families: the inverse associator in
each degree. -/
def residualIso (W V S : ModuleCat.{u} k) :
    W ⊙ₗ ((pairing k A).functor.obj V).obj S ≅ ((pairing k A).functor.obj (W ⊗ V)).obj S :=
  Discrete.natIso fun _ => (α_ W V S).symm

/-- Vector spaces as a bimodule category over vector spaces, from the left, and the representations
of a group, from the right. -/
@[instance_reducible]
def bimoduleCategory : TensorCat.BimoduleCategory (ModuleCat.{u} k) (Action (ModuleCat.{u} k) A)
    (ModuleCat.{u} k) where
  middleAssocIso W V M := α_ W V M.V
  middleAssocIso_hom_naturality f g h := associator_naturality f g h.hom
  pentagon_left W W' V M := pentagon W W' V M.V
  pentagon_right W V M M' := by
    change (α_ W V (M.V ⊗ M'.V)).hom ≫ W ◁ (α_ V M.V M'.V).inv =
      (α_ (W ⊗ V) M.V M'.V).inv ≫ (α_ W V M.V).hom ▷ M'.V ≫ (α_ W (V ⊗ M.V) M'.V).hom
    simp
  triangle_left V M := by
    change (α_ (𝟙_ _) V M.V).hom ≫ (λ_ (V ⊗ M.V)).hom = (λ_ V).hom ▷ M.V
    simp
  triangle_right W V := by
    change (α_ W V (𝟙_ _)).hom ≫ W ◁ (ρ_ V).hom = (ρ_ (W ⊗ V)).hom
    simp

attribute [local instance] bimoduleCategory

variable {k A}

/-- The isomorphism is natural in the three variables. -/
theorem residualIso_naturality {W W' V V' S S' : ModuleCat.{u} k} (f : W ⟶ W') (g : V ⟶ V')
    (h : S ⟶ S') :
    (f ⊙ₗₘ (((pairing k A).functor.map g).app S ≫ ((pairing k A).functor.obj V').map h)) ≫
        (residualIso W' V' S').hom =
      (residualIso W V S).hom ≫ ((pairing k A).functor.map (f ⊙ₗₘ g)).app S ≫
        ((pairing k A).functor.obj (W' ⊙ₗ V')).map h := by
  ext a : 2
  change (f ▷ (V ⊗ S) ≫ W' ◁ (g ▷ S ≫ V' ◁ h)) ≫ (α_ W' V' S').inv =
    (α_ W V S).inv ≫ (f ⊗ₘ g) ▷ S ≫ (W' ⊗ V') ◁ h
  simp only [← MonoidalCategory.tensorHom_def, associator_inv_naturality]

/-- The isomorphism is compatible with the associators of the action. -/
theorem residualIso_assoc (W W' V S : ModuleCat.{u} k) :
    (αₗ W W' (((pairing k A).functor.obj V).obj S)).hom ≫ W ⊴ₗ (residualIso W' V S).hom ≫
        (residualIso W (W' ⊙ₗ V) S).hom =
      (residualIso (W ⊗ W') V S).hom ≫ ((pairing k A).functor.map (αₗ W W' V).hom).app S := by
  ext a : 2
  change (α_ W W' (V ⊗ S)).hom ≫ W ◁ (α_ W' V S).inv ≫ (α_ W (W' ⊗ V) S).inv =
    (α_ (W ⊗ W') V S).inv ≫ (α_ W W' V).hom ▷ S
  simp

/-- The isomorphism is compatible with the unitors of the action. -/
theorem residualIso_unit (V S : ModuleCat.{u} k) :
    (residualIso (𝟙_ (ModuleCat.{u} k)) V S).hom ≫ ((pairing k A).functor.map
        (λₗ V : 𝟙_ (ModuleCat.{u} k) ⊙ₗ V ≅ V).hom).app S =
      (λₗ (((pairing k A).functor.obj V).obj S)).hom := by
  ext a : 2
  change (α_ (𝟙_ _) V S).inv ≫ (λ_ V).hom ▷ S = (λ_ (V ⊗ S)).hom
  simp

/-- The isomorphism is compatible with the balancing. -/
theorem residualIso_balancing (W V : ModuleCat.{u} k) (M : Action (ModuleCat.{u} k) A)
    (S : ModuleCat.{u} k) :
    W ⊴ₗ ((pairing k A).balancing V M S).hom ≫ (residualIso W V (M ⊙ₗ S)).hom =
      (residualIso W (V ⊙ᵣ M) S).hom ≫ ((pairing k A).functor.map
        (TensorCat.BimoduleCategory.middleAssocIso W V M).inv).app S ≫
          ((pairing k A).balancing (W ⊙ₗ V) M S).hom := by
  ext a : 2
  change W ◁ ((V ◁ (act a.as M).inv) ▷ S ≫ (α_ V M.V S).hom) ≫ (α_ W V (M.V ⊗ S)).inv =
    (α_ W (V ⊗ M.V) S).inv ≫ (α_ W V M.V).inv ▷ S ≫ ((W ⊗ V) ◁ (act a.as M).inv) ▷ S ≫
      (α_ (W ⊗ V) M.V S).hom
  simp

end

end ComplementaryLemmas.GradedCoinvariants
