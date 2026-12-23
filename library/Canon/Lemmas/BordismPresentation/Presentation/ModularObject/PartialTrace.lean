/-
Partial traces for the multiplication of a ribbon category, and the twist under a cap.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Dagger
import Canon.Lemmas.Pivotal.Ribbon

/-!
# Partial traces in a ribbon category

Let `t` be a trace on a ribbon category which is a linear form of the trace of the twist.

* `RibbonTraces.exists_leftPartial`, `RibbonTraces.exists_rightPartial`: a morphism of products
  with a fixed object on the left or on the right has a partial trace, compatible with the
  associator.  These are the hypotheses of the two Rigidity relations at pure tensors.
* `RibbonTraces.comp_twist_whiskerRight`: under a morphism out of the unit object the twist on
  the first factor is the twist on the second, which is the Ribbon relation.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace BordismPresentation

namespace RibbonTraces

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : IsTwist θ) (t : LinearTrace k C) (ω : (𝟙_ C ⟶ 𝟙_ C) → k)
  (ht : ∀ (x : C) (f : x ⟶ x), t.tr x f = ω (ribbonTrace θ f))

include hθ ht in
/-- The trace of an endomorphism of `V ⊗ X` is that of its partial trace over `X`. -/
theorem tr_eq_tr_rightPartialTrace {V X : C} (h : V ⊗ X ⟶ V ⊗ X) :
    t.tr (V ⊗ X) h =
      t.tr V (@Pivotal.rightPartialTrace C _ _ X Xᘁ _ (twistedPairing θ X) V V h) := by
  rw [ht, ht, ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ]

include hθ ht in
/-- The trace of `f ⊗ g` composed with `b` is computed after tracing the first morphism with
`a ↦ x ◁ a`. -/
theorem exists_leftPartial [Linear.HomFinite k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (x : C) {u u' : C} (f : x ⊗ u ⟶ x ⊗ u') :
    ∃ p : u ⟶ u', (∀ a : u' ⟶ u, t.tr (x ⊗ u) (f ≫ x ◁ a) = t.tr u (p ≫ a)) ∧
      ∀ {v v' : C} (g : v ⟶ v') (b : u' ⊗ v' ⟶ u ⊗ v),
        t.tr ((x ⊗ u) ⊗ v)
            ((f ⊗ₘ g) ≫ (α_ x u' v').hom ≫ x ◁ b ≫ (α_ x u v).inv) =
          t.tr (u ⊗ v) ((p ⊗ₘ g) ≫ b) := by
  let φ : Module.Dual k (u' ⟶ u) :=
    { toFun := fun a => t.tr (x ⊗ u) (f ≫ x ◁ a)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  obtain ⟨p, hp, -⟩ := t.existsUnique_rep φ
  have hp' : ∀ a : u' ⟶ u, t.tr (x ⊗ u) (f ≫ x ◁ a) = t.tr u (p ≫ a) := fun a => by
    rw [t.comm p a, hp]
    rfl
  refine ⟨p, hp', fun {v v'} g b => ?_⟩
  let _ := twistedPairing θ v
  have h1 : (f ⊗ₘ g) ≫ (α_ x u' v').hom ≫ x ◁ b ≫ (α_ x u v).inv =
      f ▷ v ≫ (α_ x u' v).hom ≫ x ◁ (u' ◁ g ≫ b) ≫ (α_ x u v).inv := by
    rw [tensorHom_def, Category.assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_naturality_right_assoc]
  have h2 : (p ⊗ₘ g) ≫ b = p ▷ v ≫ u' ◁ g ≫ b := by rw [tensorHom_def, Category.assoc]
  rw [h1, h2, tr_eq_tr_rightPartialTrace hθ t ω ht (V := x ⊗ u) (X := v),
    tr_eq_tr_rightPartialTrace hθ t ω ht (V := u) (X := v),
    Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_comp_left,
    Pivotal.rightPartialTrace_whiskerLeft, hp']

include hθ ht in
/-- The trace of `g ⊗ f` composed with `b` is computed after tracing the second morphism with
`a ↦ a ▷ z`. -/
theorem exists_rightPartial (z : C) {v v' : C} (f : v ⊗ z ⟶ v' ⊗ z) :
    ∃ p : v ⟶ v', (∀ a : v' ⟶ v, t.tr (v ⊗ z) (f ≫ a ▷ z) = t.tr v (p ≫ a)) ∧
      ∀ {u u' : C} (g : u ⟶ u') (b : u' ⊗ v' ⟶ u ⊗ v),
        t.tr (u ⊗ (v ⊗ z))
            ((g ⊗ₘ f) ≫ (α_ u' v' z).inv ≫ b ▷ z ≫ (α_ u v z).hom) =
          t.tr (u ⊗ v) ((g ⊗ₘ p) ≫ b) := by
  let _ := twistedPairing θ z
  refine ⟨Pivotal.rightPartialTrace z (zᘁ : C) f, fun a => ?_, fun {u u'} g b => ?_⟩
  · rw [tr_eq_tr_rightPartialTrace hθ t ω ht, Pivotal.rightPartialTrace_comp_right]
  · have h1 : t.tr (u ⊗ (v ⊗ z))
          ((g ⊗ₘ f) ≫ (α_ u' v' z).inv ≫ b ▷ z ≫ (α_ u v z).hom) =
        t.tr ((u ⊗ v) ⊗ z) (((α_ u v z).hom ≫ u ◁ f ≫ (α_ u v' z).inv) ≫
          (g ▷ v' ≫ b) ▷ z) := by
      rw [← Category.assoc (α_ u' v' z).inv, ← Category.assoc (g ⊗ₘ f), t.comm]
      refine congrArg (t.tr _) ?_
      rw [tensorHom_def', comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc,
        associator_inv_naturality_left_assoc]
    rw [h1, tr_eq_tr_rightPartialTrace hθ t ω ht, Pivotal.rightPartialTrace_comp_right,
      Pivotal.rightPartialTrace_whiskerLeft, tensorHom_def', Category.assoc]

omit [Preadditive C] in
/-- Under a morphism out of the unit object, the twist of a ribbon structure on the first factor
is its twist on the second factor. -/
theorem comp_twist_whiskerRight (hR : IsRibbon θ) {x y : C} (q : 𝟙_ C ⟶ x ⊗ y) :
    q ≫ θ.hom.app x ▷ y = q ≫ x ◁ θ.hom.app y := by
  obtain ⟨g, rfl⟩ : ∃ g : (xᘁ : C) ⟶ y, η_ x (xᘁ : C) ≫ x ◁ g = q := by
    refine ⟨(ρ_ (xᘁ : C)).inv ≫ (tensorLeftHomEquiv (𝟙_ C) x (xᘁ : C) y).symm q, ?_⟩
    refine Eq.trans ?_ ((tensorLeftHomEquiv (𝟙_ C) x (xᘁ : C) y).apply_symm_apply q)
    generalize (tensorLeftHomEquiv (𝟙_ C) x (xᘁ : C) y).symm q = h
    simp [tensorLeftHomEquiv]
    monoidal
  have hn : g ≫ θ.hom.app y = θ.hom.app (xᘁ : C) ≫ g := θ.hom.naturality g
  have hη : η_ x (xᘁ : C) ≫ θ.hom.app x ▷ (xᘁ : C) =
      η_ x (xᘁ : C) ≫ x ◁ θ.hom.app (xᘁ : C) := by
    have := hR.2 x
    rw [← this]
    exact (coevaluation_comp_rightAdjointMate (θ.hom.app x)).symm
  calc (η_ x (xᘁ : C) ≫ x ◁ g) ≫ θ.hom.app x ▷ y
      = (η_ x (xᘁ : C) ≫ θ.hom.app x ▷ (xᘁ : C)) ≫ x ◁ g := by
        rw [Category.assoc, Category.assoc, whisker_exchange]
        rfl
    _ = _ := by
        rw [hη, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← hn,
          MonoidalCategory.whiskerLeft_comp]

end RibbonTraces

end BordismPresentation
