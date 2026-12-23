/-
The other braiding in the middle associator of an induced bimodule category.
-/
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.TensorCat.Balancing
import Canon.TensorCat.Picard.InducedBimodule
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The middle associator of an induced bimodule category with the other braiding

`TensorCat.braidedBimoduleCategory C M` has the inverse of `c_{c,d}` in its middle associator. With
`c_{d,c}` in its place the pentagons and triangles hold as well, so this is a second bimodule
category on `M` with the same two actions. For `M = C` the first is equivalent to the regular
bimodule category for every braided `C`; the second is, by a functor that is the identity as a left
module functor, exactly when `C` has a balancing. So it is for the lines of the toric code, whose
two middle associators differ.

## Main statements

* `Checks.OppositeMiddle.oppositeMiddle C M`: the second bimodule category.
* `Checks.OppositeMiddle.exists_comparison_regular_iff`: when it is regular for `M = C`.
* `Checks.OppositeMiddle.nonempty_balancing_toric`: it is for the toric code.
-/

namespace Checks.OppositeMiddle

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (M : Type u) [Category.{v} M] [MonoidalLeftAction C M]

/-- The bimodule category of a left module category over a braided category with the braiding
`c_{d,c}` in place of `(c_{c,d})⁻¹` in the middle associator. -/
@[implicit_reducible]
def oppositeMiddle :
    letI := braidedRightAction C M
    BimoduleCategory C C M :=
  letI := braidedRightAction C M
  { middleAssocIso := fun c m d =>
      (αₗ d c m).symm ≪≫ ((curriedAction C M).flip.obj m).mapIso (β_ d c) ≪≫ αₗ c d m
    middleAssocIso_hom_naturality := fun {c c' m m' d d'} f g h => by
      change ((d ⊴ₗ (f ⊙ₗₘ g)) ≫ h ⊵ₗ (c' ⊙ₗ m')) ≫ (αₗ d' c' m').inv ≫
          (β_ d' c').hom ⊵ₗ m' ≫ (αₗ c' d' m').hom =
        ((αₗ d c m).inv ≫ (β_ d c).hom ⊵ₗ m ≫ (αₗ c d m).hom) ≫
          (f ⊙ₗₘ ((d ⊴ₗ g) ≫ h ⊵ₗ m'))
      rw [← actionHom_def', ← actionHom_def', actionAssocIso_inv_naturality_assoc,
        Category.assoc, Category.assoc, ← actionAssocIso_hom_naturality,
        ← actionHom_id (β_ d' c').hom, ← actionHom_comp_assoc,
        BraidedCategory.braiding_naturality, Category.comp_id, ← actionHom_id (β_ d c).hom,
        ← actionHom_comp_assoc, Category.id_comp]
    pentagon_left := fun c c' m d => by
      change d ⊴ₗ (αₗ c c' m).hom ≫ ((αₗ d c (c' ⊙ₗ m)).inv ≫ (β_ d c).hom ⊵ₗ (c' ⊙ₗ m) ≫
          (αₗ c d (c' ⊙ₗ m)).hom) ≫
          c ⊴ₗ ((αₗ d c' m).inv ≫ (β_ d c').hom ⊵ₗ m ≫ (αₗ c' d m).hom) =
        ((αₗ d (c ⊗ c') m).inv ≫ (β_ d (c ⊗ c')).hom ⊵ₗ m ≫ (αₗ (c ⊗ c') d m).hom) ≫
          (αₗ c c' (d ⊙ₗ m)).hom
      simp only [Category.assoc]
      rw [← associator_actionHom c c' d m]
      simp only [actionHomRight_comp, actionHomRight_assocIso, actionHomRight_assocIso_inv,
        actionHomRight_actionHomLeft, actionHomLeft_action, Category.assoc,
        Iso.hom_inv_id_assoc]
      simp only [← comp_actionHomLeft_assoc]
      congr 2
      simp [BraidedCategory.braiding_tensor_right_hom]
    pentagon_right := fun c m d d' => by
      change ((αₗ (d ⊗ d') c m).inv ≫ (β_ (d ⊗ d') c).hom ⊵ₗ m ≫ (αₗ c (d ⊗ d') m).hom) ≫
          c ⊴ₗ ((β_ d d').hom ⊵ₗ m ≫ (αₗ d' d m).hom) =
        ((β_ d d').hom ⊵ₗ (c ⊙ₗ m) ≫ (αₗ d' d (c ⊙ₗ m)).hom) ≫
          d' ⊴ₗ ((αₗ d c m).inv ≫ (β_ d c).hom ⊵ₗ m ≫ (αₗ c d m).hom) ≫
            (αₗ d' c (d ⊙ₗ m)).inv ≫ (β_ d' c).hom ⊵ₗ (d ⊙ₗ m) ≫ (αₗ c d' (d ⊙ₗ m)).hom
      simp only [actionHomRight_comp, actionHomRight_assocIso, actionHomRight_assocIso_inv,
        actionHomRight_actionHomLeft, actionHomLeft_action, Category.assoc,
        Iso.hom_inv_id_assoc]
      simp only [← comp_actionHomLeft_assoc]
      congr 3
      rw [← BraidedCategory.braiding_naturality_left_assoc,
        BraidedCategory.braiding_tensor_left_hom]
      simp
    triangle_left := fun m d => by
      change ((αₗ d (𝟙_ C) m).inv ≫ (β_ d (𝟙_ C)).hom ⊵ₗ m ≫ (αₗ (𝟙_ C) d m).hom) ≫
          (λₗ (d ⊙ₗ m)).hom = d ⊴ₗ (λₗ m).hom
      rw [Category.assoc, Category.assoc, ← leftUnitor_actionHom, ← comp_actionHomLeft,
        braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        rightUnitor_actionHom, Iso.inv_hom_id_assoc]
    triangle_right := fun c m => by
      change ((αₗ (𝟙_ C) c m).inv ≫ (β_ (𝟙_ C) c).hom ⊵ₗ m ≫ (αₗ c (𝟙_ C) m).hom) ≫
          c ⊴ₗ (λₗ m).hom = (λₗ (c ⊙ₗ m)).hom
      rw [Category.assoc, Category.assoc, ← rightUnitor_actionHom, ← comp_actionHomLeft,
        braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        leftUnitor_actionHom, Iso.inv_hom_id_assoc] }

variable {C} in
/-- Endomorphisms of two factors move past the braiding of one of them with a third object. -/
theorem exchange_twist {m x y : C} (f : x ⟶ x) (g : y ⟶ y) :
    (β_ x m).hom ▷ y ≫ (α_ m x y).hom ≫ m ◁ (f ⊗ₘ g) ≫ (α_ m x y).inv =
      (x ⊗ m) ◁ g ≫ (β_ x m).hom ▷ y ≫ (m ◁ f) ▷ y := by
  rw [whisker_exchange_assoc, tensorHom_def']
  simp

/-- With `c_{d,c}` in the middle associator, `C` acting on itself gives the regular bimodule
category, by the identity functor with an isomorphism between the two right actions, exactly when
`C` has a balancing. -/
theorem exists_comparison_regular_iff :
    letI := braidedRightAction C C
    letI := oppositeMiddle C C
    (∃ e : ∀ m x : C, x ⊗ m ≅ m ⊗ x,
      (∀ {m m' x x' : C} (f : m ⟶ m') (g : x ⟶ x'),
        (g ⊗ₘ f) ≫ (e m' x').hom = (e m x).hom ≫ (f ⊗ₘ g)) ∧
      (∀ m x y : C, (e m (x ⊗ y)).hom ≫ (α_ m x y).inv =
        (MonoidalRightAction.actionAssocIso m x y).hom ≫ (e (x ⊗ m) y).hom ≫
          (e m x).hom ▷ y) ∧
      (∀ c m d : C, (BimoduleCategory.middleAssocIso c m d).hom ≫ c ◁ (e m d).hom =
        (e (c ⊗ m) d).hom ≫ (α_ c m d).hom) ∧
      ∀ m : C, (e m (𝟙_ C)).hom ≫ (ρ_ m).hom =
        (MonoidalRightAction.actionUnitIso (C := C) m).hom) ↔ Nonempty (Balancing C) := by
  constructor
  · rintro ⟨e, nat, assoc, middle, unit⟩
    have natE : ∀ {x x' : C} (f : x ⟶ x'),
        f ▷ 𝟙_ C ≫ (e (𝟙_ C) x').hom = (e (𝟙_ C) x).hom ≫ 𝟙_ C ◁ f := fun f => by
      have h := nat (𝟙 (𝟙_ C)) f
      rwa [tensorHom_id, id_tensorHom] at h
    let t : ∀ x, x ⟶ x := fun x => (ρ_ x).inv ≫ (e (𝟙_ C) x).hom ≫ (λ_ x).hom
    have hE : ∀ x, (e (𝟙_ C) x).hom = (ρ_ x).hom ≫ t x ≫ (λ_ x).inv := fun x => by simp [t]
    refine ⟨{ twist := NatIso.ofComponents (fun x => (ρ_ x).symm ≪≫ e (𝟙_ C) x ≪≫ λ_ x)
                fun {x x'} f => ?_
              twist_tensor := fun x y => ?_
              twist_unit := ?_ }⟩
    · change f ≫ (ρ_ x').inv ≫ (e (𝟙_ C) x').hom ≫ (λ_ x').hom =
        ((ρ_ x).inv ≫ (e (𝟙_ C) x).hom ≫ (λ_ x).hom) ≫ f
      rw [rightUnitor_inv_naturality_assoc, reassoc_of% (natE f), leftUnitor_naturality,
        Category.assoc, Category.assoc]
    · change t (x ⊗ y) = (β_ x y).hom ≫ (β_ y x).hom ≫ (t x ⊗ₘ t y)
      have h₁ : (e (𝟙_ C) (x ⊗ y)).hom ≫ (α_ (𝟙_ C) x y).inv =
          ((β_ x y).hom ▷ 𝟙_ C ≫ (α_ y x (𝟙_ C)).hom) ≫ (e (x ⊗ 𝟙_ C) y).hom ≫
            (e (𝟙_ C) x).hom ▷ y := assoc (𝟙_ C) x y
      have h₂ : ((α_ y x (𝟙_ C)).inv ≫ (β_ y x).hom ▷ 𝟙_ C ≫ (α_ x y (𝟙_ C)).hom) ≫
          x ◁ (e (𝟙_ C) y).hom = (e (x ⊗ 𝟙_ C) y).hom ≫ (α_ x (𝟙_ C) y).hom := middle x (𝟙_ C) y
      have h₃ : (e (𝟙_ C) (x ⊗ y)).hom = (β_ x y).hom ▷ 𝟙_ C ≫ (β_ y x).hom ▷ 𝟙_ C ≫
          (α_ x y (𝟙_ C)).hom ≫ x ◁ (e (𝟙_ C) y).hom ≫ (α_ x (𝟙_ C) y).inv ≫
            (e (𝟙_ C) x).hom ▷ y ≫ (α_ (𝟙_ C) x y).hom := by
        rw [← cancel_mono (α_ (𝟙_ C) x y).inv, h₁]
        have h₄ : (e (x ⊗ 𝟙_ C) y).hom = ((α_ y x (𝟙_ C)).inv ≫ (β_ y x).hom ▷ 𝟙_ C ≫
            (α_ x y (𝟙_ C)).hom) ≫ x ◁ (e (𝟙_ C) y).hom ≫ (α_ x (𝟙_ C) y).inv :=
          ((Iso.eq_comp_inv _).2 h₂.symm).trans (Category.assoc _ _ _)
        rw [h₄]
        simp
      rw [hE, hE, hE] at h₃
      rw [← cancel_epi (ρ_ (x ⊗ y)).hom, ← cancel_mono (λ_ (x ⊗ y)).inv, Category.assoc, h₃,
        tensorHom_def']
      simp
    · change (ρ_ (𝟙_ C)).inv ≫ (e (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom = 𝟙 _
      have h : (e (𝟙_ C) (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom := unit (𝟙_ C)
      rw [unitors_equal, h, ← unitors_inv_equal, Iso.inv_hom_id]
  · rintro ⟨θ⟩
    refine ⟨fun m x => β_ x m ≪≫ (tensorLeft m).mapIso (θ.twist.app x), fun {m m' x x'} f g => ?_,
      fun m x y => ?_, fun c m d => ?_, fun m => ?_⟩
    · change (g ⊗ₘ f) ≫ (β_ x' m').hom ≫ m' ◁ θ.twist.hom.app x' =
        ((β_ x m).hom ≫ m ◁ θ.twist.hom.app x) ≫ (f ⊗ₘ g)
      have h : g ≫ θ.twist.hom.app x' = θ.twist.hom.app x ≫ g := θ.twist.hom.naturality g
      rw [BraidedCategory.braiding_naturality_assoc, Category.assoc, ← id_tensorHom,
        ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h, Category.comp_id,
        Category.id_comp]
    · change ((β_ (x ⊗ y) m).hom ≫ m ◁ θ.twist.hom.app (x ⊗ y)) ≫ (α_ m x y).inv =
        ((β_ x y).hom ▷ m ≫ (α_ y x m).hom) ≫
          ((β_ y (x ⊗ m)).hom ≫ (x ⊗ m) ◁ θ.twist.hom.app y) ≫
            ((β_ x m).hom ≫ m ◁ θ.twist.hom.app x) ▷ y
      have h : (β_ (x ⊗ y) m).hom ≫ m ◁ ((β_ x y).hom ≫ (β_ y x).hom) =
          (β_ x y).hom ▷ m ≫ (β_ y x).hom ▷ m ≫ (β_ (x ⊗ y) m).hom := by
        rw [← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left]
      rw [θ.twist_tensor, ← Category.assoc (β_ x y).hom, MonoidalCategory.whiskerLeft_comp,
        reassoc_of% h]
      simp only [BraidedCategory.braiding_tensor_right_hom,
        BraidedCategory.braiding_tensor_left_hom, Category.assoc, Iso.hom_inv_id_assoc,
        comp_whiskerRight]
      congr 5
      exact exchange_twist (θ.twist.hom.app x) (θ.twist.hom.app y)
    · change ((α_ d c m).inv ≫ (β_ d c).hom ▷ m ≫ (α_ c d m).hom) ≫
          c ◁ ((β_ d m).hom ≫ m ◁ θ.twist.hom.app d) =
        ((β_ d (c ⊗ m)).hom ≫ (c ⊗ m) ◁ θ.twist.hom.app d) ≫ (α_ c m d).hom
      simp [BraidedCategory.braiding_tensor_right_hom]
    · change ((β_ (𝟙_ C) m).hom ≫ m ◁ θ.twist.hom.app (𝟙_ C)) ≫ (ρ_ m).hom = (λ_ m).hom
      rw [θ.twist_unit]
      simp

open Pointed in
/-- The lines of the toric code have a balancing, and the braiding of the flux with the charge is
not the inverse of that of the charge with the flux. -/
theorem nonempty_balancing_toric :
    Nonempty (Balancing (Pointed (toricBicharacter ℚ))) ∧
      ∃ c d : Pointed (toricBicharacter ℚ), (β_ d c).hom ≠ (β_ c d).inv := by
  have h := (isRibbon_quadraticTwist (toricBicharacter ℚ)).1
  refine ⟨⟨⟨quadraticTwist _, h, h.app_unit⟩⟩, ⟨(1, 0)⟩, ⟨(0, 1)⟩, fun h => ?_⟩
  have h' := congrArg scalar h
  rw [scalar_braiding_hom, scalar_braiding_inv] at h'
  have h₁ : (toricBicharacter ℚ).toFun (0, 1) (1, 0) = 1 := by
    simp [toricBicharacter, Bicharacter.ofSign, toricSign]
  have h₂ : (toricBicharacter ℚ).toFun (1, 0) (0, 1) = -1 := by
    simp [toricBicharacter, Bicharacter.ofSign, toricSign]
  rw [h₁, h₂] at h'
  norm_num at h'

end Checks.OppositeMiddle
