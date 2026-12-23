import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Endofunctors
import Canon.Other.Proofs.Category.Center.Dual

/-!
# Objects of the centre as translations of an invertible bimodule

An object `W` of the centre of `C` acts on a `C`-`D`-bimodule `M` by a bimodule endofunctor. If `M`
is invertible, this is the action of an object of `D`, compatibly with the action of `C`.

* `BraidedDualizability.Objects.Translation`: a comparison of the two actions.
* `BraidedDualizability.Objects.nonempty_translation`: it exists on an invertible bimodule.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace BraidedDualizability.Objects

open Canon

universe w v u

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular

variable {k : Type w} [CommRing k] {C D : Canon.TensorCat.{w, v, u} k}
  {M : TensorCatBimodule C D} {N : TensorCatBimodule D C}
  {T₁ : BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier C.carrier}
  {T₂ : BimoduleBalancedFunctor k D.carrier C.carrier D.carrier N.carrier M.carrier D.carrier}

/-- Passing the action of an object past the action of an object of the centre. -/
noncomputable def centreCross (M : TensorCatBimodule C D) (W : DrinfeldCenter C.carrier)
    (c : C.carrier) (m : M.carrier) : c ⊙ₗ (W.1 ⊙ₗ m) ≅ W.1 ⊙ₗ (c ⊙ₗ m) :=
  (αₗ c W.1 m).symm ≪≫ (MonoidalLeftAction.actionRight C.carrier m).mapIso (W.2.β c).symm ≪≫
    αₗ W.1 c m

theorem centreCross_hom (M : TensorCatBimodule C D) (W : DrinfeldCenter C.carrier)
    (c : C.carrier) (m : M.carrier) :
    (centreCross M W c m).hom =
      (αₗ c W.1 m).inv ≫ (W.2.β c).inv ⊵ₗ m ≫ (αₗ W.1 c m).hom :=
  rfl

/-- An object of the centre acts on a bimodule linearly over the left action. -/
@[instance_reducible]
noncomputable def centreLeftLinear (M : TensorCatBimodule C D) (W : DrinfeldCenter C.carrier) :
    (MonoidalLeftAction.actionLeft M.carrier W.1).LeftLinear C.carrier :=
  leftLinearOfIso (centreCross M W)
    (fun {c c'} f m => by
      change f ⊵ₗ (W.1 ⊙ₗ m) ≫ (αₗ c' W.1 m).inv ≫ (W.2.β c').inv ⊵ₗ m ≫ (αₗ W.1 c' m).hom =
        ((αₗ c W.1 m).inv ≫ (W.2.β c).inv ⊵ₗ m ≫ (αₗ W.1 c m).hom) ≫ W.1 ⊴ₗ (f ⊵ₗ m)
      have h : f ▷ W.1 ≫ (W.2.β c').inv = (W.2.β c).inv ≫ W.1 ◁ f := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
        exact (W.2.naturality f).symm
      simp only [Category.assoc, MonoidalLeftAction.actionHomLeft_action, Iso.hom_inv_id_assoc]
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, h]
      simp)
    (fun c {m m'} g => by
      change c ⊴ₗ (W.1 ⊴ₗ g) ≫ (αₗ c W.1 m').inv ≫ (W.2.β c).inv ⊵ₗ m' ≫ (αₗ W.1 c m').hom =
        ((αₗ c W.1 m).inv ≫ (W.2.β c).inv ⊵ₗ m ≫ (αₗ W.1 c m).hom) ≫ W.1 ⊴ₗ (c ⊴ₗ g)
      rw [← cancel_epi (αₗ c W.1 m).hom]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← reassoc_of% MonoidalLeftAction.tensor_actionHomRight,
        MonoidalLeftAction.action_exchange_assoc, MonoidalLeftAction.tensor_actionHomRight]
      simp)
    (fun c c' m => by
      change ((αₗ (c ⊗ c') W.1 m).inv ≫ (W.2.β (c ⊗ c')).inv ⊵ₗ m ≫ (αₗ W.1 (c ⊗ c') m).hom) ≫
          W.1 ⊴ₗ (αₗ c c' m).hom =
        (αₗ c c' (W.1 ⊙ₗ m)).hom ≫
          c ⊴ₗ ((αₗ c' W.1 m).inv ≫ (W.2.β c').inv ⊵ₗ m ≫ (αₗ W.1 c' m).hom) ≫
          (αₗ c W.1 (c' ⊙ₗ m)).inv ≫ (W.2.β c).inv ⊵ₗ (c' ⊙ₗ m) ≫ (αₗ W.1 c (c' ⊙ₗ m)).hom
      have h : (W.2.β (c ⊗ c')).inv = (α_ c c' W.1).hom ≫ c ◁ (W.2.β c').inv ≫
          (α_ c W.1 c').inv ≫ (W.2.β c).inv ▷ c' ≫ (α_ W.1 c c').hom := by
        rw [← cancel_mono (W.2.β (c ⊗ c')).hom, Iso.inv_hom_id, W.2.monoidal c c']
        simp
      have h₁ : (αₗ (c ⊗ c') W.1 m).inv ≫ (α_ c c' W.1).hom ⊵ₗ m ≫ (αₗ c (c' ⊗ W.1) m).hom =
          (αₗ c c' (W.1 ⊙ₗ m)).hom ≫ c ⊴ₗ (αₗ c' W.1 m).inv := by
        rw [← cancel_mono (c ⊴ₗ (αₗ c' W.1 m).hom), Category.assoc, Category.assoc, Category.assoc,
          MonoidalLeftAction.associator_actionHom]
        simp
      have h₂ : c ⊴ₗ (αₗ W.1 c' m).hom ≫ (αₗ c W.1 (c' ⊙ₗ m)).inv ≫
          (αₗ (c ⊗ W.1) c' m).inv =
            (αₗ c (W.1 ⊗ c') m).inv ≫ (α_ c W.1 c').inv ⊵ₗ m := by
        rw [← cancel_epi ((α_ c W.1 c').hom ⊵ₗ m ≫ (αₗ c (W.1 ⊗ c') m).hom), Category.assoc,
          Category.assoc, MonoidalLeftAction.associator_actionHom_assoc]
        simp
      rw [h]
      simp [reassoc_of% h₁, reassoc_of% h₂])
    (fun m => by
      change (λₗ (W.1 ⊙ₗ m)).hom = ((αₗ (𝟙_ _) W.1 m).inv ≫ (W.2.β (𝟙_ _)).inv ⊵ₗ m ≫
        (αₗ W.1 (𝟙_ _) m).hom) ≫ W.1 ⊴ₗ (λₗ m).hom
      have h : (W.2.β (𝟙_ C.carrier)).inv = (λ_ W.1).hom ≫ (ρ_ W.1).inv := by
        rw [← cancel_epi (W.2.β (𝟙_ C.carrier)).hom, Iso.hom_inv_id,
          DrinfeldCenter.halfBraiding_unit W.2]
        simp
      rw [h, ← cancel_epi (λₗ (W.1 ⊙ₗ m)).inv]
      simp [← MonoidalLeftAction.rightUnitor_actionHom,
        ← MonoidalLeftAction.comp_actionHomLeft])

/-- An object of the centre acts on a bimodule by a bimodule functor. -/
noncomputable def centreFunctor (M : TensorCatBimodule C D) (W : DrinfeldCenter C.carrier) :
    BimoduleFunctor k C.carrier D.carrier M.carrier M.carrier where
  toFunctor := MonoidalLeftAction.actionLeft M.carrier W.1
  rightExactLinear := BimoduleCategory.left_actionLeft (D := D.carrier) W.1
  leftLinear := centreLeftLinear M W
  rightLinear := rightLinearOfIso (fun m y => BimoduleCategory.middle k W.1 m y)
    (fun m {y y'} h => BimoduleCategory.middle_naturality_right W.1 m h)
    (fun {m m'} g y => BimoduleCategory.middle_naturality W.1 g y)
    (fun m y y' => BimoduleCategory.pentagon_right W.1 m y y')
    (fun m => (BimoduleCategory.triangle_right W.1 m).symm)
  μ_middle c m y := by
    change ((αₗ c W.1 m).inv ≫ (W.2.β c).inv ⊵ₗ m ≫ (αₗ W.1 c m).hom) ⊵ᵣ y ≫
        (BimoduleCategory.middle k W.1 (c ⊙ₗ m) y).hom ≫
          W.1 ⊴ₗ (BimoduleCategory.middle k c m y).hom =
      (BimoduleCategory.middle k c (W.1 ⊙ₗ m) y).hom ≫
        c ⊴ₗ (BimoduleCategory.middle k W.1 m y).hom ≫
          (αₗ c W.1 (m ⊙ᵣ y)).inv ≫ (W.2.β c).inv ⊵ₗ (m ⊙ᵣ y) ≫ (αₗ W.1 c (m ⊙ᵣ y)).hom
    have h₁ := BimoduleCategory.pentagon_left (k := k) W.1 c m y
    have h₂ : (BimoduleCategory.middle k c (W.1 ⊙ₗ m) y).hom ≫
        c ⊴ₗ (BimoduleCategory.middle k W.1 m y).hom ≫ (αₗ c W.1 (m ⊙ᵣ y)).inv =
          (αₗ c W.1 m).inv ⊵ᵣ y ≫ (BimoduleCategory.middle k (c ⊗ W.1) m y).hom := by
      rw [← cancel_mono (αₗ c W.1 (m ⊙ᵣ y)).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Category.assoc, BimoduleCategory.pentagon_left (k := k) c W.1 m y]
      simp
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc, reassoc_of% h₂, ← h₁,
      reassoc_of% BimoduleCategory.middle_naturality_left (k := k) (W.2.β c).inv m y]

/-- An object of `D` through which an object of the centre of `C` acts on `M`, compatibly with the
action of `C`. -/
structure Translation (M : TensorCatBimodule C D) (W : DrinfeldCenter C.carrier) where
  /-- The object of `D`. -/
  obj : D.carrier
  /-- The comparison of the two actions. -/
  iso (m : M.carrier) : W.1 ⊙ₗ m ≅ m ⊙ᵣ obj
  /-- The comparison is natural. -/
  naturality {m m' : M.carrier} (g : m ⟶ m') :
    W.1 ⊴ₗ g ≫ (iso m').hom = (iso m).hom ≫ g ⊵ᵣ obj
  /-- The comparison respects the action of `C`. -/
  iso_left_action (c : C.carrier) (m : M.carrier) :
    c ⊴ₗ (iso m).hom ≫ (BimoduleCategory.middle k c m obj).inv =
      (centreCross M W c m).hom ≫ (iso (c ⊙ₗ m)).hom

/-- Objects of the centre translate along an invertible bimodule. -/
theorem nonempty_translation (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct) (W : DrinfeldCenter C.carrier) :
    Nonempty (Translation M W) := by
  obtain ⟨d, θ, hθ⟩ := exists_translation hT₁ hT₂ (centreFunctor M W)
    (M.isCocontinuousLinear_left W.1)
  exact ⟨{ obj := d
           iso := fun m => θ.app m
           naturality := fun g => θ.hom.naturality g
           iso_left_action := fun c m => hθ c m }⟩

end BraidedDualizability.Objects
